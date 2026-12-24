import LcnfProof.Impure.Builtins

/-!
# The two definitions of the semantics of λpure, compared by runs

`theories/lambdapure/Eval.v` transcribes the Lean interpreter `LcnfProof.Impure` of
lean-to-lambdabox. This file is the Lean side of the comparison of the two; `run.sh` runs both sides.

* `agree DIR...`: the Lean interpreter on each program of the folders, against the section
  `expected`, which `check.exe` compares with `Eval.v`. As a control, each program also runs with a
  `Nat.add` that is wrong by one: the value of some of them must change.
* `builtins DIR`: writes programs whose values are the results of the Lean builtins on a grid of
  arguments, for `check.exe -eval-only DIR`.

Nothing here is a theorem.
-/

open Lean Lean.Compiler.LCNF
open LcnfProof.Impure

namespace LPSem

/-! ## S-expressions -/

inductive S where
  | num (n : Nat)
  | raw (s : String)
  | str (s : String)
  | list (l : List S)
  deriving Inhabited, BEq, Repr

def quote (s : String) : String :=
  "\"" ++ s.foldl (fun acc c => acc ++ match c with
    | '"' => "\\\"" | '\\' => "\\\\" | '\n' => "\\n" | c => c.toString) "" ++ "\""

partial def S.print : S → String
  | .num n => toString n
  | .raw s => s
  | .str s => quote s
  | .list l => "(" ++ " ".intercalate (l.map S.print) ++ ")"

/-- The end of a string atom after its opening quote. -/
partial def lexStr : List Char → List Char → Except String (String × List Char)
  | acc, '"' :: r => .ok (String.ofList acc.reverse, r)
  | acc, '\\' :: 'n' :: r => lexStr ('\n' :: acc) r
  | acc, '\\' :: c :: r => lexStr (c :: acc) r
  | acc, c :: r => lexStr (c :: acc) r
  | _, [] => .error "unterminated string"

/-- A stack parser: the first argument holds the open lists, each reversed. -/
partial def parseAux : List (List S) → List Char → Except String S
  | [[x]], [] => .ok x
  | _, [] => .error "unbalanced S-expression"
  | st, '(' :: r => parseAux ([] :: st) r
  | a :: b :: st, ')' :: r => parseAux ((.list a.reverse :: b) :: st) r
  | _, ')' :: _ => .error "unexpected )"
  | a :: st, '"' :: r => do let (s, r) ← lexStr [] r; parseAux ((.str s :: a) :: st) r
  | a :: st, c :: r =>
    if c.isWhitespace then parseAux (a :: st) r else
      let w := (c :: r).takeWhile fun c => !(c.isWhitespace || c == '(' || c == ')' || c == '"')
      let r := (c :: r).drop w.length
      let w := String.ofList w
      let x := match w.toNat? with | some n => S.num n | none => .raw w
      parseAux ((x :: a) :: st) r
  | [], _ :: _ => .error "empty stack"

def parse (s : String) : Except String S := parseAux [[]] s.toList

/-! ## The reader of the format of `theories/lambdapure/Read.v` -/

abbrev E := Except String

def bad {α} (what : String) (e : S) : E α := .error s!"expected {what}, got {((e.print).take 80).toString}"

def tcon (n : Name) : Lean.Expr := .const n List.nil

def tyTable : List (String × Name) :=
  [("obj", `obj), ("tobj", `tobj), ("tagged", `tagged), ("u8", ``UInt8), ("u16", ``UInt16),
   ("u32", ``UInt32), ("u64", ``UInt64), ("usize", ``USize), ("float", ``Float),
   ("float32", ``Float32), ("erased", ``lcErased), ("void", ``lcVoid)]

def rdName (s : String) : Name := match s.toName with | .anonymous => .mkSimple s | n => n
def rdNat : S → E Nat | .num n => .ok n | e => bad "a number" e
def rdStr : S → E String | .str s => .ok s | e => bad "a string" e
def rdList : S → E (List S) | .list l => .ok l | e => bad "a list" e

def vId (n : Nat) : FVarId := ⟨.num `lp n⟩

/-- The type of a binder; the mark of an enumeration is dropped, the interpreter ignores types. -/
def rdTy : S → E Lean.Expr
  | .raw s => match tyTable.lookup s with | some n => .ok (tcon n) | none => .error s!"type {s}"
  | .list [.raw "enum", _, .raw s] => rdTy (.raw s)
  | e => bad "a type" e

def rdParam : S → E (Param .impure)
  | .list [x, t] => do
    return { fvarId := vId (← rdNat x), binderName := `x, type := ← rdTy t, borrow := false }
  | e => bad "a parameter" e

def rdCI : S → E CtorInfo
  | .list [.raw "ctor_info", n, c, s, u, ss] => do
    return { name := rdName (← rdStr n), cidx := ← rdNat c, size := ← rdNat s, usize := ← rdNat u, ssize := ← rdNat ss }
  | e => bad "a ctor_info" e

def rdArg : S → E (Arg .impure)
  | .raw "erased" => .ok .erased
  | .list [.raw "var", x] => do return .fvar (vId (← rdNat x))
  | e => bad "an argument" e

def rdArgs (e : S) : E (Array (Arg .impure)) := do return (← (← rdList e).mapM rdArg).toArray

def rdValue : S → E (LetValue .impure)
  | .raw "erased" => .ok .erased
  | .list [.raw "lit_nat", n] => do return .lit (.nat (← rdNat n))
  | .list [.raw "lit_str", s] => do return .lit (.str (← rdStr s))
  | .list [.raw "lit_u8", n] => do return .lit (.uint8 (.ofNat (← rdNat n)))
  | .list [.raw "lit_u16", n] => do return .lit (.uint16 (.ofNat (← rdNat n)))
  | .list [.raw "lit_u32", n] => do return .lit (.uint32 (.ofNat (← rdNat n)))
  | .list [.raw "lit_u64", n] => do return .lit (.uint64 (.ofNat (← rdNat n)))
  | .list [.raw "lit_usize", n] => do return .lit (.usize (.ofNat (← rdNat n)))
  | .list [.raw "ctor", ci, a] => do return .ctor (← rdCI ci) (← rdArgs a)
  | .list [.raw "oproj", i, x] => do return .oproj (← rdNat i) (vId (← rdNat x))
  | .list [.raw "uproj", i, x] => do return .uproj (← rdNat i) (vId (← rdNat x))
  | .list [.raw "sproj", n, o, x] => do return .sproj (← rdNat n) (← rdNat o) (vId (← rdNat x))
  | .list [.raw "fap", f, a] => do return .fap (rdName (← rdStr f)) (← rdArgs a)
  | .list [.raw "pap", f, a] => do return .pap (rdName (← rdStr f)) (← rdArgs a)
  | .list [.raw "ap", x, a] => do return .fvar (vId (← rdNat x)) (← rdArgs a)
  | e => bad "a value" e

partial def rdCode : S → E (Code .impure)
  | .raw "unreach" => .ok (.unreach (tcon `tobj))
  | .list [.raw "let", x, t, v, k] => do
    return .let { fvarId := vId (← rdNat x), binderName := `x, type := ← rdTy t, value := ← rdValue v } (← rdCode k)
  | .list [.raw "jp", j, ps, b, k] => do
    let ps ← (← rdList ps).mapM rdParam
    return .jp (.mk (vId (← rdNat j)) `jp ps.toArray (tcon `tobj) (← rdCode b)) (← rdCode k)
  | .list [.raw "jmp", j, a] => do return .jmp (vId (← rdNat j)) (← rdArgs a)
  | .list [.raw "cases", x, alts] => do
    let alts ← (← rdList alts).mapM fun
      | .list [.raw "alt", ci, k] => do return Alt.ctorAlt (← rdCI ci) (← rdCode k)
      | .list [.raw "default", k] => do return Alt.default (← rdCode k)
      | e => bad "an alternative" e
    return .cases ⟨`cases, tcon `tobj, vId (← rdNat x), alts.toArray⟩
  | .list [.raw "ret", x] => do return .return (vId (← rdNat x))
  | .list [.raw "uset", x, i, y, k] => do
    return .uset (vId (← rdNat x)) (← rdNat i) (vId (← rdNat y)) (← rdCode k)
  | .list [.raw "sset", x, n, o, y, t, k] => do
    return .sset (vId (← rdNat x)) (← rdNat n) (← rdNat o) (vId (← rdNat y)) (← rdTy t) (← rdCode k)
  | e => bad "code" e

/-- A declaration; one without code (`extern_decl`) is left out. -/
def rdDecl : S → E (Option (Decl .impure))
  | .list [.raw "decl", n, ps, t, b] => do
    let ps ← (← rdList ps).mapM rdParam
    return some { name := rdName (← rdStr n), levelParams := [], type := ← rdTy t, params := ps.toArray,
                  value := .code (← rdCode b), inlineAttr? := none }
  | .list (.raw "extern_decl" :: _) => .ok none
  | e => bad "a declaration" e

structure Prog where
  entry : Name
  decls : Array (Decl .impure)
  expected : S

def readProg (s : String) : E Prog := do
  match ← parse s with
  | .list [.raw "impure_program", n, .list (.raw "decls" :: ds), _, _, .list [.raw "expected", r]] =>
    let ds := (← ds.mapM rdDecl).filterMap id
    unless (ds.map (·.name)).Nodup do .error "two declarations of one name"
    return ⟨rdName (← rdStr n), ds.toArray, r⟩
  | e => bad "an impure_program" e

/-! ## Results -/

def pCI (i : CtorInfo) : S :=
  .list [.raw "ctor_info", .str i.name.toString, .num i.cidx, .num i.size, .num i.usize, .num i.ssize]

partial def pVal : IVal → E S
  | .erased => .ok (.raw "erased")
  | .num n => .ok (.list [.raw "num", .num n])
  | .str s => .ok (.list [.raw "str", .str s])
  | .ctor i os sc => do
    return .list [.raw "obj", pCI i, .list (← os.mapM pVal), .list (sc.reverse.map fun (k, v) => .list [.num k, .num v])]
  | .pap f a => do return .list [.raw "pap", .str f.toString, .list (← a.mapM pVal)]
  | .jp .. => .error "a join point"

/-- As `iprog_of` of `Eval.v`: a name with a builtin is the builtin. -/
def progOf (perturb : Bool) (ds : Array (Decl .impure)) : IProg :=
  { decl? := fun f => match impurePrims perturb f with | some _ => none | none => ds.find? (·.name == f)
    prim? := impurePrims perturb }

def run (perturb : Bool) (p : Prog) (fuel : Nat) : String :=
  match evalDecl (progOf perturb p.decls) fuel p.entry with
  | .ok v => match pVal v with | .ok s => s.print | .error e => e
  | .stuck => "stuck" | .timeout => "timeout"

/-- Prints the differences and the totals; whether there is no difference and the control works. -/
def agree (dirs : List String) (fuel : Nat := 100000) : IO Bool := do
  let mut n := 0; let mut ok := 0; let mut ctl := 0
  for dir in dirs do
    let files := (← System.FilePath.readDir dir).toList.map (·.fileName) |>.filter (·.endsWith ".sexp")
    for f in files.mergeSort (fun a b => decide (a ≤ b)) do
      n := n + 1
      match readProg (← IO.FS.readFile (dir ++ "/" ++ f)) with
      | .error e => IO.println s!"{f}: not read: {e}"
      | .ok p =>
        let ex := p.expected.print
        let a := run false p fuel
        if a == ex then ok := ok + 1 else IO.println s!"{f}: Lean {a.take 200} expected {ex.take 200}"
        if run true p fuel != ex then ctl := ctl + 1
  IO.println s!"{n} programs: the Lean interpreter agrees on {ok}; {ctl} change with a wrong Nat.add"
  return n == ok && 0 < ctl

/-! ## The builtins on a grid of arguments -/

def nats : List Nat :=
  [0, 1, 2, 3, 7, 8, 31, 63, 64, 65, 100, 255, 256, 65535, 65536, 2^32 - 1, 2^32, 2^62, 2^63 - 1, 2^63,
   2^64 - 1, 2^64, 2^70 + 5]
def small : List Nat := [0, 1, 2, 7, 31, 63, 64, 65, 100]
def ints : List Int := [0, 1, 2, 7, 8, 2^62, 2^63, 2^64, -1, -2, -7, -8, -(2^62), -(2^63), -(2^64)]
def width (w : Nat) : List Nat := (nats ++ [2^(w-1), 2^(w-1) - 1, 2^w - 1, 2^w - 2]).filter (· < 2^w) |>.eraseDups

def pairs {α} (l r : List α) : List (List α) := l.flatMap fun a => r.map fun b => [a, b]
def n (l : List (List Nat)) : List (List IVal) := l.map (·.map .num)

def natOps2 : List String := ["add", "sub", "mul", "div", "mod", "gcd", "land", "lor", "xor", "beq", "decEq",
  "ble", "decLe", "blt", "decLt"]
def uTypes : List (String × Nat) := [("UInt8", 8), ("UInt16", 16), ("UInt32", 32), ("UInt64", 64), ("USize", 64)]
def uOps2 : List String := ["add", "sub", "mul", "div", "mod", "land", "lor", "xor", "shiftLeft", "shiftRight",
  "decEq", "beq", "decLt", "blt", "decLe", "ble"]
def uOps1 : List String := ["complement", "neg", "log2", "toNat", "toUInt8", "toUInt16", "toUInt32", "toUInt64", "toUSize"]
def uOfNat : List String := ["ofNat", "ofNatLCNF", "ofNatTruncate"]
def iOps2 : List String := ["add", "sub", "mul", "ediv", "emod", "tdiv", "tmod", "decEq", "decLt", "decLe"]
def iOps1 : List String := ["neg", "natAbs", "toNat"]

def arrs : List IVal := [[], [5], [1, 2, 3]].map fun l => arrI (l.map .num)
def strs : List IVal := ["", "a", "ab", "é"].map .str
def idx : List Nat := [0, 2, 3]
def idx4 : List Nat := [0, 1, 2, 3]
def e : IVal := .erased

/-- The builtins and their argument lists. -/
def grid : List (String × List (List IVal)) :=
  natOps2.map (fun o => ("Nat." ++ o, n (pairs nats nats)))
  -- `N.shiftr` of Rocq takes one step for each unit of the shift: small shifts only
  ++ [("Nat.shiftRight", n (pairs nats small))]
  ++ ["pow", "shiftLeft"].map (fun o => ("Nat." ++ o, n (pairs small small)))
  ++ ["pred", "log2", "toUInt8", "toUInt16", "toUInt32", "toUInt64", "toUSize"].map
      (fun o => ("Nat." ++ o, n (nats.map ([·]))))
  ++ uTypes.flatMap (fun (t, w) =>
      uOps2.map (fun o => (t ++ "." ++ o, n (pairs (width w) (width w))))
      ++ uOps1.map (fun o => (t ++ "." ++ o, n ((width w).map ([·]))))
      ++ uOfNat.map (fun o => (t ++ "." ++ o, n (nats.map ([·]))))
      ++ [(t ++ ".ofBitVec", n ((width w).map ([·])))])
  ++ iOps2.map (fun o => ("Int." ++ o, (pairs ints ints).map (·.map intI)))
  ++ iOps1.map (fun o => ("Int." ++ o, ints.map ([intI ·])))
  ++ ["ofNat", "negSucc"].map (fun o => ("Int." ++ o, n (nats.map ([·]))))
  ++ [("Char.ofNatAux", nats.map fun a => [.num a, e]),
      ("String.decEq", pairs strs strs),
      ("Quot.mk", [[e, e, .num 3]]), ("Quot.lcInv", [[e, e, .num 3]]),
      ("Array.size", arrs.map ([e, ·])), ("Array.mkEmpty", [[e, .num 4]]),
      ("Array.emptyWithCapacity", [[e, .num 4]]), ("Array.mkArray0", [[e]]),
      ("Array.mk", [[e, listI []], [e, listI [.num 1, .num 2]]]),
      ("Array.push", arrs.map ([e, ·, .num 9])), ("Array.toList", arrs.map ([e, ·])),
      ("Array.pop", arrs.map ([e, ·])), ("Array.replicate", [0, 1, 3].map fun k => [e, .num k, .num 7])]
  ++ ["uget", "getInternal"].map (fun o => ("Array." ++ o, arrs.flatMap fun a => idx.map fun i => [e, a, .num i, e]))
  ++ [("Array.get!Internal", arrs.flatMap fun a => idx.map fun i => [e, .num 42, a, .num i])]
  ++ ["set", "uset"].map (fun o => ("Array." ++ o, arrs.flatMap fun a => idx.map fun i => [e, a, .num i, .num 8, e]))
  ++ ["set!", "setIfInBounds"].map (fun o => ("Array." ++ o, arrs.flatMap fun a => idx.map fun i => [e, a, .num i, .num 8]))
  ++ [("Array.swap", arrs.flatMap fun a => (pairs idx4 idx).map fun ij => [e, a] ++ ij.map .num ++ [e, e])]

/-- The bindings that build a value: the bindings reversed, the next number, and the argument. -/
partial def build (st : List (Nat × S) × Nat) : IVal → (List (Nat × S) × Nat) × S
  | .num k => one st (.list [.raw "lit_nat", .num k])
  | .str s => one st (.list [.raw "lit_str", .str s])
  | .ctor i os _ =>
    let (st, as) := os.foldl (fun (st, as) o => let (st, a) := build st o; (st, as ++ [a])) (st, List.nil)
    one st (.list [.raw "ctor", pCI i, .list as])
  | _ => (st, .raw "erased")
where one (st : List (Nat × S) × Nat) (v : S) := (((st.2, v) :: st.1, st.2 + 1), .list [.raw "var", .num st.2])

/-- The name as Lean has it; the names of the grid have two parts. -/
def nm (s : String) : Name := match s.splitOn "." with | [a, b] => .str (.str .anonymous a) b | _ => .mkSimple s

/-- The program of one builtin, the number of its results, and the number of argument lists on which
the Lean builtin has no result, which are left out. The value is the list of the results. -/
def prog (f : String) (argss : List (List IVal)) : Option (String × Nat × Nat) := do
  let (ar, g) ← impurePrims false (nm f)
  let good := argss.filterMap fun as => if as.length == ar then (g as).map fun r => (as, r) else none
  let (st, rs) := good.foldl (fun (st, rs) (as, _) =>
    let (st, xs) := as.foldl (fun (st, xs) a => let (st, x) := build st a; (st, xs ++ [x])) (st, List.nil)
    let (st, r) := build.one st (.list [.raw "fap", .str f, .list xs]); (st, r :: rs)) ((List.nil, 0), List.nil)
  let (st, l) := build.one st (.list [.raw "ctor", pCI nilInfo, .list List.nil])
  let (st, _) := rs.foldl (fun (st, l) r => build.one st (.list [.raw "ctor", pCI consInfo, .list [r, l]])) (st, l)
  let body := st.1.foldl (fun k (x, v) => S.list [.raw "let", .num x, .raw "tobj", v, k]) (S.list [.raw "ret", .num (st.2 - 1)])
  let ex ← (pVal (listI (good.map (·.2)))).toOption
  return (s!"(impure_program \"LP.main\"\n (decls\n  (decl \"LP.main\" () tobj {body.print}))\n (externs (extern {quote f} {ar}))\n (inductives)\n (expected {ex.print}))\n",
    good.length, argss.length - good.length)

/-- Writes the programs to `dir`, `perFile` results at most in a program. -/
def builtins (dir : String) (perFile : Nat := 60) : IO Bool := do
  IO.FS.createDirAll dir
  let mut files := 0; let mut total := 0; let mut without := 0; let mut ok := true
  for (f, argss) in grid do
    let mut rest := argss; let mut k := 0
    while !rest.isEmpty do
      match prog f (rest.take perFile) with
      | none => IO.println s!"{f}: not a builtin of the Lean table, or no text"; ok := false
      | some (t, a, b) =>
        IO.FS.writeFile s!"{dir}/{f.replace "!" "Bang"}_{k}.sexp" t
        files := files + 1; total := total + a; without := without + b
      rest := rest.drop perFile; k := k + 1
  IO.println s!"{grid.length} builtins, {files} programs, {total} results, {without} argument lists without a result"
  return ok

end LPSem

def main (args : List String) : IO UInt32 := do
  let ok ← match args with
    | "agree" :: d :: ds => LPSem.agree (d :: ds)
    | ["builtins", d] => LPSem.builtins d
    | _ => IO.eprintln "usage: Compare.lean agree DIR... | builtins DIR"; pure false
  return if ok then 0 else 1
