(** * An interpreter for λpure

    A transcription of [LcnfProof.Impure] ([proof/LcnfProof/Impure/Semantics.lean]
    and [Impure/Builtins.lean] of lean-to-lambdabox): a big-step interpreter
    indexed by fuel, with results [ok | stuck | timeout], and the same
    builtins ([Nat] on [N], the fixed-width operations modulo [2^w], [Int] on
    [Z], [Array] as [Array.mk] of a list).

    Differences:
    * variables are numbers ([N]) instead of [FVarId]s, names bytestrings;
    * [stuck] carries a message, for diagnostics;
    * a scalar field written by [uset]/[sset] is appended to the list of scalar
      fields (the Lean interpreter conses it); the export prints the fields in
      the order in which they were written, which is the order here. A
      projection reads the last write of the field, as in Lean. *)

From Stdlib Require Import List NArith ZArith Bool.
From MetaRocq.Utils Require Import bytestring.
From Peregrine.lambdapure Require Import Syntax.

Import ListNotations.
Local Open Scope bs_scope.

(** ** Values *)

Inductive ival : Set :=
| IErased
| INum (n : N)
| IStr (s : string)
| ICtor (ci : ctor_info) (objs : list ival) (scalars : list (N * N))
| IPap (f : string) (args : list ival)
| IJp (env : list (N * ival)) (ps : list N) (body : code).

Definition ienv := list (N * ival).

Fixpoint ienv_find (ρ : ienv) (x : N) : option ival :=
  match ρ with
  | [] => None
  | (y, v) :: ρ => if N.eqb x y then Some v else ienv_find ρ x
  end.

Inductive res (A : Type) : Type :=
| Ok (a : A)
| Stuck (msg : string)
| Timeout.
Arguments Ok {A} a.
Arguments Stuck {A} msg.
Arguments Timeout {A}.

Definition res_bind {A B} (m : res A) (f : A -> res B) : res B :=
  match m with
  | Ok a => f a
  | Stuck s => Stuck s
  | Timeout => Timeout
  end.

Definition of_option {A} (msg : string) (o : option A) : res A :=
  match o with Some a => Ok a | None => Stuck msg end.

Local Notation "x <- m ;; k" := (res_bind m (fun x => k)) (at level 61, m at next level, right associativity).

(** ** Builtins *)

Definition builtin := (nat * (list ival -> option ival))%type.

Definition nilInfo := mk_ctor_info "List.nil" 0 0 0 0.
Definition consInfo := mk_ctor_info "List.cons" 1 2 0 0.
Definition arrInfo := mk_ctor_info "Array.mk" 0 1 0 0.
Definition intOfNatInfo := mk_ctor_info "Int.ofNat" 0 1 0 0.
Definition intNegSuccInfo := mk_ctor_info "Int.negSucc" 1 1 0 0.

Definition boolI (b : bool) : ival := INum (if b then 1 else 0)%N.

Fixpoint listI (l : list ival) : ival :=
  match l with
  | [] => ICtor nilInfo [] []
  | x :: xs => ICtor consInfo [x; listI xs] []
  end.

Fixpoint listOfI (v : ival) : option (list ival) :=
  match v with
  | ICtor i [] _ => if ci_name i =? "List.nil" then Some [] else None
  | ICtor i [x; xs] _ =>
    if ci_name i =? "List.cons" then option_map (cons x) (listOfI xs) else None
  | _ => None
  end.

Definition arrI (xs : list ival) : ival := ICtor arrInfo [listI xs] [].

Definition arrOfI (v : ival) : option (list ival) :=
  match v with
  | ICtor i [l] _ => if ci_name i =? "Array.mk" then listOfI l else None
  | _ => None
  end.

Definition intI (z : Z) : ival :=
  match z with
  | Zneg p => ICtor intNegSuccInfo [INum (Pos.pred_N p)] []
  | _ => ICtor intOfNatInfo [INum (Z.to_N z)] []
  end.

Definition intOfI (v : ival) : option Z :=
  match v with
  | ICtor i [INum n] _ =>
    if ci_name i =? "Int.ofNat" then Some (Z.of_N n)
    else if ci_name i =? "Int.negSucc" then Some (- Z.of_N n - 1)%Z
    else None
  | _ => None
  end.

Definition nat1 (f : N -> ival) : builtin :=
  (1, fun vs => match vs with [INum a] => Some (f a) | _ => None end).
Definition nat2 (f : N -> N -> ival) : builtin :=
  (2, fun vs => match vs with [INum a; INum b] => Some (f a b) | _ => None end).

Definition nlist_set {A} (l : list A) (i : N) (a : A) : list A :=
  let i := N.to_nat i in
  if Nat.ltb i (length l) then app (firstn i l) (a :: skipn (S i) l) else l.

Definition nth_opt {A} (l : list A) (i : N) : option A := nth_error l (N.to_nat i).

(** [Nat]: the base builtins, with [Decidable] results as [Bool], i.e. [0]/[1]. *)
Definition natPrims (c : string) : option builtin :=
  if c =? "Nat.add" then Some (nat2 (fun a b => INum (a + b)))
  else if c =? "Nat.sub" then Some (nat2 (fun a b => INum (a - b)))
  else if c =? "Nat.mul" then Some (nat2 (fun a b => INum (a * b)))
  else if c =? "Nat.div" then Some (nat2 (fun a b => INum (a / b)))
  else if c =? "Nat.mod" then Some (nat2 (fun a b => INum (N.modulo a b)))
  else if c =? "Nat.pow" then Some (nat2 (fun a b => INum (a ^ b)))
  else if c =? "Nat.gcd" then Some (nat2 (fun a b => INum (N.gcd a b)))
  else if c =? "Nat.land" then Some (nat2 (fun a b => INum (N.land a b)))
  else if c =? "Nat.lor" then Some (nat2 (fun a b => INum (N.lor a b)))
  else if c =? "Nat.xor" then Some (nat2 (fun a b => INum (N.lxor a b)))
  else if c =? "Nat.shiftLeft" then Some (nat2 (fun a b => INum (N.shiftl a b)))
  else if c =? "Nat.shiftRight" then Some (nat2 (fun a b => INum (N.shiftr a b)))
  else if c =? "Nat.pred" then Some (nat1 (fun a => INum (N.pred a)))
  else if c =? "Nat.log2" then Some (nat1 (fun a => INum (N.log2 a)))
  else if (c =? "Nat.beq") || (c =? "Nat.decEq") then Some (nat2 (fun a b => boolI (N.eqb a b)))
  else if (c =? "Nat.ble") || (c =? "Nat.decLe") then Some (nat2 (fun a b => boolI (N.leb a b)))
  else if (c =? "Nat.blt") || (c =? "Nat.decLt") then Some (nat2 (fun a b => boolI (N.ltb a b)))
  else None.

(** The fixed-width types and their widths ([USize]: 64 bits). *)
Definition uintTypes : list (string * N) :=
  [("UInt8", 8); ("UInt16", 16); ("UInt32", 32); ("UInt64", 64); ("USize", 64)]%N.

Definition u1 (w : N) (f : N -> N) : builtin :=
  nat1 (fun a => INum (N.modulo (f a) (2 ^ w))).
Definition u2 (w : N) (f : N -> N -> N) : builtin :=
  nat2 (fun a b => INum (N.modulo (f a b) (2 ^ w))).
Definition ub (f : N -> N -> bool) : builtin := nat2 (fun a b => boolI (f a b)).

Definition uintOp (w : N) (s : string) : option builtin :=
  if s =? "add" then Some (u2 w N.add)
  else if s =? "sub" then Some (u2 w (fun a b => a + (2 ^ w - b))%N)
  else if s =? "mul" then Some (u2 w N.mul)
  else if s =? "div" then Some (u2 w N.div)
  else if s =? "mod" then Some (u2 w N.modulo)
  else if s =? "land" then Some (u2 w N.land)
  else if s =? "lor" then Some (u2 w N.lor)
  else if s =? "xor" then Some (u2 w N.lxor)
  else if s =? "shiftLeft" then Some (u2 w (fun a b => N.shiftl a (N.modulo b w)))
  else if s =? "shiftRight" then Some (u2 w (fun a b => N.shiftr a (N.modulo b w)))
  else if s =? "complement" then Some (u1 w (fun a => 2 ^ w - 1 - a)%N)
  else if s =? "neg" then Some (u1 w (fun a => 2 ^ w - a)%N)
  else if s =? "log2" then Some (u1 w N.log2)
  else if (s =? "ofNat") || (s =? "ofNatLCNF") || (s =? "ofNatTruncate") || (s =? "toNat")
  then Some (u1 w id)
  else if s =? "toUInt8" then Some (u1 8 id)
  else if s =? "toUInt16" then Some (u1 16 id)
  else if s =? "toUInt32" then Some (u1 32 id)
  else if s =? "toUInt64" then Some (u1 64 id)
  else if s =? "toUSize" then Some (u1 64 id)
  else if (s =? "decEq") || (s =? "beq") then Some (ub N.eqb)
  else if (s =? "decLt") || (s =? "blt") then Some (ub N.ltb)
  else if (s =? "decLe") || (s =? "ble") then Some (ub N.leb)
  else None.

(** [UInt8.add] and so on, and [Nat.toUInt8] and so on. *)
Definition uintPrims (c : string) : option builtin :=
  let fix go (tys : list (string * N)) :=
    match tys with
    | [] => None
    | (ty, w) :: tys =>
      if c =? "Nat.to" ++ ty then Some (u1 w id)
      else if String.prefix (ty ++ ".") c then
        match uintOp w (String.substring (String.length ty + 1) (String.length c) c) with
        | Some b => Some b
        | None => go tys
        end
      else go tys
    end in
  go uintTypes.

Definition i1 (f : Z -> ival) : builtin :=
  (1, fun vs => match vs with [a] => option_map f (intOfI a) | _ => None end).
Definition i2 (f : Z -> Z -> ival) : builtin :=
  (2, fun vs => match vs with
                | [a; b] => match intOfI a, intOfI b with Some a, Some b => Some (f a b) | _, _ => None end
                | _ => None end).

(** Euclidean division of [Int] ([Int.ediv], [Int.emod]). *)
Definition zemod (a b : Z) : Z := if (b =? 0)%Z then a else Z.modulo a (Z.abs b).
Definition zediv (a b : Z) : Z := if (b =? 0)%Z then 0%Z else ((a - zemod a b) / b)%Z.

Definition intPrims (c : string) : option builtin :=
  if c =? "Int.add" then Some (i2 (fun a b => intI (a + b)))
  else if c =? "Int.sub" then Some (i2 (fun a b => intI (a - b)))
  else if c =? "Int.mul" then Some (i2 (fun a b => intI (a * b)))
  else if c =? "Int.ediv" then Some (i2 (fun a b => intI (zediv a b)))
  else if c =? "Int.emod" then Some (i2 (fun a b => intI (zemod a b)))
  else if c =? "Int.tdiv" then Some (i2 (fun a b => intI (Z.quot a b)))
  else if c =? "Int.tmod" then Some (i2 (fun a b => intI (Z.rem a b)))
  else if c =? "Int.neg" then Some (i1 (fun a => intI (- a)))
  else if c =? "Int.natAbs" then Some (i1 (fun a => INum (Z.abs_N a)))
  else if c =? "Int.toNat" then Some (i1 (fun a => INum (Z.to_N a)))
  else if c =? "Int.decEq" then Some (i2 (fun a b => boolI (Z.eqb a b)))
  else if c =? "Int.decLt" then Some (i2 (fun a b => boolI (Z.ltb a b)))
  else if c =? "Int.decLe" then Some (i2 (fun a b => boolI (Z.leb a b)))
  else None.

Definition charPrims (c : string) : option builtin :=
  if c =? "Char.ofNatAux" then
    Some (2, fun vs => match vs with [INum n; _] => Some (INum n) | _ => None end)
  else if (c =? "UInt32.ofBitVec") || (c =? "UInt8.ofBitVec") || (c =? "UInt16.ofBitVec")
          || (c =? "UInt64.ofBitVec") || (c =? "USize.ofBitVec") then
    Some (1, fun vs => match vs with [INum n] => Some (INum n) | _ => None end)
  else None.

(** [Array] builtins on values. *)
Definition arrayPrimsI (c : string) : option builtin :=
  if c =? "Array.size" then
    Some (2, fun vs => match vs with [_; a] => option_map (fun l => INum (N.of_nat (length l))) (arrOfI a) | _ => None end)
  else if (c =? "Array.mkEmpty") || (c =? "Array.emptyWithCapacity") then Some (2, fun _ => Some (arrI []))
  else if c =? "Array.mkArray0" then Some (1, fun _ => Some (arrI []))
  else if c =? "Array.mk" then
    Some (2, fun vs => match vs with [_; l] => option_map arrI (listOfI l) | _ => None end)
  else if c =? "Array.push" then
    Some (3, fun vs => match vs with [_; a; x] => option_map (fun l => arrI (app l [x])) (arrOfI a) | _ => None end)
  else if c =? "Array.toList" then
    Some (2, fun vs => match vs with [_; a] => option_map listI (arrOfI a) | _ => None end)
  else if c =? "Array.pop" then
    Some (2, fun vs => match vs with [_; a] => option_map (fun l => arrI (removelast l)) (arrOfI a) | _ => None end)
  else if c =? "Array.replicate" then
    Some (3, fun vs => match vs with [_; INum n; v] => Some (arrI (repeat v (N.to_nat n))) | _ => None end)
  else if (c =? "Array.uget") || (c =? "Array.getInternal") then
    Some (4, fun vs => match vs with
                       | [_; a; INum i; _] => match arrOfI a with Some l => nth_opt l i | None => None end
                       | _ => None end)
  else if c =? "Array.get!Internal" then
    Some (4, fun vs => match vs with
                       | [_; d; a; INum i] =>
                         option_map (fun l => match nth_opt l i with Some x => x | None => d end) (arrOfI a)
                       | _ => None end)
  else if (c =? "Array.set") || (c =? "Array.uset") then
    Some (5, fun vs => match vs with
                       | [_; a; INum i; v; _] => option_map (fun l => arrI (nlist_set l i v)) (arrOfI a)
                       | _ => None end)
  else if (c =? "Array.set!") || (c =? "Array.setIfInBounds") then
    Some (4, fun vs => match vs with
                       | [_; a; INum i; v] => option_map (fun l => arrI (nlist_set l i v)) (arrOfI a)
                       | _ => None end)
  else if c =? "Array.swap" then
    Some (6, fun vs => match vs with
                       | [_; a; INum i; INum j; _; _] =>
                         match arrOfI a with
                         | Some xs =>
                           match nth_opt xs i, nth_opt xs j with
                           | Some x, Some y => Some (arrI (nlist_set (nlist_set xs i y) j x))
                           | _, _ => None
                           end
                         | None => None
                         end
                       | _ => None end)
  else None.

Definition miscPrimsI (c : string) : option builtin :=
  if c =? "String.decEq" then
    Some (2, fun vs => match vs with [IStr a; IStr b] => Some (boolI (a =? b)) | _ => None end)
  else if (c =? "Quot.mk") || (c =? "Quot.lcInv") then
    Some (3, fun vs => match vs with [_; _; a] => Some a | _ => None end)
  else if c =? "Int.ofNat" then
    Some (1, fun vs => match vs with [INum n] => Some (intI (Z.of_N n)) | _ => None end)
  else if c =? "Int.negSucc" then
    Some (1, fun vs => match vs with [INum n] => Some (intI (- Z.of_N n - 1)) | _ => None end)
  else None.

Definition orElse {A} (o : option A) (f : unit -> option A) : option A :=
  match o with Some a => Some a | None => f tt end.

(** The mono builtins: [Nat], fixed-width, [Int], [Char]. Their [Array] part
    is shadowed by [arrayPrimsI] (as in the Lean table, where [arrayPrimsI]
    comes first). *)
Definition monoPrims (c : string) : option builtin :=
  orElse (natPrims c) (fun _ => orElse (uintPrims c) (fun _ => orElse (intPrims c) (fun _ => charPrims c))).

(** The builtins of the impure semantics ([impurePrims]). *)
Definition impurePrims (c : string) : option builtin :=
  orElse (arrayPrimsI c) (fun _ => orElse (miscPrimsI c) (fun _ => monoPrims c)).

(** ** Programs *)

Record iprog := mk_iprog {
  ip_decl : string -> option decl;
  ip_prim : string -> option builtin
}.

Fixpoint find_decl (ds : list decl) (f : string) : option decl :=
  match ds with
  | [] => None
  | d :: ds => if decl_name d =? f then Some d else find_decl ds f
  end.

(** The program of an exported file: its declarations, except that a name with
    a builtin is the builtin ([progOfMap]). *)
Definition iprog_of (p : program) : iprog :=
  {| ip_decl f := match impurePrims f with Some _ => None | None => find_decl (prog_decls p) f end;
     ip_prim := impurePrims |}.

Definition decl_params (d : decl) : list param :=
  match d with Decl _ ps _ _ | ExternDecl _ ps _ => ps end.

Definition arity (P : iprog) (f : string) : option nat :=
  match ip_decl P f with
  | Some d => Some (length (decl_params d))
  | None => option_map fst (ip_prim P f)
  end.

(** ** The interpreter *)

Definition arg_val (ρ : ienv) (a : arg) : res ival :=
  match a with
  | AVar x => of_option "unbound variable" (ienv_find ρ x)
  | AErased => Ok IErased
  end.

Fixpoint arg_vals (ρ : ienv) (args : list arg) : res (list ival) :=
  match args with
  | [] => Ok []
  | a :: args => v <- arg_val ρ a ;; vs <- arg_vals ρ args ;; Ok (v :: vs)
  end.

Definition bind_params (ρ : ienv) (ps : list N) (vs : list ival) : ienv :=
  app (rev (combine ps vs)) ρ.

Definition lit_val (v : value) : option ival :=
  match v with
  | VLitNat n | VLitU8 n | VLitU16 n | VLitU32 n | VLitU64 n | VLitUSize n => Some (INum n)
  | VLitStr s => Some (IStr s)
  | VErased => Some IErased
  | _ => None
  end.

Definition tag_of (v : ival) : option N :=
  match v with
  | ICtor i _ _ => Some (ci_cidx i)
  | INum n => Some n
  | _ => None
  end.

Definition alt_for_tag (alts : list (alt_head * code)) (t : N) : option code :=
  let fix find_ctor (l : list (alt_head * code)) :=
    match l with
    | [] => None
    | (AltCtor i, k) :: l => if N.eqb (ci_cidx i) t then Some k else find_ctor l
    | _ :: l => find_ctor l
    end in
  let fix find_default (l : list (alt_head * code)) :=
    match l with
    | [] => None
    | (AltDefault, k) :: _ => Some k
    | _ :: l => find_default l
    end in
  match find_ctor alts with
  | Some k => Some k
  | None => find_default alts
  end.

Definition option_bind {A B} (f : A -> option B) (o : option A) : option B :=
  match o with Some a => f a | None => None end.

Fixpoint assocN (l : list (N * N)) (k : N) : option N :=
  match l with
  | [] => None
  | (k', v) :: l => if N.eqb k k' then Some v else assocN l k
  end.

(** The last write of the field. *)
Definition scalar_at (v : option ival) (key : N) : res ival :=
  match v with
  | Some (ICtor _ _ sc) => of_option "scalar field not written" (option_map INum (assocN (rev sc) key))
  | _ => Stuck "scalar projection of a non-object"
  end.

Definition set_scalar (ρ : ienv) (x y : N) (key : N) : res ienv :=
  match ienv_find ρ x, ienv_find ρ y with
  | Some (ICtor i objs sc), Some (INum m) => Ok ((x, ICtor i objs (app sc [(key, m)])) :: ρ)
  | _, _ => Stuck "uset/sset on a non-object or a non-number"
  end.

Definition param_vars (ps : list param) : list N := map fst ps.

Section Interp.
  Variable P : iprog.

  Fixpoint eval_code (n : nat) (ρ : ienv) (c : code) {struct n} : res ival :=
    match n with
    | O => Timeout
    | S n =>
      match c with
      | CLet x _ v k => w <- eval_let n ρ v ;; eval_code n ((x, w) :: ρ) k
      | CJp j ps b k => eval_code n ((j, IJp ρ (param_vars ps) b) :: ρ) k
      | CJmp j args =>
        vs <- arg_vals ρ args ;;
        match ienv_find ρ j with
        | Some (IJp ρ' ps body) =>
          if Nat.eqb (length ps) (length vs) then eval_code n (bind_params ρ' ps vs) body
          else Stuck "jmp: wrong number of arguments"
        | _ => Stuck "jmp: not a join point"
        end
      | CCases x alts =>
        match option_bind tag_of (ienv_find ρ x) with
        | Some t =>
          match alt_for_tag alts t with
          | Some k => eval_code n ρ k
          | None => Stuck "cases: no alternative"
          end
        | None => Stuck "cases: no tag"
        end
      | CRet x => of_option "ret: unbound variable" (ienv_find ρ x)
      | CUset x i y k => ρ' <- set_scalar ρ x y i ;; eval_code n ρ' k
      | CSset x m off y _ k => ρ' <- set_scalar ρ x y (m + off) ;; eval_code n ρ' k
      | CUnreach => Stuck "unreach"
      end
    end

  with eval_let (n : nat) (ρ : ienv) (v : value) {struct n} : res ival :=
    match n with
    | O => Timeout
    | S n =>
      match v with
      | VCtor i args =>
        vs <- arg_vals ρ args ;;
        if N.eqb (N.of_nat (length vs)) (ci_size i) then Ok (ICtor i vs []) else Stuck "ctor: wrong number of fields"
      | VOproj i x =>
        match ienv_find ρ x with
        | Some (ICtor _ objs _) => of_option "oproj: no such field" (nth_opt objs i)
        | _ => Stuck "oproj of a non-object"
        end
      | VUproj i x => scalar_at (ienv_find ρ x) i
      | VSproj m off x => scalar_at (ienv_find ρ x) (m + off)
      | VFap f args => vs <- arg_vals ρ args ;; call_decl n f vs
      | VPap f args =>
        vs <- arg_vals ρ args ;;
        match arity P f with
        | Some ar => if Nat.ltb (length vs) ar then Ok (IPap f vs) else Stuck "pap: not partial"
        | None => Stuck ("pap: unknown name " ++ f)
        end
      | VAp f args =>
        vs <- arg_vals ρ args ;;
        match ienv_find ρ f with
        | Some w => apply_val n w vs
        | None => Stuck "ap: unbound variable"
        end
      | _ => of_option "literal" (lit_val v)
      end
    end

  with call_decl (n : nat) (f : string) (vs : list ival) {struct n} : res ival :=
    match n with
    | O => Timeout
    | S n =>
      match ip_decl P f with
      | Some (Decl _ ps _ body) =>
        if Nat.eqb (length ps) (length vs) then eval_code n (bind_params [] (param_vars ps) vs) body
        else Stuck "call: wrong number of arguments"
      | Some (ExternDecl _ _ _) => Stuck ("call of an extern declaration " ++ f)
      | None =>
        match ip_prim P f with
        | Some (ar, g) =>
          if Nat.eqb ar (length vs) then of_option ("builtin " ++ f ++ " stuck") (g vs)
          else Stuck "builtin: wrong number of arguments"
        | None => Stuck ("unknown name " ++ f)
        end
      end
    end

  with apply_val (n : nat) (v : ival) (vs : list ival) {struct n} : res ival :=
    match n with
    | O => Timeout
    | S n =>
      match vs with
      | [] => Ok v
      | _ :: _ =>
        match v with
        | IPap f us =>
          let all := app us vs in
          match arity P f with
          | Some ar =>
            if Nat.ltb (length all) ar then Ok (IPap f all)
            else r <- call_decl n f (firstn ar all) ;; apply_val n r (skipn ar all)
          | None => Stuck "ap: unknown name"
          end
        | _ => Stuck "ap: not a closure"
        end
      end
    end.

  (** Run a declaration without parameters; a declaration with parameters is a closure. *)
  Definition eval_decl (fuel : nat) (c : string) : res ival :=
    match ip_decl P c with
    | Some (Decl _ ps _ body) =>
      match ps with [] => eval_code fuel [] body | _ => Ok (IPap c []) end
    | _ => Stuck ("no declaration " ++ c)
    end.
End Interp.

(** ** Results *)

Fixpoint result_of_ival (v : ival) : option result :=
  match v with
  | IErased => Some RErased
  | INum n => Some (RNum n)
  | IStr s => Some (RStr s)
  | ICtor i objs sc =>
    let fix go (l : list ival) : option (list result) :=
      match l with
      | [] => Some []
      | v :: l => match result_of_ival v, go l with Some r, Some rs => Some (r :: rs) | _, _ => None end
      end in
    option_map (fun rs => RObj i rs sc) (go objs)
  | IPap f args =>
    let fix go (l : list ival) : option (list result) :=
      match l with
      | [] => Some []
      | v :: l => match result_of_ival v, go l with Some r, Some rs => Some (r :: rs) | _, _ => None end
      end in
    option_map (RPap f) (go args)
  | IJp _ _ _ => None
  end.

Definition ctor_info_eqb (a b : ctor_info) : bool :=
  (ci_name a =? ci_name b) && N.eqb (ci_cidx a) (ci_cidx b) && N.eqb (ci_size a) (ci_size b)
  && N.eqb (ci_usize a) (ci_usize b) && N.eqb (ci_ssize a) (ci_ssize b).

Fixpoint scalars_eqb (a b : list (N * N)) : bool :=
  match a, b with
  | [], [] => true
  | (k, v) :: a, (k', v') :: b => N.eqb k k' && N.eqb v v' && scalars_eqb a b
  | _, _ => false
  end.

Fixpoint result_eqb (a b : result) : bool :=
  let fix all2 (l1 l2 : list result) : bool :=
    match l1, l2 with
    | [], [] => true
    | x :: l1, y :: l2 => result_eqb x y && all2 l1 l2
    | _, _ => false
    end in
  match a, b with
  | RErased, RErased => true
  | RNum n, RNum m => N.eqb n m
  | RStr s, RStr t => s =? t
  | RObj i os ss, RObj j ot st => ctor_info_eqb i j && all2 os ot && scalars_eqb ss st
  | RPap f xs, RPap g ys => (f =? g) && all2 xs ys
  | _, _ => false
  end.

(** The outcome of running the entry of an exported program against its
    expected result. *)
Inductive outcome : Set :=
| Agree (r : result)
| Disagree (got expected : result)
| OStuck (msg : string)
| OTimeout
| NotFirstOrder.

Definition run_program (fuel : nat) (p : program) : outcome :=
  match eval_decl (iprog_of p) fuel (prog_entry p) with
  | Ok v =>
    match result_of_ival v with
    | Some r => if result_eqb r (prog_expected p) then Agree r else Disagree r (prog_expected p)
    | None => NotFirstOrder
    end
  | Stuck s => OStuck s
  | Timeout => OTimeout
  end.
