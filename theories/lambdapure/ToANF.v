(** * λpure to CertiRocq's λANF

    The translation into direct-style λANF (the input of
    [compile_LambdaANF], as produced by [compile_LambdaANF_ANF] from λ□).

    * Declarations with parameters, the builtins they call and the curried
      wrappers become one mutually recursive [Efun] block. A declaration
      without parameters ([_closed_k], the entry) is a value, computed once
      before the entry in dependency order, unless a function refers to it
      (directly or through another such declaration): then it is a function
      of no argument in the block, run at each call, as in the λpure
      semantics.
    * [fap f ys] is an exact-arity call ([Eletapp]). [pap] and [ap] go
      through curried wrappers: a global [f] of arity [n >= 2] that is partially applied somewhere gets a wrapper
      [f_c x1 = fun x2 => ... fun xn => f x1 ... xn]; [pap f ys] applies the
      wrapper to [ys] one argument at a time ([f_c] itself if [ys = []]),
      [ap x ys] applies [x] one argument at a time. For [n = 1] the wrapper
      is [f].
    * Constructors: the [ctor_env] is built from the [inductives] section
      (and [List], [Array], [Bool], used by the builtins, when absent). The
      fields of a λANF constructor are the runtime fields of the Lean
      constructor in Lean order (object, [usize] and scalar fields, without
      the erased ones); the [uset]/[sset] that follow an allocation are folded
      into its [Econstr]; [oproj]/[uproj]/[sproj] become [Eproj] at the index
      of the field in that layout.
    * A binder of enumeration type [(enum I t)] holds a nullary constructor
      of [I]: its literals become [Econstr] of the constructor with that
      [cidx], a [cases] on it an [Ecase] on those constructors.
    * Erased values are the nullary constructor [default_ctor_tag] (the
      translation of λ□'s [tBox]); [unreach] is [Ehalt] of such a value.
    * Join points are local functions, [jmp] a tail call ([Eapp]).
    * Builtins are functions of the block over 63-bit primitive integers
      ([Eprim] on [PrimInt63] operations): [Nat] as [natPrims63] of the λ□
      route (correct on the runs in which every [Nat] stays below [2^63], a
      hypothesis on the run), the fixed-width types of width [w < 63] by
      masking with [2^w - 1]; [UInt64]/[USize] without masking (the same kind
      of hypothesis); [Bool] results are the primitive comparisons, whose
      results are [Bool] with [false]/[true] of ordinals 0/1 on both C and
      Wasm. A builtin without a λANF implementation is a translation error.
      A saturated call of a builtin of [inline_ops] ([Nat] arithmetic and
      comparisons) is translated to its primitive operations at the call
      ([inline_ctx]), not to a call. *)

From Stdlib Require Import List NArith ZArith Bool Uint63.
From MetaRocq.Utils Require Import bytestring MRString.
From MetaRocq.Common Require Import BasicAst Kernames.
From CertiRocq.Common Require Import AstCommon Pipeline_utils.
From CertiRocq.LambdaANF Require Import term toplevel.
From Peregrine.lambdapure Require Import Syntax.

Import ListNotations.
Local Open Scope bs_scope.

(** ** A state and error monad for fresh variables *)

Definition TM (A : Type) := positive -> sum string (A * positive).

Definition tret {A} (a : A) : TM A := fun s => inr (a, s).
Definition tbind {A B} (m : TM A) (f : A -> TM B) : TM B :=
  fun s => match m s with inl e => inl e | inr (a, s') => f a s' end.
Definition tfail {A} (msg : string) : TM A := fun _ => inl ("lambdapure to λANF: " ++ msg).
Definition fresh : TM var := fun s => inr (s, Pos.succ s).

Local Notation "x <- m ;; k" := (tbind m (fun x => k)) (at level 61, m at next level, right associativity).
Local Notation "' p <- m ;; k" := (tbind m (fun x => match x with p => k end))
  (at level 61, p pattern, m at next level, right associativity).

Fixpoint tmap {A B} (f : A -> TM B) (l : list A) : TM (list B) :=
  match l with
  | [] => tret []
  | a :: l => b <- f a ;; bs <- tmap f l ;; tret (b :: bs)
  end.

Fixpoint lookup {A} (l : list (string * A)) (k : string) : option A :=
  match l with
  | [] => None
  | (k', a) :: l => if k =? k' then Some a else lookup l k
  end.

Fixpoint lookupN {A} (l : list (N * A)) (k : N) : option A :=
  match l with
  | [] => None
  | (k', a) :: l => if N.eqb k k' then Some a else lookupN l k
  end.

Definition opt_to_tm {A} (msg : string) (o : option A) : TM A :=
  match o with Some a => tret a | None => tfail msg end.

(** ** Tags *)

Definition box_tag : ctor_tag := default_ctor_tag.            (* 99, as for λ□'s [tBox] *)
Definition first_ctor_tag : ctor_tag := 100%positive.
Definition first_ind_tag : ind_tag := 100%positive.

(** The function tag of arity [n]. *)
Definition ft (n : nat) : fun_tag := Pos.of_nat (n + 20).

(** ** Constructors *)

Record cinfo := mk_cinfo {
  c_tag    : ctor_tag;
  c_ind    : string;
  c_size   : N;               (* object fields *)
  c_usize  : N;
  c_layout : list field       (* runtime fields, in Lean order *)
}.

Definition runtime_field (f : field) : bool :=
  match f with FErased | FVoid => false | _ => true end.

(** The inductive of strings: a list of characters. *)
Definition str_ind : string := "String.chars".
Definition str_nil : string := "String.chars.nil".
Definition str_cons : string := "String.chars.cons".

(** The code points of a UTF-8 byte sequence (a malformed sequence is read
    byte by byte). *)
Fixpoint utf8_decode (l : list N) : list N :=
  let cont (b : N) := N.eqb (N.land b 192) 128 in
  match l with
  | [] => []
  | b0 :: r0 =>
    if N.ltb b0 128 then b0 :: utf8_decode r0
    else match r0 with
         | b1 :: r1 =>
           if N.eqb (N.land b0 224) 192 && cont b1 then
             (N.land b0 31 * 64 + N.land b1 63)%N :: utf8_decode r1
           else match r1 with
                | b2 :: r2 =>
                  if N.eqb (N.land b0 240) 224 && cont b1 && cont b2 then
                    (N.land b0 15 * 4096 + N.land b1 63 * 64 + N.land b2 63)%N :: utf8_decode r2
                  else match r2 with
                       | b3 :: r3 =>
                         if N.eqb (N.land b0 248) 240 && cont b1 && cont b2 && cont b3 then
                           (N.land b0 7 * 262144 + N.land b1 63 * 4096 + N.land b2 63 * 64 + N.land b3 63)%N
                             :: utf8_decode r3
                         else b0 :: utf8_decode r0
                       | [] => b0 :: utf8_decode r0
                       end
                | [] => b0 :: utf8_decode r0
                end
         | [] => [b0]
         end
  end.

Definition code_points (s : string) : list N :=
  utf8_decode (map Byte.to_N (String.print s)).

(** The builtin inductives, used by the builtins and by the result of
    [Nat.decEq] and so on; added when the program does not list them. *)
Definition builtin_inductives : list inductive :=
  [ mk_inductive "Bool" 0 TU8
      [ mk_constructor "Bool.false" 0 0 0 (mk_ctor_info "Bool.false" 0 0 0 0) [];
        mk_constructor "Bool.true" 1 0 0 (mk_ctor_info "Bool.true" 1 0 0 0) [] ];
    mk_inductive "List" 1 TTObj
      [ mk_constructor "List.nil" 0 1 0 (mk_ctor_info "List.nil" 0 0 0 0) [];
        mk_constructor "List.cons" 1 1 2 (mk_ctor_info "List.cons" 1 2 0 0)
          [FObject 0 TTObj; FObject 1 TTObj] ];
    mk_inductive "Array" 1 TObj
      [ mk_constructor "Array.mk" 0 1 1 (mk_ctor_info "Array.mk" 0 1 0 0) [FObject 0 TTObj] ];
    mk_inductive "Int" 0 TTObj
      [ mk_constructor "Int.ofNat" 0 0 1 (mk_ctor_info "Int.ofNat" 0 1 0 0) [FObject 0 TTObj];
        mk_constructor "Int.negSucc" 1 0 1 (mk_ctor_info "Int.negSucc" 1 1 0 0) [FObject 0 TTObj] ];
    (* A [String] is the list of its characters (Unicode code points, as
       63-bit primitive integers), with constructors of its own. *)
    mk_inductive str_ind 0 TObj
      [ mk_constructor str_nil 0 0 0 (mk_ctor_info str_nil 0 0 0 0) [];
        mk_constructor str_cons 1 0 2 (mk_ctor_info str_cons 1 2 0 0) [FObject 0 TObj; FObject 1 TObj] ] ].

Definition all_inductives (is : list inductive) : list inductive :=
  app is (List.filter (fun i => negb (existsb (fun j => ind_name j =? ind_name i) is)) builtin_inductives).

Record cenv_data := mk_cenv_data {
  cd_ctors : list (string * cinfo);                (* by constructor name *)
  cd_inds  : list (string * list (N * ctor_tag));   (* inductive: cidx -> tag *)
  cd_cenv  : ctor_env;
  cd_next_ctag : ctor_tag;
  cd_next_itag : ind_tag
}.

Definition build_cenv (is : list inductive) : cenv_data :=
  let box_info := {| ctor_name := nAnon; ctor_ind_name := nAnon; ctor_ind_tag := default_ind_tag;
                     ctor_arity := 0; ctor_ordinal := 0 |} in
  let fix ctors (iname : string) (it : ind_tag) (cs : list constructor) (ct : ctor_tag)
                (unboxed boxed : N) (acc : cenv_data) : cenv_data * ctor_tag :=
    match cs with
    | [] => (acc, ct)
    | c :: cs =>
      let lay := List.filter runtime_field (cstr_fields c) in
      let ar := N.of_nat (length lay) in
      let isunb := N.eqb ar 0 in
      let info := {| ctor_name := nNamed (cstr_name c); ctor_ind_name := nNamed iname;
                     ctor_ind_tag := it; ctor_arity := ar;
                     ctor_ordinal := if isunb then unboxed else boxed |} in
      let ci := cstr_info c in
      let acc := mk_cenv_data
                   ((cstr_name c, mk_cinfo ct iname (ci_size ci) (ci_usize ci) lay) :: cd_ctors acc)
                   (cd_inds acc) (M.set ct info (cd_cenv acc)) (cd_next_ctag acc) (cd_next_itag acc) in
      ctors iname it cs (Pos.succ ct)
            (if isunb then N.succ unboxed else unboxed) (if isunb then boxed else N.succ boxed) acc
    end in
  let fix inds (is : list inductive) (ct : ctor_tag) (it : ind_tag) (acc : cenv_data) : cenv_data :=
    match is with
    | [] => mk_cenv_data (cd_ctors acc) (cd_inds acc) (cd_cenv acc) ct it
    | i :: is =>
      let '(acc, ct') := ctors (ind_name i) it (ind_ctors i) ct 0%N 0%N acc in
      let tags := map (fun c => (cstr_cidx c,
                                 match lookup (cd_ctors acc) (cstr_name c) with
                                 | Some ci => c_tag ci | None => box_tag end)) (ind_ctors i) in
      inds is ct' (Pos.succ it)
           (mk_cenv_data (cd_ctors acc) ((ind_name i, tags) :: cd_inds acc) (cd_cenv acc) ct' it)
    end in
  inds (all_inductives is) first_ctor_tag first_ind_tag
       (mk_cenv_data [] [] (M.set box_tag box_info (M.empty _)) first_ctor_tag first_ind_tag).

(** The position of a field in the λANF layout. *)
Fixpoint position {A} (p : A -> bool) (l : list A) : option N :=
  match l with
  | [] => None
  | a :: l => if p a then Some 0%N else option_map N.succ (position p l)
  end.

Definition oproj_index (ci : cinfo) (i : N) : option N :=
  match c_layout ci with
  | [] => None
  | lay => position (fun f => match f with FObject j _ => N.eqb i j | _ => false end) lay
  end.

Definition uproj_index (ci : cinfo) (i : N) : option N :=
  position (fun f => match f with FUSize j => N.eqb i j | _ => false end) (c_layout ci).

Definition sproj_index (ci : cinfo) (n off : N) : option N :=
  if N.eqb n (c_size ci + c_usize ci) then
    position (fun f => match f with FScalar _ o _ => N.eqb o off | _ => false end) (c_layout ci)
  else None.

(** ** Primitive operations *)

Definition primInt63ModPath : modpath :=
  MPfile [ "PrimInt63"; "Int63"; "Cyclic"; "Numbers"; "Corelib" ].

(** The [PrimInt63] operations used by the builtins, with their C names
    ([prim_int63.h]) and identifiers. *)
Definition prim_ops : list (string * positive) :=
  [("add", 1); ("sub", 2); ("mul", 3); ("div", 4); ("mod", 5); ("land", 6); ("lor", 7);
   ("lxor", 8); ("lsl", 9); ("lsr", 10); ("eqb", 11); ("ltb", 12); ("leb", 13)]%positive.

Definition prim_base : positive := 100.
Definition prim_id (k : positive) : positive := (prim_base + k)%positive.

Definition prim_list : list (primitive * positive) :=
  map (fun '(s, k) =>
         ({| prim_name := (primInt63ModPath, s); prim_target := "prim_int63_" ++ s;
             prim_arity := 2; prim_alloc := false |}, prim_id k)) prim_ops.

Definition first_var : positive := 200.

Definition pop (s : string) : positive :=
  match lookup prim_ops s with Some k => prim_id k | None => prim_id 1 end.

Definition prim_int (z : Z) : primitive_value := existT _ AstCommon.primInt (Uint63.of_Z z).

(** ** Globals *)

Inductive ginfo :=
| GFun (f : var) (ar : nat) (wrap : var)   (* a function of the block, its curried entry *)
| GVal (x : var).                          (* a value bound before the entry *)

Record genv := mk_genv {
  g_globals : list (string * ginfo);
  g_cd      : cenv_data
}.

Record lenv := mk_lenv {
  l_vars    : list (N * var);
  l_jps     : list (N * (var * nat));
  l_known   : list (N * string);                    (* the constructor of a variable, when known *)
  l_enum    : list (N * string);                    (* binders of enumeration type *)
  l_pending : list (N * (string * list var * list (N * var)))
    (* allocations whose scalar fields are being written: constructor, object
       fields, scalar fields by key *)
}.

Definition lenv0 := mk_lenv [] [] [] [] [].

Definition with_var (σ : lenv) (x : N) (v : var) : lenv :=
  mk_lenv ((x, v) :: l_vars σ) (l_jps σ) (l_known σ) (l_enum σ) (l_pending σ).
Definition with_jp (σ : lenv) (j : N) (v : var) (n : nat) : lenv :=
  mk_lenv (l_vars σ) ((j, (v, n)) :: l_jps σ) (l_known σ) (l_enum σ) (l_pending σ).
Definition with_known (σ : lenv) (x : N) (c : string) : lenv :=
  mk_lenv (l_vars σ) (l_jps σ) ((x, c) :: l_known σ) (l_enum σ) (l_pending σ).
Definition with_enum (σ : lenv) (x : N) (bt : btype) : lenv :=
  match bt with
  | BEnum i _ => mk_lenv (l_vars σ) (l_jps σ) (l_known σ) ((x, i) :: l_enum σ) (l_pending σ)
  | BTy _ => σ
  end.
Definition with_pending (σ : lenv) (p : list (N * (string * list var * list (N * var)))) : lenv :=
  mk_lenv (l_vars σ) (l_jps σ) (l_known σ) (l_enum σ) p.

Definition get_var (σ : lenv) (x : N) : TM var :=
  opt_to_tm "unbound variable" (lookupN (l_vars σ) x).

(** An expression with a hole, as a function. *)
Definition ctx := exp -> exp.
Definition hole : ctx := fun e => e.

Definition box_var : TM (var * ctx) :=
  b <- fresh ;; tret (b, fun e => Econstr b box_tag [] e).

Definition tr_arg (σ : lenv) (a : arg) : TM (var * ctx) :=
  match a with
  | AVar x => v <- get_var σ x ;; tret (v, hole)
  | AErased => box_var
  end.

Fixpoint tr_args (σ : lenv) (args : list arg) : TM (list var * ctx) :=
  match args with
  | [] => tret ([], hole)
  | a :: args =>
    '(v, C) <- tr_arg σ a ;; '(vs, C') <- tr_args σ args ;;
    tret (v :: vs, fun e => C (C' e))
  end.

(** Apply a closure to arguments one at a time; [x] receives the result. *)
Fixpoint apply_one_by_one (f : var) (ys : list var) (x : var) : TM ctx :=
  match ys with
  | [] => tfail "application to no argument"
  | [y] => tret (fun e => Eletapp x f (ft 1) [y] e)
  | y :: ys =>
    t <- fresh ;; C <- apply_one_by_one t ys x ;;
    tret (fun e => Eletapp t f (ft 1) [y] (C e))
  end.

Definition enum_tag (G : genv) (ind : string) (n : N) : TM ctor_tag :=
  match lookup (cd_inds (g_cd G)) ind with
  | Some tags => opt_to_tm ("no constructor " ++ string_of_nat (N.to_nat n) ++ " of " ++ ind) (lookupN tags n)
  | None => tfail ("unknown enumeration " ++ ind)
  end.

Definition get_ctor (G : genv) (c : string) : TM cinfo :=
  opt_to_tm ("unknown constructor " ++ c) (lookup (cd_ctors (g_cd G)) c).

(** The constructor of a projected variable: known from an enclosing [cases] or
    allocation, else the only constructor of a single-constructor inductive
    with enough object fields. *)
Definition ctor_of (G : genv) (σ : lenv) (x : N) (i : N) : TM (string * cinfo) :=
  match lookupN (l_known σ) x with
  | Some c => ci <- get_ctor G c ;; tret (c, ci)
  | None =>
    let single := List.filter (fun '(_, tags) => Nat.eqb (length tags) 1) (cd_inds (g_cd G)) in
    let cands := List.filter (fun '(c, ci) =>
                           existsb (fun '(iname, _) => iname =? c_ind ci) single
                           && N.ltb i (c_size ci)) (cd_ctors (g_cd G)) in
    match cands with
    | [c] => tret c
    | _ => tfail "projection of a variable whose constructor is not known"
    end
  end.

(** Emit the allocations whose scalar fields are written, each field with its
    last write. *)
Definition flush (G : genv) (σ : lenv) : TM (ctx * lenv) :=
  let fix go (p : list (N * (string * list var * list (N * var)))) : TM ctx :=
    match p with
    | [] => tret hole
    | (x, (c, objs, scs)) :: p =>
      ci <- get_ctor G c ;;
      v <- get_var σ x ;;
      fields <- tmap (fun f =>
                        match f with
                        | FObject i _ => opt_to_tm "object field" (nth_error objs (N.to_nat i))
                        | FUSize i => opt_to_tm "usize field not written" (lookupN (rev scs) i)
                        | FScalar _ off _ =>
                          opt_to_tm "scalar field not written" (lookupN (rev scs) (c_size ci + c_usize ci + off))
                        | _ => tfail "erased field in a layout"
                        end) (c_layout ci) ;;
      C <- go p ;;
      tret (fun e => Econstr v (c_tag ci) fields (C e))
    end in
  C <- go (rev (l_pending σ)) ;; tret (C, with_pending σ []).

Definition is_pending (σ : lenv) (x : N) : bool :=
  match lookupN (l_pending σ) x with Some _ => true | None => false end.

Definition add_scalar (σ : lenv) (x : N) (key : N) (y : var) : lenv :=
  with_pending σ (map (fun '(z, (c, objs, scs)) =>
                         if N.eqb z x then (z, (c, objs, app scs [(key, y)])) else (z, (c, objs, scs)))
                      (l_pending σ)).

(** ** Values *)

(** Translate [let x := v]; returns the context and the environment for the
    continuation. *)
(** The list of the code points [cs] of a string literal, from its end:
    [tl] is the list built so far, [C] the context that builds it. *)
Fixpoint str_build (tc : ctor_tag) (cs : list N) (tl : var) (C : ctx) : TM (var * ctx) :=
  match cs with
  | [] => tret (tl, C)
  | c :: cs =>
    cv <- fresh ;; r <- fresh ;;
    str_build tc cs r (fun e => C (Eprim_val cv (prim_int (Z.of_N c)) (Econstr r tc [cv; tl] e)))
  end.

(** ** Builtins as primitive operations

    A call of one of these builtins with its two arguments is translated to
    the primitive operations themselves, without a call of its function in
    the block: one [Eprim] for the operations that are one [PrimInt63]
    operation, the operation and the mask [2^w - 1] for [add] and [mul] of
    width [w < 63] (as [masked]), and for [Nat.sub] (truncated) a chain of primitive operations
    without a [case]: with [h = (a >>> 1) - (b >>> 1) - (b mod 2) * (1 - a mod 2)],
    [a < b] iff [h < 0], read as bit 62 of [h]; the result is
    [(a - b) * (1 - (h >>> 62))]. The operations do not allocate
    ([prim_alloc := false]): no function is called and no frame is pushed. *)
Inductive inline_kind := IOp (o : string) | IMask (o : string) (w : N) | ISub.

Definition inline_ops : list (string * inline_kind) :=
  [("Nat.add", IOp "add"); ("Nat.mul", IOp "mul"); ("Nat.div", IOp "div");
   ("Nat.mod", IOp "mod"); ("Nat.land", IOp "land"); ("Nat.lor", IOp "lor");
   ("Nat.xor", IOp "lxor"); ("Nat.shiftLeft", IOp "lsl"); ("Nat.shiftRight", IOp "lsr");
   ("Nat.beq", IOp "eqb"); ("Nat.decEq", IOp "eqb"); ("Nat.blt", IOp "ltb");
   ("Nat.decLt", IOp "ltb"); ("Nat.ble", IOp "leb"); ("Nat.decLe", IOp "leb");
   ("Nat.sub", ISub);
   ("UInt8.decEq", IOp "eqb"); ("UInt8.beq", IOp "eqb"); ("UInt8.decLt", IOp "ltb");
   ("UInt8.blt", IOp "ltb"); ("UInt8.decLe", IOp "leb"); ("UInt8.ble", IOp "leb");
   ("UInt8.add", IMask "add" 8); ("UInt8.mul", IMask "mul" 8); ("UInt16.decEq", IOp "eqb");
   ("UInt16.beq", IOp "eqb"); ("UInt16.decLt", IOp "ltb"); ("UInt16.blt", IOp "ltb");
   ("UInt16.decLe", IOp "leb"); ("UInt16.ble", IOp "leb"); ("UInt16.add", IMask "add" 16);
   ("UInt16.mul", IMask "mul" 16); ("UInt32.decEq", IOp "eqb"); ("UInt32.beq", IOp "eqb");
   ("UInt32.decLt", IOp "ltb"); ("UInt32.blt", IOp "ltb"); ("UInt32.decLe", IOp "leb");
   ("UInt32.ble", IOp "leb"); ("UInt32.add", IMask "add" 32); ("UInt32.mul", IMask "mul" 32);
   ("UInt64.decEq", IOp "eqb"); ("UInt64.beq", IOp "eqb"); ("UInt64.decLt", IOp "ltb");
   ("UInt64.blt", IOp "ltb"); ("UInt64.decLe", IOp "leb"); ("UInt64.ble", IOp "leb");
   ("UInt64.add", IOp "add"); ("UInt64.mul", IOp "mul"); ("USize.decEq", IOp "eqb");
   ("USize.beq", IOp "eqb"); ("USize.decLt", IOp "ltb"); ("USize.blt", IOp "ltb");
   ("USize.decLe", IOp "leb"); ("USize.ble", IOp "leb"); ("USize.add", IOp "add");
   ("USize.mul", IOp "mul")]%N.

Definition inline_op (f : string) : option inline_kind := lookup inline_ops f.

(** The comparisons return [Bool]: the constructor environment has its tags. *)
Definition has_bool (cd : cenv_data) : bool :=
  match lookup (cd_inds cd) "Bool" with
  | Some tags => match lookupN tags 0, lookupN tags 1 with Some _, Some _ => true | _, _ => false end
  | None => false
  end.

Definition inline_args (cd : cenv_data) (f : string) (vs : list var) : option (inline_kind * var * var) :=
  if has_bool cd then
    match inline_op f, vs with
    | Some k, [a; b] => Some (k, a, b)
    | _, _ => None
    end
  else None.

(** The code of an inlined builtin on [a], [b], with result [x']. *)
Definition inline_ctx (k : inline_kind) (a b x' : var) : TM ctx :=
  match k with
  | IOp o => tret (fun e => Eprim x' (pop o) [a; b] e)
  | IMask o w =>
    t <- fresh ;; m <- fresh ;;
    tret (fun e => Eprim t (pop o) [a; b]
                     (Eprim_val m (prim_int (Z.of_N (2 ^ w - 1))) (Eprim x' (pop "land") [t; m] e)))
  | ISub =>
    c1 <- fresh ;; c2 <- fresh ;; c62 <- fresh ;; ha <- fresh ;; hb <- fresh ;;
    a0 <- fresh ;; b0 <- fresh ;; na <- fresh ;; c <- fresh ;; q <- fresh ;;
    t <- fresh ;; bw <- fresh ;; kp <- fresh ;; d <- fresh ;;
    tret (fun e =>
      Eprim_val c1 (prim_int 1) (Eprim_val c2 (prim_int 2) (Eprim_val c62 (prim_int 62)
      (Eprim ha (pop "lsr") [a; c1] (Eprim hb (pop "lsr") [b; c1]
      (Eprim a0 (pop "mod") [a; c2] (Eprim b0 (pop "mod") [b; c2]
      (Eprim na (pop "sub") [c1; a0] (Eprim c (pop "mul") [b0; na]
      (Eprim q (pop "sub") [ha; hb] (Eprim t (pop "sub") [q; c]
      (Eprim bw (pop "lsr") [t; c62] (Eprim kp (pop "sub") [c1; bw]
      (Eprim d (pop "sub") [a; b] (Eprim x' (pop "mul") [d; kp] e)))))))))))))))
  end.

Definition tr_let (G : genv) (σ : lenv) (x : N) (bt : btype) (v : value) : TM (ctx * lenv) :=
  let σe := with_enum σ x bt in
  let bind_new (mk : var -> TM ctx) : TM (ctx * lenv) :=
    x' <- fresh ;; C <- mk x' ;; tret (C, with_var σe x x') in
  let lit (n : N) : TM (ctx * lenv) :=
    match bt with
    | BEnum ind _ =>
      t <- enum_tag G ind n ;; bind_new (fun x' => tret (fun e => Econstr x' t [] e))
    | BTy _ =>
      if N.ltb n (2 ^ 63) then bind_new (fun x' => tret (fun e => Eprim_val x' (prim_int (Z.of_N n)) e))
      else tfail "literal out of the 63-bit range"
    end in
  match v with
  | VLitNat n | VLitU8 n | VLitU16 n | VLitU32 n | VLitU64 n | VLitUSize n => lit n
  | VLitStr s =>
    (* the list of the code points, built from its end *)
    nil_c <- get_ctor G str_nil ;; cons_c <- get_ctor G str_cons ;;
    n0 <- fresh ;;
    '(r, C) <- str_build (c_tag cons_c) (rev (code_points s)) n0 (fun e => Econstr n0 (c_tag nil_c) [] e) ;;
    tret (C, with_var σe x r)
  | VErased => bind_new (fun x' => tret (fun e => Econstr x' box_tag [] e))
  | VCtor ci args =>
    c <- get_ctor G (ci_name ci) ;;
    '(vs, C) <- tr_args σ args ;;
    x' <- fresh ;;
    let σ' := with_known (with_var σe x x') x (ci_name ci) in
    if N.eqb (ci_usize ci) 0 && N.eqb (ci_ssize ci) 0 then
      match c_layout c with
      | [] =>
        match vs with
        | [] => tret (fun e => C (Econstr x' (c_tag c) [] e), σ')
        | _ => tfail ("fields given to a constructor without layout " ++ ci_name ci)
        end
      | _ =>
        fields <- tmap (fun f => match f with
                                 | FObject i _ => opt_to_tm "object field" (nth_error vs (N.to_nat i))
                                 | _ => tfail "scalar field of a constructor without scalars"
                                 end) (c_layout c) ;;
        tret (fun e => C (Econstr x' (c_tag c) fields e), σ')
      end
    else tret (C, with_pending σ' ((x, (ci_name ci, vs, [])) :: l_pending σ'))
  | VOproj i y =>
    '(c, ci) <- ctor_of G σ y i ;;
    k <- opt_to_tm "oproj: no such field" (oproj_index ci i) ;;
    y' <- get_var σ y ;;
    bind_new (fun x' => tret (fun e => Eproj x' (c_tag ci) k y' e))
  | VUproj i y =>
    '(c, ci) <- ctor_of G σ y 0 ;;
    k <- opt_to_tm "uproj: no such field" (uproj_index ci i) ;;
    y' <- get_var σ y ;;
    bind_new (fun x' => tret (fun e => Eproj x' (c_tag ci) k y' e))
  | VSproj n off y =>
    '(c, ci) <- ctor_of G σ y 0 ;;
    k <- opt_to_tm "sproj: no such field" (sproj_index ci n off) ;;
    y' <- get_var σ y ;;
    bind_new (fun x' => tret (fun e => Eproj x' (c_tag ci) k y' e))
  | VFap f args =>
    match lookup (g_globals G) f with
    | Some (GVal c) =>
      match args with
      | [] => tret (hole, with_var σe x c)
      | _ => tfail ("arguments given to the value " ++ f)
      end
    | Some (GFun fv ar _) =>
      '(vs, C) <- tr_args σ args ;;
      if Nat.eqb (length vs) ar then
        match inline_args (g_cd G) f vs with
        | Some (k, a, b) => bind_new (fun x' => C' <- inline_ctx k a b x' ;; tret (fun e => C (C' e)))
        | None => bind_new (fun x' => tret (fun e => C (Eletapp x' fv (ft ar) vs e)))
        end
      else tfail ("fap with the wrong number of arguments: " ++ f)
    | None => tfail ("unknown or unsupported global " ++ f)
    end
  | VPap f args =>
    match lookup (g_globals G) f with
    | Some (GFun fv ar w) =>
      '(vs, C) <- tr_args σ args ;;
      if Nat.ltb (length vs) ar then
        match vs with
        | [] => tret (C, with_var σe x w)
        | _ => bind_new (fun x' => C' <- apply_one_by_one w vs x' ;; tret (fun e => C (C' e)))
        end
      else tfail ("pap that is not partial: " ++ f)
    | _ => tfail ("pap of an unknown global " ++ f)
    end
  | VAp y args =>
    y' <- get_var σ y ;;
    '(vs, C) <- tr_args σ args ;;
    bind_new (fun x' => C' <- apply_one_by_one y' vs x' ;; tret (fun e => C (C' e)))
  end.

(** ** Code *)

Fixpoint tr_code (G : genv) (σ : lenv) (c : code) {struct c} : TM exp :=
  match c with
  | CUset x i y k =>
    if is_pending σ x then y' <- get_var σ y ;; tr_code G (add_scalar σ x i y') k
    else tfail "uset not right after its allocation"
  | CSset x n off y _ k =>
    if is_pending σ x then y' <- get_var σ y ;; tr_code G (add_scalar σ x (n + off) y') k
    else tfail "sset not right after its allocation"
  | _ =>
    '(F, σ) <- flush G σ ;;
    e <- match c with
         | CLet x bt v k =>
           '(C, σ') <- tr_let G σ x bt v ;; e <- tr_code G σ' k ;; tret (C e)
         | CJp j ps body k =>
           j' <- fresh ;;
           ps' <- tmap (fun _ => fresh) ps ;;
           let σb := fold_left (fun σ '((p, bt), p') => with_enum (with_var σ p p') p bt)
                               (combine ps ps') σ in
           b <- tr_code G σb body ;;
           k' <- tr_code G (with_jp σ j j' (length ps)) k ;;
           tret (Efun (Fcons j' (ft (length ps)) ps' b Fnil) k')
         | CJmp j args =>
           '(j', n) <- opt_to_tm "jmp to an unknown join point" (lookupN (l_jps σ) j) ;;
           '(vs, C) <- tr_args σ args ;;
           if Nat.eqb (length vs) n then tret (C (Eapp j' (ft n) vs))
           else tfail "jmp with the wrong number of arguments"
         | CCases x alts =>
           x' <- get_var σ x ;;
           let ctor_alts := flat_map (fun '(h, _) => match h with AltCtor ci => [ci_name ci] | _ => [] end) alts in
           match ctor_alts with
           | [] =>
             (* only a default alternative *)
             match alts with
             | (_, k) :: _ => tr_code G σ k
             | [] => tfail "cases without alternatives"
             end
           | c0 :: _ =>
             ci0 <- get_ctor G c0 ;;
             tags <- opt_to_tm "cases: unknown inductive" (lookup (cd_inds (g_cd G)) (c_ind ci0)) ;;
             let fix go (l : list (alt_head * code)) : TM (list (ctor_tag * exp)) :=
               match l with
               | [] => tret []
               | (AltCtor ci, k) :: l =>
                 cc <- get_ctor G (ci_name ci) ;;
                 e <- tr_code G (with_known σ x (ci_name ci)) k ;;
                 r <- go l ;; tret ((c_tag cc, e) :: r)
               | (AltDefault, k) :: l =>
                 (* one branch per constructor without an alternative *)
                 let missing := List.filter (fun '(_, t) =>
                                          negb (existsb (fun c => match lookup (cd_ctors (g_cd G)) c with
                                                                 | Some cc => Pos.eqb (c_tag cc) t
                                                                 | None => false end) ctor_alts)) tags in
                 es <- tmap (fun '(_, t) => e <- tr_code G σ k ;; tret (t, e)) missing ;;
                 r <- go l ;; tret (app es r)
               end in
             brs <- go alts ;;
             tret (Ecase x' brs)
           end
         | CRet x => x' <- get_var σ x ;; tret (Ehalt x')
         | CUnreach => b <- fresh ;; tret (Econstr b box_tag [] (Ehalt b))
         | CUset _ _ _ _ | CSset _ _ _ _ _ _ => tfail "unreachable"
         end ;;
    tret (F e)
  end.

(** ** Builtins as λANF functions *)

(** A builtin: its arity and the body of its function, given its parameters and
    the constructors. *)
Definition bool_tags (G : genv) : TM (ctor_tag * ctor_tag) :=
  f <- enum_tag G "Bool" 0 ;; t <- enum_tag G "Bool" 1 ;; tret (f, t).

Definition binop (o : string) (ps : list var) : TM exp :=
  r <- fresh ;; tret (Eprim r (pop o) ps (Ehalt r)).

Definition masked (o : string) (w : N) (ps : list var) : TM exp :=
  if N.ltb w 63 then
    t <- fresh ;; m <- fresh ;; r <- fresh ;;
    tret (Eprim t (pop o) ps (Eprim_val m (prim_int (Z.of_N (2 ^ w - 1))) (Eprim r (pop "land") [t; m] (Ehalt r))))
  else binop o ps.

Definition mask1 (w : N) (x : var) : TM exp :=
  if N.ltb w 63 then
    m <- fresh ;; r <- fresh ;;
    tret (Eprim_val m (prim_int (Z.of_N (2 ^ w - 1))) (Eprim r (pop "land") [x; m] (Ehalt r)))
  else tret (Ehalt x).

(** [Nat.sub]: truncated. *)
Definition nat_sub (G : genv) (x y : var) : TM exp :=
  '(ft_, tt_) <- bool_tags G ;;
  c <- fresh ;; r <- fresh ;; z <- fresh ;;
  tret (Eprim c (pop "leb") [y; x]
          (Ecase c [(tt_, Eprim r (pop "sub") [x; y] (Ehalt r));
                    (ft_, Eprim_val z (prim_int 0) (Ehalt z))])).

Definition nat_pred (G : genv) (x : var) : TM exp :=
  o <- fresh ;; e <- nat_sub G x o ;; tret (Eprim_val o (prim_int 1) e).

(** [Nat.gcd]: a local recursive function [g], [gcd x y = y] if [x = 0],
    else [gcd (y mod x) x]. The recursive call is a tail call. *)
Definition gcd_body (fT tT : ctor_tag) (g x y z c m : var) : exp :=
  Eprim_val z (prim_int 0)
    (Eprim c (pop "eqb") [x; z]
       (Ecase c [(tT, Ehalt y); (fT, Eprim m (pop "mod") [y; x] (Eapp g (ft 2) [m; x]))])).

Definition nat_gcd (G : genv) (a b : var) : TM exp :=
  '(fT, tT) <- bool_tags G ;;
  g <- fresh ;; x <- fresh ;; y <- fresh ;; z <- fresh ;; c <- fresh ;; m <- fresh ;;
  tret (Efun (Fcons g (ft 2) [x; y] (gcd_body fT tT g x y z c m) Fnil) (Eapp g (ft 2) [a; b])).

(** [Nat.log2]: a local recursive function [g] with the result so far [n],
    [n] if [x <= 1], else [g (x >>> 1) (n + 1)]. *)
Definition log2_body (fT tT : ctor_tag) (g x n o c h m : var) : exp :=
  Eprim_val o (prim_int 1)
    (Eprim c (pop "leb") [x; o]
       (Ecase c [(tT, Ehalt n);
                 (fT, Eprim h (pop "lsr") [x; o] (Eprim m (pop "add") [n; o] (Eapp g (ft 2) [h; m])))])).

Definition nat_log2 (G : genv) (a : var) : TM exp :=
  '(fT, tT) <- bool_tags G ;;
  g <- fresh ;; x <- fresh ;; n <- fresh ;; o <- fresh ;; c <- fresh ;; h <- fresh ;; m <- fresh ;; z <- fresh ;;
  tret (Efun (Fcons g (ft 2) [x; n] (log2_body fT tT g x n o c h m) Fnil)
          (Eprim_val z (prim_int 0) (Eapp g (ft 2) [a; z]))).

Definition uint_widths : list (string * N) :=
  [("UInt8", 8); ("UInt16", 16); ("UInt32", 32); ("UInt64", 64); ("USize", 64)]%N.

(** The arity and body of a builtin, for the builtins that have a λANF
    implementation (the list functions are given separately). *)
Definition scalar_builtin (G : genv) (f : string) : option (nat * (list var -> TM exp)) :=
  let two (k : var -> var -> TM exp) : option (nat * (list var -> TM exp)) :=
    Some (2, fun ps => match ps with [x; y] => k x y | _ => tfail "arity" end) in
  let one (k : var -> TM exp) : option (nat * (list var -> TM exp)) :=
    Some (1, fun ps => match ps with [x] => k x | _ => tfail "arity" end) in
  let bin (o : string) := two (fun x y => binop o [x; y]) in
  if f =? "Nat.add" then bin "add"
  else if f =? "Nat.sub" then two (nat_sub G)
  else if f =? "Nat.mul" then bin "mul"
  else if f =? "Nat.div" then bin "div"
  else if f =? "Nat.mod" then bin "mod"
  else if f =? "Nat.land" then bin "land"
  else if f =? "Nat.lor" then bin "lor"
  else if f =? "Nat.xor" then bin "lxor"
  else if f =? "Nat.shiftLeft" then bin "lsl"
  else if f =? "Nat.shiftRight" then bin "lsr"
  else if f =? "Nat.pred" then one (nat_pred G)
  else if f =? "Nat.gcd" then two (nat_gcd G)
  else if f =? "Nat.log2" then one (nat_log2 G)
  else if (f =? "Nat.beq") || (f =? "Nat.decEq") then bin "eqb"
  else if (f =? "Nat.blt") || (f =? "Nat.decLt") then bin "ltb"
  else if (f =? "Nat.ble") || (f =? "Nat.decLe") then bin "leb"
  else if f =? "Char.ofNatAux" then Some (2, fun ps => match ps with [x; _] => tret (Ehalt x) | _ => tfail "arity" end)
  else
    let fix go (tys : list (string * N)) :=
      match tys with
      | [] => None
      | (ty, w) :: tys =>
        if f =? "Nat.to" ++ ty then one (mask1 w)
        else if String.prefix (ty ++ ".") f then
          let s := String.substring (String.length ty + 1) (String.length f) f in
          if s =? "add" then two (fun x y => masked "add" w [x; y])
          else if s =? "sub" then two (fun x y => masked "sub" w [x; y])
          else if s =? "mul" then two (fun x y => masked "mul" w [x; y])
          else if s =? "div" then bin "div"
          else if s =? "mod" then bin "mod"
          else if s =? "land" then bin "land"
          else if s =? "lor" then bin "lor"
          else if s =? "xor" then bin "lxor"
          else if (s =? "ofNat") || (s =? "ofNatLCNF") || (s =? "ofNatTruncate") then one (mask1 w)
          else if s =? "toNat" then one (fun x => tret (Ehalt x))
          else if (s =? "decEq") || (s =? "beq") then bin "eqb"
          else if (s =? "decLt") || (s =? "blt") then bin "ltb"
          else if (s =? "decLe") || (s =? "ble") then bin "leb"
          else if s =? "shiftLeft" then
            two (fun x y => wv <- fresh ;; b <- fresh ;; e <- masked "lsl" w [x; b] ;;
                            tret (Eprim_val wv (prim_int (Z.of_N w)) (Eprim b (pop "mod") [y; wv] e)))
          else if s =? "shiftRight" then
            two (fun x y => wv <- fresh ;; b <- fresh ;; r <- fresh ;;
                            tret (Eprim_val wv (prim_int (Z.of_N w)) (Eprim b (pop "mod") [y; wv]
                                    (Eprim r (pop "lsr") [x; b] (Ehalt r)))))
          else if s =? "complement" then
            one (fun x => m <- fresh ;; e <- masked "sub" w [m; x] ;;
                          tret (Eprim_val m (prim_int (Z.of_N (2 ^ w - 1))) e))
          else if s =? "neg" then
            one (fun x => z <- fresh ;; e <- masked "sub" w [z; x] ;; tret (Eprim_val z (prim_int 0) e))
          else if s =? "ofBitVec" then one (fun x => tret (Ehalt x))
          else if s =? "toUInt8" then one (mask1 8)
          else if s =? "toUInt16" then one (mask1 16)
          else if s =? "toUInt32" then one (mask1 32)
          else if (s =? "toUInt64") || (s =? "toUSize") then one (mask1 64)
          else go tys
        else go tys
      end in
    go uint_widths.

(** ** Programs *)

Fixpoint code_refs (c : code) : list string :=
  match c with
  | CLet _ _ v k =>
    match v with
    | VFap f _ | VPap f _ => f :: code_refs k
    | _ => code_refs k
    end
  | CJp _ _ b k => app (code_refs b) (code_refs k)
  | CCases _ alts => flat_map (fun '(_, k) => code_refs k) alts
  | CUset _ _ _ k | CSset _ _ _ _ _ k => code_refs k
  | _ => []
  end.

Fixpoint code_paps (c : code) : list string :=
  match c with
  | CLet _ _ v k =>
    match v with
    | VPap f _ => f :: code_paps k
    | _ => code_paps k
    end
  | CJp _ _ b k => app (code_paps b) (code_paps k)
  | CCases _ alts => flat_map (fun '(_, k) => code_paps k) alts
  | CUset _ _ _ k | CSset _ _ _ _ _ k => code_paps k
  | _ => []
  end.

Definition decl_body (d : decl) : option code :=
  match d with Decl _ _ _ b => Some b | ExternDecl _ _ _ => None end.

Definition decl_arity (d : decl) : nat :=
  match d with Decl _ ps _ _ | ExternDecl _ ps _ => length ps end.

Definition is_closed (d : decl) : bool :=
  match d with Decl _ [] _ _ => true | _ => false end.

Definition refs_of (ds : list decl) (n : string) : list string :=
  match find (fun d => decl_name d =? n) ds with
  | Some d => match decl_body d with Some b => code_refs b | None => [] end
  | None => []
  end.

Definition mem (s : string) (l : list string) : bool := existsb (String.eqb s) l.

Fixpoint dedup (l : list string) : list string :=
  match l with
  | [] => []
  | x :: l => let r := dedup l in if mem x r then r else x :: r
  end.

(** The declarations without parameters that functions refer to, directly or
    through such declarations: they stay functions of no argument. *)
Definition closed_in_block (ds : list decl) : list string :=
  let closed := map decl_name (List.filter is_closed ds) in
  let funs := List.filter (fun d => negb (is_closed d)) ds in
  let r0 := List.filter (fun n => mem n closed) (flat_map (fun d => match decl_body d with Some b => code_refs b | None => [] end) funs) in
  let fix grow (fuel : nat) (r : list string) :=
    match fuel with
    | O => r
    | S fuel =>
      let r' := dedup (app r (List.filter (fun n => mem n closed) (flat_map (refs_of ds) r))) in
      if Nat.eqb (length r') (length r) then r else grow fuel r'
    end in
  grow (S (length ds)) (dedup r0).

(** The other declarations without parameters reachable from the entry, in
    dependency order (depth-first postorder). *)
Definition value_order (ds : list decl) (inblock : list string) (entry : string) : list string :=
  let closed := map decl_name (List.filter is_closed ds) in
  let isval n := mem n closed && negb (mem n inblock) in
  let fix post (fuel : nat) (n : string) (acc : list string) : list string :=
    match fuel with
    | O => acc
    | S fuel =>
      if mem n acc then acc
      else
        let deps := List.filter isval (refs_of ds n) in
        let acc := fold_left (fun a d => if mem d a then a else post fuel d a) deps acc in
        if mem n acc then acc else app acc [n]
    end in
  if isval entry then post (S (length ds)) entry [] else [].

(** Sanitize a Lean name for a C identifier. *)
Definition ident_byte (c : Byte.byte) : bool :=
  let n := Byte.to_N c in
  (N.leb 97 n && N.leb n 122) || (N.leb 65 n && N.leb n 90) || (N.leb 48 n && N.leb n 57).

Definition sanitize (s : string) : string :=
  String.parse (map (fun c => if ident_byte c then c else "_"%byte) (String.print s)).

(** The list builtins, implemented by recursive functions of the block over
    [List.nil]/[List.cons] ([Array.mk l] has the list [l] as its field). *)
Record list_funs := mk_list_funs {
  lf_snoc : var;    (* snoc l x *)
  lf_len  : var;    (* length l *)
  lf_nth  : var;    (* nth l i d *)
  lf_set  : var;    (* set l i v *)
  lf_pop  : var;    (* the list without its last element *)
  lf_rep  : var;    (* replicate n v *)
  lf_pow  : var;    (* pow x n, on Nat *)
  lf_isub : var;    (* Int.subNatNat m n *)
  lf_ineg : var;    (* the Int -p, for a Nat p *)
  lf_iadd : var     (* Int.add *)
}.

Definition list_fundefs (G : genv) (L : list_funs) : TM fundefs :=
  nil_c <- get_ctor G "List.nil" ;; cons_c <- get_ctor G "List.cons" ;;
  '(fT, tT) <- bool_tags G ;;
  let nilt := c_tag nil_c in let const := c_tag cons_c in
  (* snoc l x *)
  l <- fresh ;; x <- fresh ;; n <- fresh ;; r <- fresh ;; h <- fresh ;; t <- fresh ;; t' <- fresh ;; r2 <- fresh ;;
  let snoc :=
                (Ecase l [(nilt, Econstr n nilt [] (Econstr r const [x; n] (Ehalt r)));
                          (const, Eproj h const 0 l (Eproj t const 1 l
                                    (Eletapp t' (lf_snoc L) (ft 2) [t; x] (Econstr r2 const [h; t'] (Ehalt r2)))))]) in
  (* len l *)
  l2 <- fresh ;; z <- fresh ;; t2 <- fresh ;; m <- fresh ;; o <- fresh ;; m' <- fresh ;;
  let len :=
               (Ecase l2 [(nilt, Eprim_val z (prim_int 0) (Ehalt z));
                          (const, Eproj t2 const 1 l2 (Eletapp m (lf_len L) (ft 1) [t2]
                                    (Eprim_val o (prim_int 1) (Eprim m' (pop "add") [m; o] (Ehalt m')))))]) in
  (* nth l i d *)
  l3 <- fresh ;; i <- fresh ;; d <- fresh ;; h3 <- fresh ;; t3 <- fresh ;; z3 <- fresh ;; c3 <- fresh ;;
  o3 <- fresh ;; i' <- fresh ;; r3 <- fresh ;;
  let nth :=
               (Ecase l3 [(nilt, Ehalt d);
                          (const, Eproj h3 const 0 l3 (Eproj t3 const 1 l3
                                    (Eprim_val z3 (prim_int 0) (Eprim c3 (pop "eqb") [i; z3]
                                      (Ecase c3 [(tT, Ehalt h3);
                                                 (fT, Eprim_val o3 (prim_int 1) (Eprim i' (pop "sub") [i; o3]
                                                        (Eletapp r3 (lf_nth L) (ft 3) [t3; i'; d] (Ehalt r3))))])))))]) in
  (* set l i v *)
  l4 <- fresh ;; i4 <- fresh ;; v4 <- fresh ;; h4 <- fresh ;; t4 <- fresh ;; z4 <- fresh ;; c4 <- fresh ;;
  r4 <- fresh ;; o4 <- fresh ;; i4' <- fresh ;; t4' <- fresh ;; r4' <- fresh ;;
  let set :=
               (Ecase l4 [(nilt, Ehalt l4);
                          (const, Eproj h4 const 0 l4 (Eproj t4 const 1 l4
                                    (Eprim_val z4 (prim_int 0) (Eprim c4 (pop "eqb") [i4; z4]
                                      (Ecase c4 [(tT, Econstr r4 const [v4; t4] (Ehalt r4));
                                                 (fT, Eprim_val o4 (prim_int 1) (Eprim i4' (pop "sub") [i4; o4]
                                                        (Eletapp t4' (lf_set L) (ft 3) [t4; i4'; v4]
                                                          (Econstr r4' const [h4; t4'] (Ehalt r4')))))])))))]) in
  (* pop l *)
  l5 <- fresh ;; h5 <- fresh ;; t5 <- fresh ;; t5' <- fresh ;; r5 <- fresh ;;
  let popf :=
               (Ecase l5 [(nilt, Ehalt l5);
                          (const, Eproj h5 const 0 l5 (Eproj t5 const 1 l5
                                    (Ecase t5 [(nilt, Ehalt t5);
                                               (const, Eletapp t5' (lf_pop L) (ft 1) [t5]
                                                         (Econstr r5 const [h5; t5'] (Ehalt r5)))])))]) in
  (* replicate n v *)
  n6 <- fresh ;; v6 <- fresh ;; z6 <- fresh ;; c6 <- fresh ;; e6 <- fresh ;; o6 <- fresh ;; m6 <- fresh ;;
  t6 <- fresh ;; r6 <- fresh ;;
  let repf :=
               (Eprim_val z6 (prim_int 0) (Eprim c6 (pop "eqb") [n6; z6]
                  (Ecase c6 [(tT, Econstr e6 nilt [] (Ehalt e6));
                             (fT, Eprim_val o6 (prim_int 1) (Eprim m6 (pop "sub") [n6; o6]
                                    (Eletapp t6 (lf_rep L) (ft 2) [m6; v6] (Econstr r6 const [v6; t6] (Ehalt r6)))))]))) in
  (* pow x n *)
  x7 <- fresh ;; n7 <- fresh ;; z7 <- fresh ;; c7 <- fresh ;; one7 <- fresh ;; m7 <- fresh ;; p7 <- fresh ;; r7 <- fresh ;;
  let powf :=
               (Eprim_val z7 (prim_int 0) (Eprim c7 (pop "eqb") [n7; z7]
                  (Eprim_val one7 (prim_int 1)
                    (Ecase c7 [(tT, Ehalt one7);
                               (fT, Eprim m7 (pop "sub") [n7; one7]
                                      (Eletapp p7 (lf_pow L) (ft 2) [x7; m7] (Eprim r7 (pop "mul") [x7; p7] (Ehalt r7))))])))) in
  tret (Fcons (lf_snoc L) (ft 2) [l; x] snoc (Fcons (lf_len L) (ft 1) [l2] len (Fcons (lf_nth L) (ft 3) [l3; i; d] nth
         (Fcons (lf_set L) (ft 3) [l4; i4; v4] set (Fcons (lf_pop L) (ft 1) [l5] popf
           (Fcons (lf_rep L) (ft 2) [n6; v6] repf (Fcons (lf_pow L) (ft 2) [x7; n7] powf Fnil))))))).

(** [String.decEq] on two lists of code points [sa], [sb] ([fq] is the
    function itself). *)
Definition streq_body (snil scons fT tT : ctor_tag) (fq sa sb ha ta hb tb c8 r8 f1 f2 f3 t1 : var) : exp :=
  Ecase sa [(snil, Ecase sb [(snil, Econstr t1 tT [] (Ehalt t1)); (scons, Econstr f1 fT [] (Ehalt f1))]);
            (scons, Ecase sb [(snil, Econstr f2 fT [] (Ehalt f2));
                              (scons, Eproj ha scons 0 sa (Eproj ta scons 1 sa
                                        (Eproj hb scons 0 sb (Eproj tb scons 1 sb
                                          (Eprim c8 (pop "eqb") [ha; hb]
                                            (Ecase c8 [(tT, Eletapp r8 fq (ft 2) [ta; tb] (Ehalt r8));
                                                       (fT, Econstr f3 fT [] (Ehalt f3))]))))))])].

Definition array_builtin (G : genv) (L : list_funs) (f : string) : option (nat * (list var -> TM exp)) :=
  let arr_of (a : var) (k : var -> TM exp) : TM exp :=
    arr <- get_ctor G "Array.mk" ;; l <- fresh ;; e <- k l ;; tret (Eproj l (c_tag arr) 0 a e) in
  let mk_arr (l : var) : TM exp :=
    arr <- get_ctor G "Array.mk" ;; r <- fresh ;; tret (Econstr r (c_tag arr) [l] (Ehalt r)) in
  if (f =? "Array.mkEmpty") || (f =? "Array.emptyWithCapacity") then
    Some (2, fun _ => nil_c <- get_ctor G "List.nil" ;; n <- fresh ;; e <- mk_arr n ;;
                      tret (Econstr n (c_tag nil_c) [] e))
  else if f =? "Array.mkArray0" then
    Some (1, fun _ => nil_c <- get_ctor G "List.nil" ;; n <- fresh ;; e <- mk_arr n ;;
                      tret (Econstr n (c_tag nil_c) [] e))
  else if f =? "Array.mk" then
    Some (2, fun ps => match ps with [_; l] => mk_arr l | _ => tfail "arity" end)
  else if f =? "Array.toList" then
    Some (2, fun ps => match ps with [_; a] => arr_of a (fun l => tret (Ehalt l)) | _ => tfail "arity" end)
  else if f =? "Array.push" then
    Some (3, fun ps => match ps with
                       | [_; a; x] => arr_of a (fun l => l' <- fresh ;; e <- mk_arr l' ;;
                                                         tret (Eletapp l' (lf_snoc L) (ft 2) [l; x] e))
                       | _ => tfail "arity" end)
  else if f =? "Array.size" then
    Some (2, fun ps => match ps with
                       | [_; a] => arr_of a (fun l => r <- fresh ;; tret (Eletapp r (lf_len L) (ft 1) [l] (Ehalt r)))
                       | _ => tfail "arity" end)
  else if (f =? "Array.uget") || (f =? "Array.getInternal") then
    Some (4, fun ps => match ps with
                       | [_; a; i; _] => arr_of a (fun l => b <- fresh ;; r <- fresh ;;
                                                           tret (Econstr b box_tag [] (Eletapp r (lf_nth L) (ft 3) [l; i; b] (Ehalt r))))
                       | _ => tfail "arity" end)
  else if (f =? "Array.set") || (f =? "Array.uset") then
    Some (5, fun ps => match ps with
                       | [_; a; i; v; _] => arr_of a (fun l => l' <- fresh ;; e <- mk_arr l' ;;
                                                              tret (Eletapp l' (lf_set L) (ft 3) [l; i; v] e))
                       | _ => tfail "arity" end)
  else if (f =? "Array.set!") || (f =? "Array.setIfInBounds") then
    Some (4, fun ps => match ps with
                       | [_; a; i; v] => arr_of a (fun l => l' <- fresh ;; e <- mk_arr l' ;;
                                                           tret (Eletapp l' (lf_set L) (ft 3) [l; i; v] e))
                       | _ => tfail "arity" end)
  else if f =? "Array.swap" then
    Some (6, fun ps => match ps with
                       | [_; a; i; j; _; _] =>
                         arr_of a (fun l => b <- fresh ;; x <- fresh ;; y <- fresh ;; l1 <- fresh ;; l2 <- fresh ;;
                                            e <- mk_arr l2 ;;
                                            tret (Econstr b box_tag []
                                                    (Eletapp x (lf_nth L) (ft 3) [l; i; b]
                                                    (Eletapp y (lf_nth L) (ft 3) [l; j; b]
                                                    (Eletapp l1 (lf_set L) (ft 3) [l; i; y]
                                                    (Eletapp l2 (lf_set L) (ft 3) [l1; j; x] e))))))
                       | _ => tfail "arity" end)
  else if f =? "Array.pop" then
    Some (2, fun ps => match ps with
                       | [_; a] => arr_of a (fun l => l' <- fresh ;; e <- mk_arr l' ;;
                                                     tret (Eletapp l' (lf_pop L) (ft 1) [l] e))
                       | _ => tfail "arity" end)
  else if f =? "Array.replicate" then
    Some (3, fun ps => match ps with
                       | [_; n; v] => l' <- fresh ;; e <- mk_arr l' ;; tret (Eletapp l' (lf_rep L) (ft 2) [n; v] e)
                       | _ => tfail "arity" end)
  else if f =? "Nat.pow" then
    Some (2, fun ps => match ps with
                       | [x; n] => r <- fresh ;; tret (Eletapp r (lf_pow L) (ft 2) [x; n] (Ehalt r))
                       | _ => tfail "arity" end)
  else if f =? "String.decEq" then
    (* a local recursive function on the two lists of code points *)
    Some (2, fun ps => match ps with
                       | [a; b] =>
                         '(fT, tT) <- bool_tags G ;; sn <- get_ctor G str_nil ;; sc <- get_ctor G str_cons ;;
                         fq <- fresh ;; sa <- fresh ;; sb <- fresh ;; ha <- fresh ;; ta <- fresh ;;
                         hb <- fresh ;; tb <- fresh ;; c8 <- fresh ;; r8 <- fresh ;; f1 <- fresh ;;
                         f2 <- fresh ;; f3 <- fresh ;; t1 <- fresh ;; r <- fresh ;;
                         tret (Efun (Fcons fq (ft 2) [sa; sb]
                                       (streq_body (c_tag sn) (c_tag sc) fT tT fq sa sb ha ta hb tb c8 r8 f1 f2 f3 t1) Fnil)
                                    (Eletapp r fq (ft 2) [a; b] (Ehalt r)))
                       | _ => tfail "arity" end)
  else if f =? "Array.get!Internal" then
    Some (4, fun ps => match ps with
                       | [_; d; a; i] => arr_of a (fun l => r <- fresh ;;
                                                           tret (Eletapp r (lf_nth L) (ft 3) [l; i; d] (Ehalt r)))
                       | _ => tfail "arity" end)
  else None.

(** [Int]: the objects [Int.ofNat n] and [Int.negSucc n] (one field, a [Nat]),
    as in the interpreter. *)
Section IntOps.
  Context (G : genv) (L : list_funs).

  Definition int_tags : TM (ctor_tag * ctor_tag) :=
    o <- get_ctor G "Int.ofNat" ;; n <- get_ctor G "Int.negSucc" ;; tret (c_tag o, c_tag n).

  (** Case on an [Int], with its [Nat] field. *)
  Definition case_int (a : var) (kO kN : var -> TM exp) : TM exp :=
    '(tO, tN) <- int_tags ;; x <- fresh ;; y <- fresh ;; e1 <- kO x ;; e2 <- kN y ;;
    tret (Ecase a [(tO, Eproj x tO 0 a e1); (tN, Eproj y tN 0 a e2)]).

  Definition mk_of (n : var) : TM exp := '(tO, _) <- int_tags ;; r <- fresh ;; tret (Econstr r tO [n] (Ehalt r)).
  Definition mk_negs (n : var) : TM exp := '(_, tN) <- int_tags ;; r <- fresh ;; tret (Econstr r tN [n] (Ehalt r)).
  Definition p2 (o : string) (x y : var) (k : var -> TM exp) : TM exp :=
    r <- fresh ;; e <- k r ;; tret (Eprim r (pop o) [x; y] e).
  Definition lit1 (k : var -> TM exp) : TM exp := r <- fresh ;; e <- k r ;; tret (Eprim_val r (prim_int 1) e).
  Definition succ (x : var) (k : var -> TM exp) : TM exp := lit1 (fun o => p2 "add" x o k).
  Definition call (f : var) (ft_ : fun_tag) (xs : list var) : TM exp :=
    r <- fresh ;; tret (Eletapp r f ft_ xs (Ehalt r)).
  Definition halt_prim (o : string) (x y : var) : TM exp := p2 o x y (fun r => tret (Ehalt r)).
  Definition bconst (b : bool) : TM exp :=
    '(fT, tT) <- bool_tags G ;; r <- fresh ;; tret (Econstr r (if b then tT else fT) [] (Ehalt r)).

  (** [subNatNat m n]: [ofNat (m - n)] if [n <= m], else [negSucc (n - m - 1)]. *)
  Definition int_subnn_body (m n : var) : TM exp :=
    '(fT, tT) <- bool_tags G ;; c <- fresh ;;
    e1 <- p2 "sub" m n mk_of ;;
    e2 <- p2 "sub" n m (fun d => lit1 (fun o => p2 "sub" d o mk_negs)) ;;
    tret (Eprim c (pop "leb") [n; m] (Ecase c [(tT, e1); (fT, e2)])).

  (** [-p] for a [Nat] [p]. *)
  Definition int_negof_body (p : var) : TM exp :=
    '(fT, tT) <- bool_tags G ;; z <- fresh ;; c <- fresh ;;
    e1 <- mk_of p ;; e2 <- lit1 (fun o => p2 "sub" p o mk_negs) ;;
    tret (Eprim_val z (prim_int 0) (Eprim c (pop "eqb") [p; z] (Ecase c [(tT, e1); (fT, e2)]))).

  Definition int_add_body (a b : var) : TM exp :=
    case_int a
      (fun x => case_int b (fun y => p2 "add" x y mk_of)
                           (fun y => succ y (fun y1 => call (lf_isub L) (ft 2) [x; y1])))
      (fun x => case_int b (fun y => succ x (fun x1 => call (lf_isub L) (ft 2) [y; x1]))
                           (fun y => p2 "add" x y (fun s => succ s mk_negs))).

  Definition int_cmp (oo nn : string) (a b : var) : TM exp :=
    (* [oo] on two [ofNat], [nn] (arguments swapped) on two [negSucc] *)
    case_int a
      (fun x => case_int b (fun y => halt_prim oo x y) (fun _ => bconst false))
      (fun x => case_int b (fun _ => bconst true) (fun y => halt_prim nn y x)).

  Definition int_builtin (f : string) : option (nat * (list var -> TM exp)) :=
    let two (k : var -> var -> TM exp) : option (nat * (list var -> TM exp)) :=
      Some (2, fun ps => match ps with [x; y] => k x y | _ => tfail "arity" end) in
    let one (k : var -> TM exp) : option (nat * (list var -> TM exp)) :=
      Some (1, fun ps => match ps with [x] => k x | _ => tfail "arity" end) in
    if f =? "Int.ofNat" then one mk_of
    else if f =? "Int.negSucc" then one mk_negs
    else if f =? "Int.add" then two (fun a b => call (lf_iadd L) (ft 2) [a; b])
    else if f =? "Int.neg" then
      one (fun a => case_int a (fun x => call (lf_ineg L) (ft 1) [x]) (fun x => succ x mk_of))
    else if f =? "Int.sub" then
      two (fun a b =>
             case_int b (fun y => nb <- fresh ;; e <- call (lf_iadd L) (ft 2) [a; nb] ;;
                                  tret (Eletapp nb (lf_ineg L) (ft 1) [y] e))
                        (fun y => succ y (fun y1 => '(tO, _) <- int_tags ;; nb <- fresh ;;
                                                    e <- call (lf_iadd L) (ft 2) [a; nb] ;;
                                                    tret (Econstr nb tO [y1] e))))
    else if f =? "Int.mul" then
      two (fun a b =>
             case_int a
               (fun x => case_int b (fun y => p2 "mul" x y mk_of)
                                    (fun y => succ y (fun y1 => p2 "mul" x y1 (fun p => call (lf_ineg L) (ft 1) [p]))))
               (fun x => succ x (fun x1 =>
                          case_int b (fun y => p2 "mul" x1 y (fun p => call (lf_ineg L) (ft 1) [p]))
                                     (fun y => succ y (fun y1 => p2 "mul" x1 y1 mk_of)))))
    else if f =? "Int.natAbs" then one (fun a => case_int a (fun x => tret (Ehalt x)) (fun x => succ x (fun r => tret (Ehalt r))))
    else if f =? "Int.toNat" then
      one (fun a => case_int a (fun x => tret (Ehalt x))
                              (fun _ => z <- fresh ;; tret (Eprim_val z (prim_int 0) (Ehalt z))))
    else if f =? "Int.decEq" then
      two (fun a b => case_int a (fun x => case_int b (fun y => halt_prim "eqb" x y) (fun _ => bconst false))
                                 (fun x => case_int b (fun _ => bconst false) (fun y => halt_prim "eqb" x y)))
    else if f =? "Int.ediv" then
      (* [Int.ediv] of Lean's core: by cases on the signs *)
      two (fun a b =>
             case_int a
               (fun m => case_int b (fun n => p2 "div" m n mk_of)
                                    (fun n => succ n (fun n1 => p2 "div" m n1 (fun q => call (lf_ineg L) (ft 1) [q]))))
               (fun m => case_int b
                           (fun n => '(fT, tT) <- bool_tags G ;; z <- fresh ;; c <- fresh ;;
                                     e0 <- mk_of z ;; e1 <- p2 "div" m n mk_negs ;;
                                     tret (Eprim_val z (prim_int 0) (Eprim c (pop "eqb") [n; z]
                                             (Ecase c [(tT, e0); (fT, e1)]))))
                           (fun n => succ n (fun n1 => p2 "div" m n1 (fun q => succ q mk_of)))))
    else if f =? "Int.emod" then
      (* [Int.emod]: [ofNat m % |b|], and [subNatNat |b| (m % |b| + 1)] for [negSucc m] *)
      two (fun a b =>
             let body (nb : var) :=
               case_int a (fun m => p2 "mod" m nb mk_of)
                          (fun m => p2 "mod" m nb (fun r => succ r (fun r1 => call (lf_isub L) (ft 2) [nb; r1]))) in
             case_int b body (fun n => succ n body))
    else if f =? "Int.decLt" then two (int_cmp "ltb" "ltb")
    else if f =? "Int.decLe" then two (int_cmp "leb" "leb")
    else None.

  Definition int_fundefs : TM fundefs :=
    m <- fresh ;; n <- fresh ;; e1 <- int_subnn_body m n ;;
    p <- fresh ;; e2 <- int_negof_body p ;;
    a <- fresh ;; b <- fresh ;; e3 <- int_add_body a b ;;
    tret (Fcons (lf_isub L) (ft 2) [m; n] e1 (Fcons (lf_ineg L) (ft 1) [p] e2 (Fcons (lf_iadd L) (ft 2) [a; b] e3 Fnil))).
End IntOps.

Definition builtin_impl (G : genv) (L : list_funs) (f : string) : option (nat * (list var -> TM exp)) :=
  match scalar_builtin G f with
  | Some b => Some b
  | None =>
    match array_builtin G L f with
    | Some b => Some b
    | None => int_builtin G L f
    end
  end.

(** The curried wrapper of a function [f] of arity [n >= 2]: the body of the
    wrapper's first function, of parameter [x1]. *)
Definition curried_body (f : var) (n : nat) (x1 : var) : TM exp :=
  let fix go (k : nat) (acc : list var) : TM exp :=
    match k with
    | O => r <- fresh ;; tret (Eletapp r f (ft n) (rev acc) (Ehalt r))
    | S k =>
      g <- fresh ;; x <- fresh ;; b <- go k (x :: acc) ;;
      tret (Efun (Fcons g (ft 1) [x] b Fnil) (Ehalt g))
    end in
  go (n - 1) [x1].

Fixpoint fundefs_app (a b : fundefs) : fundefs :=
  match a with
  | Fnil => b
  | Fcons f t xs e a => Fcons f t xs e (fundefs_app a b)
  end.

Fixpoint fundefs_of_list (l : list (var * fun_tag * list var * exp)) : fundefs :=
  match l with
  | [] => Fnil
  | (f, t, xs, e) :: l => Fcons f t xs e (fundefs_of_list l)
  end.

(** The translation of a program: the λANF term, its environments, and the
    primitives to register. *)
(** ** Enumeration marks of literals

    The export marks a binder [(enum I t)] from its mono type; the closed terms
    that the replay creates have no mono declaration and their binders are not
    marked. An unmarked [lit_u8]/[lit_u16]/[lit_u32] is treated as a
    constructor of [I] when its variable is passed to a parameter of a
    declaration or join point marked [(enum I t)], or is the discriminant of a
    [cases] on the enumeration [I]. *)

Fixpoint code_jps (c : code) : list (N * list param) :=
  match c with
  | CLet _ _ _ k | CUset _ _ _ k | CSset _ _ _ _ _ k => code_jps k
  | CJp j ps b k => (j, ps) :: app (code_jps b) (code_jps k)
  | CCases _ alts => flat_map (fun '(_, k) => code_jps k) alts
  | _ => []
  end.

Definition hints_of_args (ps : list param) (args : list arg) : list (N * string) :=
  flat_map (fun '((_, bt), a) =>
              match bt, a with BEnum i _, AVar x => [(x, i)] | _, _ => [] end) (combine ps args).

Definition is_enum_ind (cd : cenv_data) (ind : string) : bool :=
  forallb (fun '(_, ci) => negb (c_ind ci =? ind) || match c_layout ci with [] => true | _ => false end)
          (cd_ctors cd).

Fixpoint code_hints (cd : cenv_data) (ds : list decl) (jps : list (N * list param)) (c : code) : list (N * string) :=
  match c with
  | CLet _ _ v k =>
    app (match v with
         | VFap f args =>
           match find (fun d => decl_name d =? f) ds with
           | Some (Decl _ ps _ _) => hints_of_args ps args
           | _ => []
           end
         | _ => []
         end) (code_hints cd ds jps k)
  | CUset _ _ _ k | CSset _ _ _ _ _ k => code_hints cd ds jps k
  | CJp _ _ b k => app (code_hints cd ds jps b) (code_hints cd ds jps k)
  | CJmp j args => match lookupN jps j with Some ps => hints_of_args ps args | None => [] end
  | CCases x alts =>
    app (match alts with
         | (AltCtor ci, _) :: _ =>
           match lookup (cd_ctors cd) (ci_name ci) with
           | Some c => if is_enum_ind cd (c_ind c) then [(x, c_ind c)] else []
           | None => []
           end
         | _ => []
         end) (flat_map (fun '(_, k) => code_hints cd ds jps k) alts)
  | _ => []
  end.

Definition small_lit (v : value) : bool :=
  match v with VLitU8 _ | VLitU16 _ | VLitU32 _ => true | _ => false end.

Fixpoint mark_enums (h : list (N * string)) (c : code) : code :=
  match c with
  | CLet x (BTy t) v k =>
    let bt := if small_lit v then match lookupN h x with Some i => BEnum i t | None => BTy t end else BTy t in
    CLet x bt v (mark_enums h k)
  | CLet x bt v k => CLet x bt v (mark_enums h k)
  | CUset x i y k => CUset x i y (mark_enums h k)
  | CSset x n o y t k => CSset x n o y t (mark_enums h k)
  | CJp j ps b k => CJp j ps (mark_enums h b) (mark_enums h k)
  | CCases x alts => CCases x (map (fun '(a, k) => (a, mark_enums h k)) alts)
  | c => c
  end.

Definition mark_code (cd : cenv_data) (ds : list decl) (c : code) : code :=
  mark_enums (code_hints cd ds (code_jps c) c) c.

Definition to_anf_tm (p : program) : TM (LambdaANF_FullTerm * list (primitive * positive)) :=
  let ds := prog_decls p in
  let cd := build_cenv (prog_inductives p) in
  let G0 := mk_genv [] cd in
  L <- (s <- fresh ;; l <- fresh ;; n <- fresh ;; st <- fresh ;; po <- fresh ;; rp <- fresh ;; pw <- fresh ;;
        is <- fresh ;; ig <- fresh ;; ia <- fresh ;;
        tret (mk_list_funs s l n st po rp pw is ig ia)) ;;
  let inblock := closed_in_block ds in
  let values := value_order ds inblock (prog_entry p) in
  let paps := dedup (flat_map (fun d => match decl_body d with Some b => code_paps b | None => [] end) ds) in
  (* the names referenced without code: builtins *)
  let declared := map decl_name (List.filter (fun d => match decl_body d with Some _ => true | None => false end) ds) in
  let externs := dedup (List.filter (fun n => negb (mem n declared))
                               (flat_map (fun d => match decl_body d with Some b => code_refs b | None => [] end) ds)) in
  (* allocate the variables of the globals *)
  fun_globals <- tmap (fun d =>
                         if is_closed d && negb (mem (decl_name d) inblock) then
                           v <- fresh ;; tret (decl_name d, GVal v)
                         else
                           fv <- fresh ;;
                           w <- (if Nat.leb 2 (decl_arity d) && mem (decl_name d) paps then fresh else tret fv) ;;
                           tret (decl_name d, GFun fv (decl_arity d) w))
                      (List.filter (fun d => match decl_body d with Some _ => true | None => false end) ds) ;;
  ext_globals <- tmap (fun n =>
                         match builtin_impl G0 L n with
                         | Some (ar, _) =>
                           fv <- fresh ;;
                           w <- (if Nat.leb 2 ar && mem n paps then fresh else tret fv) ;;
                           tret [(n, GFun fv ar w)]
                         | None => tret []
                         end) externs ;;
  let G := mk_genv (app fun_globals (concat ext_globals)) cd in
  (* the functions of the block *)
  fdecls <- tmap (fun d =>
                    match d, lookup (g_globals G) (decl_name d) with
                    | Decl n ps _ b, Some (GFun fv ar _) =>
                      ps' <- tmap (fun _ => fresh) ps ;;
                      let σ := fold_left (fun σ '((x, bt), x') => with_enum (with_var σ x x') x bt) (combine ps ps') lenv0 in
                      e <- tr_code G σ (mark_code cd ds b) ;;
                      tret [(fv, ft ar, ps', e)]
                    | _, _ => tret []
                    end) ds ;;
  bdecls <- tmap (fun '(n, gi) =>
                    match gi, builtin_impl G L n with
                    | GFun fv ar _, Some (_, mk) =>
                      ps <- tmap (fun _ => fresh) (repeat tt ar) ;;
                      e <- mk ps ;; tret [(fv, ft ar, ps, e)]
                    | _, _ => tret []
                    end) (concat ext_globals) ;;
  wrappers <- tmap (fun '(n, gi) =>
                      match gi with
                      | GFun fv ar w =>
                        if negb (Pos.eqb fv w) then
                          x1 <- fresh ;; e <- curried_body fv ar x1 ;; tret [(w, ft 1, [x1], e)]
                        else tret []
                      | GVal _ => tret []
                      end) (g_globals G) ;;
  lfuns <- list_fundefs G L ;;
  ifuns <- int_fundefs G L ;;
  let block := fundefs_app (fundefs_of_list (app (concat fdecls) (app (concat bdecls) (concat wrappers))))
                           (fundefs_app lfuns ifuns) in
  (* the values, in dependency order, then the entry *)
  main <- (let fix go (vs : list string) : TM exp :=
             match vs with
             | [] =>
               match lookup (g_globals G) (prog_entry p) with
               | Some (GVal x) => tret (Ehalt x)
               | Some (GFun fv 0 _) => r <- fresh ;; tret (Eletapp r fv (ft 0) [] (Ehalt r))
               (* an entry with parameters is its curried closure (the
                  value [KPap entry []]), which the harness applies to the input *)
               | Some (GFun fv (S ar) w) =>
                 if Nat.eqb ar 0 || negb (Pos.eqb w fv) then tret (Ehalt w)
                 else tfail "the entry is unknown"
               | _ => tfail "the entry is unknown"
               end
             | n :: vs =>
               match lookup (g_globals G) n, find (fun d => decl_name d =? n) ds with
               | Some (GVal x), Some (Decl _ [] _ b) =>
                 tmp <- fresh ;; e <- tr_code G lenv0 (mark_code cd ds b) ;; rest <- go vs ;;
                 tret (Efun (Fcons tmp (ft 0) [] e Fnil) (Eletapp x tmp (ft 0) [] rest))
               | _, _ => tfail ("value without a declaration: " ++ n)
               end
             end in go values) ;;
  let term := Efun block main in
  (* the environments *)
  let maxar := fold_left Nat.max (map (fun '(_, gi) => match gi with GFun _ ar _ => ar | _ => 0 end) (g_globals G)) 3 in
  let fenv := fold_left (fun m n => M.set (ft n) (N.of_nat n, map N.of_nat (seq 0 n)) m) (seq 0 (S maxar)) (M.empty _) in
  let nenv := fold_left (fun m '(n, gi) =>
                           match gi with
                           | GFun fv _ w =>
                             let m := M.set fv (nNamed ("lp_" ++ sanitize n)) m in
                             if Pos.eqb fv w then m else M.set w (nNamed ("lp_" ++ sanitize n ++ "_curried")) m
                           | GVal x => M.set x (nNamed ("lp_" ++ sanitize n)) m
                           end) (g_globals G) (M.empty _) in
  let nenv := fold_left (fun m '(v, n) => M.set v (nNamed n) m)
                        [(lf_snoc L, "lp_list_snoc"); (lf_len L, "lp_list_length"); (lf_nth L, "lp_list_nth");
                         (lf_set L, "lp_list_set"); (lf_pop L, "lp_list_pop"); (lf_rep L, "lp_list_replicate");
                         (lf_pow L, "lp_nat_pow"); (lf_isub L, "lp_int_subnatnat"); (lf_ineg L, "lp_int_negofnat");
                         (lf_iadd L, "lp_int_add")] nenv in
  let penv := fold_left (fun m '(pr, k) => M.set k pr m) prim_list (M.empty _) in
  tret (((M.empty _, penv, cd_cenv cd, cd_next_ctag cd, cd_next_itag cd, nenv, fenv, M.empty _), term), prim_list).

Definition to_anf (p : program) : sum string (LambdaANF_FullTerm * list (primitive * positive)) :=
  match to_anf_tm p first_var with
  | inl e => inl e
  | inr (r, _) => inr r
  end.
