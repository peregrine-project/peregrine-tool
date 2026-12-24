(** * λANF to λpure

    The print step of the [lean-ir] backend: a closed λANF program, as it
    leaves CertiRocq's λANF pipeline ([compile_LambdaANF], after closure
    conversion and hoisting), to a λpure program ([Syntax.v]) whose
    declarations Lean's compiler takes from the point where [#export_impure]
    exports them (the output of [toImpure]); the driver [pg-lean-ir] of
    lean-to-lambdabox ([lean-ir/]) runs Lean's impure passes on them (boxing,
    reference counting, reset/reuse) and Lean's C emitter.

    It is the converse of [ToANF.v]:
    - a λANF variable [x : positive] is the λpure variable [Npos x]; the
      variable [0] is free in every λANF term and names the result of a tail
      call ([Eapp]), which λpure writes as [let 0 := ...; ret 0];
    - a constructor of tag [c] is the λpure constructor with its arity as its
      number of object fields (no scalar fields) and, as its index, its
      ordinal, shifted by the number of nullary constructors of its inductive
      when it is not nullary ([ci_of]): every λANF value is an object
      ([tobj]); a nullary constructor is a boxed scalar, as in Lean; a tag
      without an entry in [cenv] (the erased value) is the scalar 0;
    - [Ecase] is [cases] on the constructor index, [Eproj] is [oproj];
    - a function of the top-level bundle [f] is the declaration [PG.f<f>]; a
      call of [f] with its arity is a full application [fap]; a call of a
      variable is [ap] (Lean's closure application); a use of [f] as a value
      is the closed constant [PG.f<f>.clo], a partial application [pap] of
      [f] to no argument, so that the closure records of λANF's closure
      conversion ([Econstr clo [f; env]]) hold Lean closures;
    - a primitive operation [Eprim x p ys] is the full application of the
      Lean function named by the target string of [p] (the [remapped_constant]
      of the attribute file, here a Lean name such as [Nat.add]); a target
      [PG.dec.F] is a declaration of the program that wraps the [Bool] of
      Lean's [F] in [Decidable.intro b □] ([helpers]), and [PG.quot_id] is
      the identity on the third argument; a primitive integer literal is a
      [Nat] literal.
    The entry [pg_main_apply] applies the program's value, a closure record
    [(code, env)] of [Nat → Nat], to its argument: [ap code [env; n]]. *)

From Stdlib Require Import List NArith ZArith Bool Uint63.
From MetaRocq.Utils Require Import bytestring MRString.
From MetaRocq.Common Require Import BasicAst Kernames.
From CertiRocq.Common Require Import AstCommon Pipeline_utils.
From CertiRocq.LambdaANF Require Import term toplevel.
From Peregrine.lambdapure Require Import Syntax.

Import ListNotations.
Local Open Scope bs_scope.

(** ** Numbers and names *)

Fixpoint digits (fuel : nat) (n : N) (acc : string) : string :=
  match fuel with
  | O => acc
  | S fuel =>
    let d := N.modulo n 10 in
    let acc := match Byte.of_N (48 + d) with Some c => String.String c acc | None => acc end in
    if N.ltb n 10 then acc else digits fuel (N.div n 10) acc
  end.

Definition string_of_N (n : N) : string := digits 64 n "".

Definition fun_name (f : var) : string := "PG.f" ++ string_of_N (Npos f).
Definition clo_name (f : var) : string := fun_name f ++ ".clo".

Definition lp (x : var) : N := Npos x.
Definition lp_arg (x : var) : arg := AVar (Npos x).

(** ** The translation *)

Section OfANF.

Variable penv : prim_env.
Variable cenv : ctor_env.
(** The functions of the top-level bundle, with their arities. *)
Variable funs : M.t nat.

Definition string_of_name (n : name) : string :=
  match n with nAnon => "_" | nNamed s => s end.

(** The number of nullary constructors of each inductive. λANF numbers the
    nullary and the other constructors of an inductive separately
    ([ctor_ordinal]); Lean has one index per constructor, and a nullary
    constructor is the boxed scalar of its index, which [cases] tells apart
    from an object only by the index ([lean_obj_tag]). So the nullary
    constructors keep their ordinal and the others are shifted by the number
    of nullary ones. *)
Definition nullary_counts : M.t N :=
  fold_left (fun m '(_, i) =>
    if N.eqb (ctor_arity i) 0 then
      M.set (ctor_ind_tag i) (N.succ (match M.get (ctor_ind_tag i) m with Some n => n | None => 0 end)) m
    else m) (M.elements cenv) (M.empty _).

(** A tag that [cenv] does not know is the erased value ([default_ctor_tag],
    the image of [tBox], nullary): the scalar 0. *)
Definition ci_of (c : ctor_tag) : ctor_info :=
  match M.get c cenv with
  | Some i =>
    let shift := if N.eqb (ctor_arity i) 0 then 0%N
                 else match M.get (ctor_ind_tag i) nullary_counts with Some n => n | None => 0%N end in
    {| ci_name := string_of_name (ctor_name i); ci_cidx := N.add shift (ctor_ordinal i);
       ci_size := ctor_arity i; ci_usize := 0; ci_ssize := 0 |}
  | None => {| ci_name := "PG.erased"; ci_cidx := 0; ci_size := 0; ci_usize := 0; ci_ssize := 0 |}
  end.

Definition is_fun (f : var) : bool :=
  match M.get f funs with Some _ => true | None => false end.

(** A call of [f] on [ys]: full application of a top-level function with its
    arity, otherwise closure application. *)
Definition call (f : var) (ys : list var) : value :=
  match M.get f funs with
  | Some n => if Nat.eqb n (length ys) then VFap (fun_name f) (map lp_arg ys)
              else VAp (lp f) (map lp_arg ys)
  | None => VAp (lp f) (map lp_arg ys)
  end.

Definition prim_value_N (p : primitive_value) : string + N :=
  match p with
  | existT AstCommon.primInt i =>
    let z := Uint63.to_Z i in
    if Z.leb 0 z then inr (Z.to_N z) else inl "lean-ir: negative primitive integer"
  | _ => inl "lean-ir: only primitive integers are supported"
  end.

Definition prim_name (p : prim) : string + string :=
  match M.get p penv with
  | Some pr => inr (prim_target pr)
  | None => inl ("lean-ir: unknown primitive " ++ string_of_N (Npos p))
  end.

Fixpoint mapM {A B} (f : A -> string + B) (l : list A) : string + list B :=
  match l with
  | [] => inr []
  | a :: l => match f a with
              | inl e => inl e
              | inr b => match mapM f l with inl e => inl e | inr bs => inr (b :: bs) end
              end
  end.

Definition tobj : btype := BTy TTObj.

(** Trivial structures. Lean represents a structure with one constructor
    whose only relevant field is the first by that field (from its mono
    phase on: [Decidable] is its [Bool], [Subtype], [Fin] and [Vector] are
    their value, number and array), and Lean's library functions take and
    return them so ([Nat.decEq] returns the [Bool]). In the λ□ of
    [#erase_lcnf] they are constructors with the proof as a second, erased,
    field. The translation follows Lean: the constructor [C a p] is [a], the
    projection of field 0 is the value itself, the projection of field 1 is
    the erased value, and a [case] on it (one alternative) is its
    alternative. The renaming [ren] maps the variables so eliminated to the
    variables that hold their values. *)
Definition trivial_ctors : list string :=
  ["Decidable.intro"; "Subtype.mk"; "Fin.mk"; "Vector.mk"].

Definition is_dec (c : ctor_tag) : bool :=
  match M.get c cenv with
  | Some i => existsb (String.eqb (string_of_name (ctor_name i))) trivial_ctors
              && N.eqb (ctor_arity i) 2
  | None => false
  end.

Definition rn (ren : M.t var) (x : var) : var :=
  match M.get x ren with Some y => y | None => x end.

Definition erased_ci : ctor_info :=
  {| ci_name := "PG.erased"; ci_cidx := 0; ci_size := 0; ci_usize := 0; ci_ssize := 0 |}.

Fixpoint of_exp (ren : M.t var) (e : exp) : string + code :=
  let r := rn ren in
  match e with
  | Econstr x c ys k =>
    match is_dec c, ys with
    | true, [b; _] => of_exp (M.set x (r b) ren) k
    | _, _ =>
      match of_exp ren k with
      | inr k => inr (CLet (lp x) tobj (VCtor (ci_of c) (map (fun y => lp_arg (r y)) ys)) k)
      | inl err => inl err
      end
    end
  | Ecase x [(c, k)] =>
    if is_dec c then of_exp ren k
    else
      match of_exp ren k with
      | inr k => inr (CCases (lp (r x)) [(AltCtor (ci_of c), k)])
      | inl err => inl err
      end
  | Ecase x alts =>
    match mapM (fun '(c, k) =>
                  match of_exp ren k with
                  | inr k => inr (AltCtor (ci_of c), k)
                  | inl err => inl err
                  end) alts with
    | inr alts => inr (CCases (lp (r x)) alts)
    | inl err => inl err
    end
  | Eproj x c n y k =>
    if is_dec c then
      if N.eqb n 0 then of_exp (M.set x (r y) ren) k
      else
        match of_exp ren k with
        | inr k => inr (CLet (lp x) tobj (VCtor erased_ci []) k)
        | inl err => inl err
        end
    else
      match of_exp ren k with
      | inr k => inr (CLet (lp x) tobj (VOproj n (lp (r y))) k)
      | inl err => inl err
      end
  | Eletapp x f _ ys k =>
    match of_exp ren k with
    | inr k => inr (CLet (lp x) tobj (call (r f) (map r ys)) k)
    | inl err => inl err
    end
  | Eapp f _ ys => inr (CLet 0 tobj (call (r f) (map r ys)) (CRet 0))
  | Efun _ _ => inl "lean-ir: a function bundle below the top level"
  | Eprim_val x p k =>
    match prim_value_N p, of_exp ren k with
    | inr n, inr k => inr (CLet (lp x) tobj (VLitNat n) k)
    | inl err, _ | _, inl err => inl err
    end
  | Eprim x p ys k =>
    match prim_name p, of_exp ren k with
    | inr s, inr k => inr (CLet (lp x) tobj (VFap s (map (fun y => lp_arg (r y)) ys)) k)
    | inl err, _ | _, inl err => inl err
    end
  | Ehalt x => inr (CRet (lp (r x)))
  end.

(** The top-level functions that a term uses as values (not as the head of a
    call): each is bound at the start of the body to its closed constant. *)
Definition fun_vals (ys : list var) : list var := List.filter is_fun ys.

Fixpoint used_as_values (e : exp) : list var :=
  match e with
  | Econstr _ _ ys k => fun_vals ys ++ used_as_values k
  | Ecase x alts => fun_vals [x] ++ flat_map (fun '(_, k) => used_as_values k) alts
  | Eproj _ _ _ y k => fun_vals [y] ++ used_as_values k
  | Eletapp _ f _ ys k =>
    (match M.get f funs with
     | Some n => if Nat.eqb n (length ys) then [] else [f]
     | None => []
     end) ++ fun_vals ys ++ used_as_values k
  | Eapp f _ ys =>
    (match M.get f funs with
     | Some n => if Nat.eqb n (length ys) then [] else [f]
     | None => []
     end) ++ fun_vals ys
  | Efun _ k => used_as_values k
  | Eprim_val _ _ k => used_as_values k
  | Eprim _ _ ys k => fun_vals ys ++ used_as_values k
  | Ehalt x => fun_vals [x]
  end.

Fixpoint dedup (l : list var) : list var :=
  match l with
  | [] => []
  | x :: l => let l := dedup l in if existsb (Pos.eqb x) l then l else x :: l
  end.

Definition prologue (e : exp) (k : code) : code :=
  fold_right (fun f k => CLet (lp f) (BTy TObj) (VFap (clo_name f) []) k) k
    (dedup (used_as_values e)).

Definition body_of (e : exp) : string + code :=
  match of_exp (M.empty _) e with
  | inr c => inr (prologue e c)
  | inl err => inl err
  end.

Fixpoint decls_of (fds : fundefs) : string + list decl :=
  match fds with
  | Fnil => inr []
  | Fcons f _ xs e fds =>
    match body_of e, decls_of fds with
    | inr b, inr ds =>
      let a := length xs in
      inr (Decl (fun_name f) (map (fun x => (lp x, tobj)) xs) TTObj b
           :: Decl (clo_name f) [] TObj
                (CLet 0 (BTy TObj) (VPap (fun_name f) []) (CRet 0))
           :: ds)
    | inl err, _ | _, inl err => inl err
    end
  end.

End OfANF.

Fixpoint funs_of (fds : fundefs) (m : M.t nat) : M.t nat :=
  match fds with
  | Fnil => m
  | Fcons f _ xs _ fds => funs_of fds (M.set f (length xs) m)
  end.

(** [PG.quot_id a b c = c]: the realisation of [Quot.mk] and [Quot.lcInv]
    (which Lean's compiler erases), named by the attribute file. *)
Definition quot_id : decl :=
  Decl "PG.quot_id" [(1%N, BTy TTObj); (2%N, BTy TTObj); (3%N, BTy TTObj)] TTObj (CRet 3).

(** Decision procedures: in the λ□ of [#erase_lcnf] a [Decidable] is the
    structure [Decidable.intro b □], in Lean's IR the
    [Bool] [b] ([u8]). A remapping whose target is [PG.dec.F] (for example
    [PG.dec.Nat.decEq]) names a declaration of the program that allocates the
    structure (index 0, two object fields) around Lean's [F]. *)
Fixpoint strip (p s : list Byte.byte) : option (list Byte.byte) :=
  match p, s with
  | [], s => Some s
  | a :: p, b :: s => if Byte.eqb a b then strip p s else None
  | _ :: _, [] => None
  end.

Definition dec_inner (t : string) : option string :=
  option_map String.parse (strip (String.print "PG.dec.") (String.print t)).

Definition dec_wrapper (t f : string) : decl :=
  Decl t [(1%N, BTy TTObj); (2%N, BTy TTObj)] TTObj
    (CLet 3 (BEnum "Bool" TU8) (VFap f [AVar 1; AVar 2])
    (CLet 4 (BTy TObj) (VCtor {| ci_name := "Decidable.intro"; ci_cidx := 0; ci_size := 2;
                                 ci_usize := 0; ci_ssize := 0 |} [AVar 3; AErased])
    (CRet 4))).

Fixpoint dedup_s (l : list string) : list string :=
  match l with
  | [] => []
  | x :: l => let l := dedup_s l in if existsb (String.eqb x) l then l else x :: l
  end.

(** Enumerations. A Lean function whose result is an enumeration ([Bool],
    [Ordering]) returns the index of the constructor in Lean's order, and the
    type of the remapped constant may have its constructors in another order:
    [true] is the first constructor of Rocq's [bool] and the second of Lean's
    [Bool]. A target [PG.ret<ar>_<c0>_<c1>...F] names a declaration of the
    program that calls Lean's [F] with [ar] arguments and returns the
    constructor of tag [ci] for the result [i]. The fields of [ci], if any,
    are erased (the proofs of [sumbool]). [Remap.v] writes these targets. *)
Fixpoint num_prefix (l : list Byte.byte) (acc : N) : N * list Byte.byte :=
  match l with
  | [] => (acc, [])
  | b :: l' =>
    let n := Byte.to_N b in
    if (N.leb 48 n && N.leb n 57)%bool then num_prefix l' (10 * acc + (n - 48))%N else (acc, l)
  end.

(** [<n>_<n>_...<n>.F]: the numbers and [F]. *)
Fixpoint ret_nums (fuel : nat) (l : list Byte.byte) : option (list N * list Byte.byte) :=
  match fuel with
  | O => None
  | S fuel =>
    let '(n, l) := num_prefix l 0 in
    match l with
    | "095"%byte :: l => match ret_nums fuel l with Some (ns, r) => Some (n :: ns, r) | None => None end
    | "046"%byte :: l => Some ([n], l)
    | _ => None
    end
  end.

Definition tag_of_N (n : N) : ctor_tag := match n with N0 => 1%positive | Npos p => p end.

Definition ret_inner (t : string) : option (nat * list ctor_tag * string) :=
  match strip (String.print "PG.ret") (String.print t) with
  | Some l =>
    match ret_nums (length l) l with
    | Some (ar :: tags, f) => Some (N.to_nat ar, map tag_of_N tags, String.parse f)
    | _ => None
    end
  | None => None
  end.

Definition ret_target (ar : nat) (tags : list ctor_tag) (f : string) : string :=
  "PG.ret" ++ String.concat "_" (string_of_N (N.of_nat ar) :: map (fun t => string_of_N (Npos t)) tags)
  ++ "." ++ f.

Definition ret_alt (cenv : ctor_env) (box res : N) (i : N) (c : ctor_tag) : alt_head * code :=
  let ci := ci_of cenv c in
  (AltCtor {| ci_name := string_of_N i; ci_cidx := i; ci_size := 0; ci_usize := 0; ci_ssize := 0 |},
   CLet res tobj (VCtor ci (repeat (AVar box) (N.to_nat (ci_size ci)))) (CRet res)).

Fixpoint ret_alts (cenv : ctor_env) (box res : N) (i : N) (tags : list ctor_tag) : list (alt_head * code) :=
  match tags with
  | [] => []
  | c :: tags => ret_alt cenv box res i c :: ret_alts cenv box res (N.succ i) tags
  end.

(** [Bool] and [Ordering] are both [UInt8] in Lean's impure phase; the name of
    the enumeration in the type of the binder is not used after it. *)
Definition ret_wrapper (cenv : ctor_env) (t : string) (ar : nat) (tags : list ctor_tag) (f : string) : decl :=
  let ps := map N.of_nat (seq 1 ar) in
  let r := N.of_nat (S ar) in
  let box := N.of_nat (S (S ar)) in
  let res := N.of_nat (S (S (S ar))) in
  Decl t (map (fun x => (x, BTy TTObj)) ps) TTObj
    (CLet r (BTy TU8) (VFap f (map AVar ps))
    (CLet box tobj (VCtor erased_ci [])
    (CCases r (ret_alts cenv box res 0 tags)))).

Definition helper_of (cenv : ctor_env) (t : string) : list decl :=
  match ret_inner t with
  | Some (ar, tags, f) => [ret_wrapper cenv t ar tags f]
  | None => match dec_inner t with Some f => [dec_wrapper t f] | None => [] end
  end.

Definition helpers (penv : prim_env) (cenv : ctor_env) : list decl :=
  quot_id :: flat_map (helper_of cenv)
               (dedup_s (map (fun '(_, pr) => prim_target pr) (M.elements penv))).

(** The entry: [pg_main] is the program's value; [pg_main_apply n] applies it,
    a closure record [(code, env)], to [n]. *)
Definition main_apply : decl :=
  Decl "pg_main_apply" [(1%N, BTy TTObj)] TTObj
    (CLet 2 (BTy TTObj) (VFap "pg_main" [])
    (CLet 3 (BTy TTObj) (VOproj 0 2)
    (CLet 4 (BTy TTObj) (VOproj 1 2)
    (CLet 5 (BTy TTObj) (VAp 3 [AVar 4; AVar 1])
    (CRet 5))))).

Definition of_anf (penv : prim_env) (cenv : ctor_env) (e : exp) : string + program :=
  let '(fds, main) := match e with Efun fds e => (fds, e) | e => (Fnil, e) end in
  let funs := funs_of fds (M.empty _) in
  match decls_of penv cenv funs fds, body_of penv cenv funs main with
  | inr ds, inr b =>
    inr {| prog_entry := "pg_main_apply";
           prog_decls := helpers penv cenv ++ ds ++ [Decl "pg_main" [] TTObj b; main_apply];
           prog_externs := [];
           prog_inductives := [];
           prog_expected := RErased |}
  | inl err, _ | _, inl err => inl err
  end.

(** ** The S-expression printer (the format of [Read.v]) *)

Definition escape (s : string) : string :=
  String.parse (flat_map (fun c =>
    if Byte.eqb c "034"%byte then ["\"%byte; "034"%byte]
    else if Byte.eqb c "\"%byte then ["\"%byte; "\"%byte]
    else if Byte.eqb c "010"%byte then ["\"%byte; "n"%byte]
    else [c]) (String.print s)).

Definition qstr (s : string) : string := """" ++ escape s ++ """".
Definition sp (l : list string) : string := String.concat " " l.
Definition paren (l : list string) : string := "(" ++ sp l ++ ")".
Definition nat_s (n : N) : string := string_of_N n.

Definition string_of_ty (t : ty) : string :=
  match t with
  | TObj => "obj" | TTObj => "tobj" | TTagged => "tagged"
  | TU8 => "u8" | TU16 => "u16" | TU32 => "u32" | TU64 => "u64" | TUSize => "usize"
  | TFloat => "float" | TFloat32 => "float32" | TErased => "erased" | TVoid => "void"
  | TOther s => paren ["other"; qstr s]
  end.

Definition string_of_btype (b : btype) : string :=
  match b with
  | BTy t => string_of_ty t
  | BEnum i t => paren ["enum"; qstr i; string_of_ty t]
  end.

Definition string_of_ctor_info (ci : ctor_info) : string :=
  paren ["ctor_info"; qstr (ci_name ci); nat_s (ci_cidx ci); nat_s (ci_size ci);
         nat_s (ci_usize ci); nat_s (ci_ssize ci)].

Definition string_of_arg (a : arg) : string :=
  match a with AVar x => paren ["var"; nat_s x] | AErased => "erased" end.

Definition string_of_args (l : list arg) : string := paren (map string_of_arg l).

Definition string_of_value (v : value) : string :=
  match v with
  | VLitNat n => paren ["lit_nat"; nat_s n]
  | VLitStr s => paren ["lit_str"; qstr s]
  | VLitU8 n => paren ["lit_u8"; nat_s n]
  | VLitU16 n => paren ["lit_u16"; nat_s n]
  | VLitU32 n => paren ["lit_u32"; nat_s n]
  | VLitU64 n => paren ["lit_u64"; nat_s n]
  | VLitUSize n => paren ["lit_usize"; nat_s n]
  | VErased => "erased"
  | VCtor ci args => paren ["ctor"; string_of_ctor_info ci; string_of_args args]
  | VOproj i x => paren ["oproj"; nat_s i; nat_s x]
  | VUproj i x => paren ["uproj"; nat_s i; nat_s x]
  | VSproj n off x => paren ["sproj"; nat_s n; nat_s off; nat_s x]
  | VFap f args => paren ["fap"; qstr f; string_of_args args]
  | VPap f args => paren ["pap"; qstr f; string_of_args args]
  | VAp x args => paren ["ap"; nat_s x; string_of_args args]
  end.

Definition string_of_param (p : param) : string :=
  paren [nat_s (fst p); string_of_btype (snd p)].

Fixpoint string_of_code (c : code) : string :=
  match c with
  | CLet x bt v k => paren ["let"; nat_s x; string_of_btype bt; string_of_value v; string_of_code k]
  | CJp j ps body k =>
    paren ["jp"; nat_s j; paren (map string_of_param ps); string_of_code body; string_of_code k]
  | CJmp j args => paren ["jmp"; nat_s j; string_of_args args]
  | CCases x alts =>
    paren ["cases"; nat_s x; paren (map (fun '(h, k) =>
      match h with
      | AltCtor ci => paren ["alt"; string_of_ctor_info ci; string_of_code k]
      | AltDefault => paren ["default"; string_of_code k]
      end) alts)]
  | CRet x => paren ["ret"; nat_s x]
  | CUnreach => "unreach"
  | CUset x i y k => paren ["uset"; nat_s x; nat_s i; nat_s y; string_of_code k]
  | CSset x n off y t k =>
    paren ["sset"; nat_s x; nat_s n; nat_s off; nat_s y; string_of_ty t; string_of_code k]
  end.

Definition nl : string := String.String "010"%byte String.EmptyString.

Definition string_of_decl (d : decl) : string :=
  match d with
  | Decl n ps r body =>
    paren ["decl"; qstr n; paren (map string_of_param ps); string_of_ty r; string_of_code body]
  | ExternDecl n ps r => paren ["extern_decl"; qstr n; paren (map string_of_param ps); string_of_ty r]
  end.

Definition string_of_program (p : program) : string :=
  "(impure_program " ++ qstr (prog_entry p) ++ nl
  ++ " (decls" ++ String.concat "" (map (fun d => nl ++ "  " ++ string_of_decl d) (prog_decls p))
  ++ ")" ++ nl ++ " (externs)" ++ nl ++ " (inductives)" ++ nl ++ " (expected erased))" ++ nl.
