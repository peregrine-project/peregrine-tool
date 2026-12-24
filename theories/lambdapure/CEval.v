(** * A checked interpreter for λpure

    The interpreter of [Eval.v] on values that carry their representation
    ([kval]): a number is a 63-bit integer ([KNum]) or a nullary constructor
    of an enumeration ([KEnum]), as the translation [ToANF.v] represents it.
    The interpreter checks at run time the facts that the translation
    assumes and that the export does not record (types):
    * a [cases] on a number is a [cases] on an enumeration value of the
      inductive of its alternatives; a [cases] on an object, an object of a
      constructor of that inductive; the [cidx] of the alternatives and of the
      value agree with the [inductives] section;
    * a projection is from an object of the constructor that the translation
      takes ([ctor_of] of [ToANF.v], with the same knowledge of constructors:
      [known], from allocations and enclosing alternatives);
    * builtins receive and return numbers below [2^63] (the 63-bit
      hypothesis), comparisons return [Bool] values, and the other builtins
      receive no enumeration value and no closure.
    A run of this interpreter that returns [Ok v] is a run of [Eval.v] that
    returns [Ok (erase v)] ([CEvalErase.v]); its success is decidable (by
    running it) and is the hypothesis on the run of the correctness theorem. *)

From Stdlib Require Import List NArith ZArith Bool.
From MetaRocq.Utils Require Import bytestring.
From Peregrine.lambdapure Require Import Syntax Eval ToANF.

Import ListNotations.
Local Open Scope bs_scope.

Inductive kval : Set :=
| KErased
| KNum (n : N)
| KEnum (ind : string) (n : N)
| KStr (s : string)
| KCtor (ci : ctor_info) (objs : list kval) (scalars : list (N * kval))
| KPap (f : string) (args : list kval)
| KJp (env : list (N * kval)) (known : list (N * string)) (ps : list param) (body : code).

Definition kenv := list (N * kval).

Fixpoint kfind (ρ : kenv) (x : N) : option kval :=
  match ρ with
  | [] => None
  | (y, v) :: ρ => if N.eqb x y then Some v else kfind ρ x
  end.

(** ** Erasure to the values of [Eval.v] *)

Fixpoint erase (v : kval) : ival :=
  match v with
  | KErased => IErased
  | KNum n | KEnum _ n => INum n
  | KStr s => IStr s
  | KCtor ci objs sc =>
    ICtor ci (map erase objs)
          (map (fun '(k, w) => (k, match w with KNum n | KEnum _ n => n | _ => 0%N end)) sc)
  | KPap f args => IPap f (map erase args)
  | KJp ρ _ ps body => IJp (map (fun '(x, w) => (x, erase w)) ρ) (param_vars ps) body
  end.

Definition erase_env (ρ : kenv) : ienv := map (fun '(x, w) => (x, erase w)) ρ.

Local Notation "x <- m ;; k" := (res_bind m (fun x => k)) (at level 61, m at next level, right associativity).

(** ** Builtins *)

Definition small (n : N) : bool := N.ltb n (2 ^ 63).

(** Values that a builtin may receive: numbers below [2^63], erased values,
    and objects of such values. *)
Fixpoint plain_data (v : kval) : bool :=
  match v with
  | KErased => true
  | KNum n => small n
  | KStr s => forallb small (code_points s)
  | KCtor _ objs sc =>
    (fix go (l : list kval) : bool := match l with [] => true | v :: l => plain_data v && go l end) objs
    && forallb (fun '(_, w) => match w with KNum n => small n | _ => false end) sc
  | _ => false
  end.

(** The values of [Eval.v] that [plain_data] values erase to, back. *)
Fixpoint rekind (v : ival) : option kval :=
  match v with
  | IErased => Some KErased
  | INum n => if N.ltb n (2 ^ 63) then Some (KNum n) else None
  | IStr s => if forallb small (code_points s) then Some (KStr s) else None
  | ICtor ci objs sc =>
    let fix go (l : list ival) : option (list kval) :=
      match l with
      | [] => Some []
      | v :: l => match rekind v, go l with Some w, Some ws => Some (w :: ws) | _, _ => None end
      end in
    match go objs with
    | Some ws =>
      if forallb (fun '(_, n) => N.ltb n (2 ^ 63)) sc
      then Some (KCtor ci ws (map (fun '(k, n) => (k, KNum n)) sc)) else None
    | None => None
    end
  | _ => None
  end.

Definition suffix (suf s : string) : bool :=
  let n := String.length s in
  let m := String.length suf in
  Nat.leb m n && (String.substring (n - m) m s =? suf).

(** The builtins whose result is a [Bool]. *)
Definition bool_builtin (f : string) : bool :=
  existsb (fun suf => suffix suf f) [".beq"; ".decEq"; ".ble"; ".decLe"; ".blt"; ".decLt"].

(** The range condition of the builtins whose λANF implementation does not
    cover every [plain_data] value ([kguard]):
    * the [Int] builtins: no argument and no result is [-2^63], that is
      [Int.negSucc (2^63 - 1)] (the λANF code computes [n + 1] for the field
      [n] of an [Int.negSucc], in 63 bits);
    * the fixed-width builtins on values of width [w] (all but [ofNat],
      [ofNatLCNF], [ofNatTruncate], [ofBitVec]): every number argument is
      below [2^w];
    * [String.decEq]: the arguments are ASCII strings (the code points of
      a malformed UTF-8 sequence do not determine it).
    A run that violates it stops ([builtin stuck]); the condition is
    decided by running the checked interpreter. *)
Definition int_min_k (v : kval) : bool :=
  match v with
  | KCtor ci [KNum n] _ => (ci_name ci =? "Int.negSucc") && N.eqb n (2 ^ 63 - 1)
  | _ => false
  end.

Definition int_min_i (v : ival) : bool :=
  match v with
  | ICtor ci [INum n] _ => (ci_name ci =? "Int.negSucc") && N.eqb n (2 ^ 63 - 1)
  | _ => false
  end.

(** The width of the arguments of a fixed-width builtin. *)
Definition uint_arg_width (f : string) : option N :=
  let fix go (tys : list (string * N)) :=
    match tys with
    | [] => None
    | (ty, w) :: tys =>
      if String.prefix (ty ++ ".") f then
        let s := String.substring (String.length ty + 1) (String.length f) f in
        if (s =? "ofNat") || (s =? "ofNatLCNF") || (s =? "ofNatTruncate") || (s =? "ofBitVec")
        then None else Some w
      else go tys
    end in
  go uint_widths.

Definition below_w (w : N) (v : kval) : bool :=
  match v with KNum n => N.ltb n (2 ^ w) | _ => true end.

(** [String.decEq]: ASCII strings, whose code points are their bytes. *)
Definition ascii_k (v : kval) : bool :=
  match v with KStr s => forallb (fun b => N.ltb (Byte.to_N b) 128) (String.print s) | _ => true end.

Definition kguard (f : string) (vs : list kval) (r : option ival) : bool :=
  (if f =? "String.decEq" then forallb ascii_k vs else true) &&
  (if String.prefix "Int." f then
     negb (existsb int_min_k vs) && match r with Some r => negb (int_min_i r) | None => true end
   else true) &&
  match uint_arg_width f with Some w => forallb (below_w w) vs | None => true end.

Definition kprim (f : string) : option (nat * (list kval -> option kval)) :=
  match impurePrims f with
  | Some (ar, g) =>
    Some (ar, fun vs =>
      if kguard f vs (g (map erase vs)) then
      if forallb plain_data vs then
        match g (map erase vs) with
        | Some (INum b) => if bool_builtin f then
                             if N.ltb b 2 then Some (KEnum "Bool" b) else None
                           else rekind (INum b)
        | Some r => if bool_builtin f then None else rekind r
        | None => None
        end
      else None
      else None)
  | None => None
  end.

(** ** The checks *)

Section Checked.
  Variables (p : program) (cd : cenv_data).

  Definition P := iprog_of p.

  (** The constructor that the translation takes for a projection from [y]
      (field [i]), with the knowledge [κ] of constructors. *)
  Definition proj_ctor (κ : list (N * string)) (y : N) (i : N) : option string :=
    match ctor_of (mk_genv [] cd) (mk_lenv [] [] κ [] []) y i 1%positive with
    | inr ((c, _), _) => Some c
    | inl _ => None
    end.

  Definition ctor_tag_of (c : string) : option (string * positive) :=
    match lookup (cd_ctors cd) c with Some ci => Some (c_ind ci, c_tag ci) | None => None end.

  (** The [cidx] of an alternative agrees with the [inductives] section. *)
  Definition alt_ok (tags : list (N * positive)) (h : alt_head * code) : bool :=
    match fst h with
    | AltCtor ci =>
      match ctor_tag_of (ci_name ci), lookupN tags (ci_cidx ci) with
      | Some (_, t), Some t' => Pos.eqb t t'
      | _, _ => false
      end
    | AltDefault => true
    end.

  (** A [cases] on [v] with alternatives [alts]: the inductive of the first
      constructor alternative, and the value is of that inductive. *)
  Definition cases_ok (v : kval) (alts : list (alt_head * code)) : bool :=
    let ctor_alts := flat_map (fun '(h, _) => match h with AltCtor ci => [ci_name ci] | _ => [] end) alts in
    match ctor_alts with
    | [] => match v with KNum _ | KEnum _ _ | KCtor _ _ _ => true | _ => false end
    | c0 :: _ =>
      match ctor_tag_of c0 with
      | Some (ind, _) =>
        match lookup (cd_inds cd) ind with
        | Some tags =>
          forallb (alt_ok tags) alts &&
          match v with
          | KEnum ind' n => (ind' =? ind) && match lookupN tags n with Some _ => true | None => false end
          | KCtor ci _ _ =>
            match ctor_tag_of (ci_name ci), lookupN tags (ci_cidx ci) with
            | Some (ind', t), Some t' => (ind' =? ind) && Pos.eqb t t'
            | _, _ => false
            end
          | _ => false
          end
        | None => false
        end
      | None => false
      end
    end.

  Definition ktag_of (v : kval) : option N :=
    match v with
    | KCtor ci _ _ => Some (ci_cidx ci)
    | KNum n | KEnum _ n => Some n
    | _ => None
    end.

  (** The alternative that [alt_for_tag] selects, and the knowledge it gives. *)
  Definition kalt (alts : list (alt_head * code)) (t : N) : option (option string * code) :=
    let fix find_ctor (l : list (alt_head * code)) :=
      match l with
      | [] => None
      | (AltCtor i, k) :: l => if N.eqb (ci_cidx i) t then Some (Some (ci_name i), k) else find_ctor l
      | _ :: l => find_ctor l
      end in
    let fix find_default (l : list (alt_head * code)) :=
      match l with
      | [] => None
      | (AltDefault, k) :: _ => Some (None, k)
      | _ :: l => find_default l
      end in
    match find_ctor alts with
    | Some r => Some r
    | None => find_default alts
    end.

  (** A join point is not a value: only [jmp] uses it. *)
  Definition not_jp (v : kval) : bool := match v with KJp _ _ _ _ => false | _ => true end.

  Definition kvar (ρ : kenv) (x : N) : res kval :=
    match kfind ρ x with
    | Some v => if not_jp v then Ok v else Stuck "a join point used as a value"
    | None => Stuck "unbound variable"
    end.

  Definition karg (ρ : kenv) (a : arg) : res kval :=
    match a with
    | AVar x => kvar ρ x
    | AErased => Ok KErased
    end.

  Fixpoint kargs (ρ : kenv) (args : list arg) : res (list kval) :=
    match args with
    | [] => Ok []
    | a :: args => v <- karg ρ a ;; vs <- kargs ρ args ;; Ok (v :: vs)
    end.

  Definition kbind (ρ : kenv) (ps : list N) (vs : list kval) : kenv :=
    app (rev (combine ps vs)) ρ.

  Fixpoint kassoc (l : list (N * kval)) (k : N) : option kval :=
    match l with
    | [] => None
    | (k', v) :: l => if N.eqb k k' then Some v else kassoc l k
    end.

  Definition kscalar (v : option kval) (key : N) : res kval :=
    match v with
    | Some (KCtor _ _ sc) =>
      match kassoc (rev sc) key with
      | Some ((KNum _ | KEnum _ _) as w) => Ok w
      | _ => Stuck "scalar field not written"
      end
    | _ => Stuck "scalar projection of a non-object"
    end.

  Definition kset_scalar (ρ : kenv) (x y : N) (key : N) : res kenv :=
    match kfind ρ x, kfind ρ y with
    | Some (KCtor i objs sc), Some ((KNum _ | KEnum _ _) as m) => Ok ((x, KCtor i objs (app sc [(key, m)])) :: ρ)
    | _, _ => Stuck "uset/sset on a non-object or a non-number"
    end.

  Definition klit (bt : btype) (n : N) : res kval :=
    match bt with
    | BEnum ind _ => Ok (KEnum ind n)
    | BTy _ => if small n then Ok (KNum n) else Stuck "literal out of the 63-bit range"
    end.

  Definition known_after (x : N) (v : value) (κ : list (N * string)) : list (N * string) :=
    match v with VCtor ci _ => (x, ci_name ci) :: κ | _ => κ end.

  Definition proj_check (κ : list (N * string)) (y i : N) (v : option kval) : res (ctor_info * list kval * list (N * kval)) :=
    match v with
    | Some (KCtor ci objs sc) =>
      match proj_ctor κ y i with
      | Some c => if c =? ci_name ci then Ok (ci, objs, sc) else Stuck "projection: not the constructor of the translation"
      | None => Stuck "projection: no constructor"
      end
    | _ => Stuck "projection of a non-object"
    end.

  Fixpoint ceval_code (n : nat) (ρ : kenv) (κ : list (N * string)) (c : code) {struct n} : res kval :=
    match n with
    | O => Timeout
    | S n =>
      match c with
      | CLet x bt v k => w <- ceval_let n ρ κ bt v ;; ceval_code n ((x, w) :: ρ) (known_after x v κ) k
      | CJp j ps b k => ceval_code n ((j, KJp ρ κ ps b) :: ρ) κ k
      | CJmp j args =>
        vs <- kargs ρ args ;;
        match kfind ρ j with
        | Some (KJp ρ' κ' ps body) =>
          if Nat.eqb (length ps) (length vs) then ceval_code n (kbind ρ' (param_vars ps) vs) κ' body
          else Stuck "jmp: wrong number of arguments"
        | _ => Stuck "jmp: not a join point"
        end
      | CCases x alts =>
        match kfind ρ x with
        | Some v =>
          if cases_ok v alts then
            match option_bind (fun t => kalt alts t) (ktag_of v) with
            | Some (Some cn, k) => ceval_code n ρ ((x, cn) :: κ) k
            | Some (None, k) => ceval_code n ρ κ k
            | None => Stuck "cases: no alternative"
            end
          else Stuck "cases: not of the inductive of the alternatives"
        | None => Stuck "cases: unbound variable"
        end
      | CRet x => kvar ρ x
      | CUset x i y k => ρ' <- kset_scalar ρ x y i ;; ceval_code n ρ' κ k
      | CSset x m off y _ k => ρ' <- kset_scalar ρ x y (m + off) ;; ceval_code n ρ' κ k
      | CUnreach => Stuck "unreach"
      end
    end

  with ceval_let (n : nat) (ρ : kenv) (κ : list (N * string)) (bt : btype) (v : value) {struct n} : res kval :=
    match n with
    | O => Timeout
    | S n =>
      match v with
      | VLitNat m | VLitU8 m | VLitU16 m | VLitU32 m | VLitU64 m | VLitUSize m => klit bt m
      | VLitStr s => if forallb (fun c => N.ltb c (2 ^ 63)) (code_points s) then Ok (KStr s)
                     else Stuck "string literal"
      | VErased => Ok KErased
      | VCtor i args =>
        vs <- kargs ρ args ;;
        if N.eqb (N.of_nat (length vs)) (ci_size i) then Ok (KCtor i vs []) else Stuck "ctor: wrong number of fields"
      | VOproj i y =>
        res_bind (proj_check κ y i (kfind ρ y)) (fun '(_, objs, _) =>
        of_option "oproj: no such field" (nth_opt objs i))
      | VUproj i y =>
        res_bind (proj_check κ y 0 (kfind ρ y)) (fun _ => kscalar (kfind ρ y) i)
      | VSproj m off y =>
        res_bind (proj_check κ y 0 (kfind ρ y)) (fun _ => kscalar (kfind ρ y) (m + off))
      | VFap f args => vs <- kargs ρ args ;; ccall n f vs
      | VPap f args =>
        vs <- kargs ρ args ;;
        match arity P f with
        | Some ar => if Nat.ltb (length vs) ar then Ok (KPap f vs) else Stuck "pap: not partial"
        | None => Stuck "pap: unknown name"
        end
      | VAp f args =>
        vs <- kargs ρ args ;;
        match kfind ρ f with
        | Some w => capply n w vs
        | None => Stuck "ap: unbound variable"
        end
      end
    end

  with ccall (n : nat) (f : string) (vs : list kval) {struct n} : res kval :=
    match n with
    | O => Timeout
    | S n =>
      match ip_decl P f with
      | Some (Decl _ ps _ body) =>
        if Nat.eqb (length ps) (length vs) then ceval_code n (kbind [] (param_vars ps) vs) [] body
        else Stuck "call: wrong number of arguments"
      | Some (ExternDecl _ _ _) => Stuck "call of an extern declaration"
      | None =>
        match kprim f with
        | Some (ar, g) =>
          if Nat.eqb ar (length vs) then of_option "builtin stuck" (g vs)
          else Stuck "builtin: wrong number of arguments"
        | None => Stuck "unknown name"
        end
      end
    end

  with capply (n : nat) (v : kval) (vs : list kval) {struct n} : res kval :=
    match n with
    | O => Timeout
    | S n =>
      match vs with
      | [] => Ok v
      | _ :: _ =>
        match v with
        | KPap f us =>
          let all := app us vs in
          match arity P f with
          | Some ar =>
            if Nat.ltb (length all) ar then Ok (KPap f all)
            else r <- ccall n f (firstn ar all) ;; capply n r (skipn ar all)
          | None => Stuck "ap: unknown name"
          end
        | _ => Stuck "ap: not a closure"
        end
      end
    end.

  Definition ceval_decl (fuel : nat) (c : string) : res kval :=
    match ip_decl P c with
    | Some (Decl _ ps _ body) =>
      match ps with [] => ceval_code fuel [] [] body | _ => Ok (KPap c []) end
    | _ => Stuck "no declaration"
    end.

  (** The values that the translation computes before the entry (in this
      order), then the entry. Each value must terminate, since the target
      computes it whether or not the entry needs it. *)
  Definition values_of : list string :=
    let ds := prog_decls p in value_order ds (closed_in_block ds) (prog_entry p).

  Fixpoint ceval_values (fuel : nat) (vs : list string) : res (list (string * kval)) :=
    match vs with
    | [] => Ok []
    | c :: vs => w <- ceval_decl fuel c ;; ws <- ceval_values fuel vs ;; Ok ((c, w) :: ws)
    end.

  Definition ceval_program (fuel : nat) : res kval :=
    _ <- ceval_values fuel values_of ;; ceval_decl fuel (prog_entry p).
End Checked.

Definition ceval_prog (fuel : nat) (p : program) : res kval :=
  ceval_program p (build_cenv (prog_inductives p)) fuel.
