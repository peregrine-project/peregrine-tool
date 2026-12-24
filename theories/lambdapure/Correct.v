(** * Correctness of the translation λpure → λANF

    The forward simulation from the λpure interpreter ([Eval.v]) to
    CertiRocq's λANF semantics, for the translation of [ToANF.v], and its
    composition with CertiRocq's λANF pipeline theorem.

    Target semantics: [bstep_e] of [LambdaANF/eval.v], the big-step semantics
    with the rule [BStep_prim] for primitive operations, with the primitive
    environment [lp_prims] below (the [PrimInt63] operations of [prim_ops]).
    The pipeline theorem for [bstep_e] with a first-order primitive
    environment ([anf_pipeline_bstep_e_correct]) is composed with the
    simulation in [Compose.v] (see [doc/lambdapure.md]).

    The simulation is proved by induction on the fuel of the interpreter,
    with one lemma per construct ([sim_*] below). The cases that are not
    proved are the hypotheses [H_*] of the main theorem
    [lambdapure_to_anf_correct], each stated for the program at hand. *)

From Stdlib Require Import List NArith ZArith Bool Lia.
From Stdlib Require Import Uint63.
From MetaRocq.Utils Require Import bytestring ReflectEq.
From CertiRocq.Common Require Import AstCommon.
From CertiRocq.LambdaANF Require Import term eval identifiers List_util term_util.
From Peregrine.lambdapure Require Import Syntax Eval ToANF CEval CEvalErase.

Import ListNotations.
Local Open Scope bs_scope.

(** ** The primitive environment *)

Definition vint (i : PrimInt63.int) : val := Vprim (existT _ AstCommon.primInt i).

Definition as_int (v : val) : option PrimInt63.int :=
  match v with
  | Vprim (existT t a) =>
    match t as t0 return prim_value t0 -> option PrimInt63.int with
    | AstCommon.primInt => fun a => Some a
    | _ => fun _ => None
    end a
  | _ => None
  end.

Definition prim_bin (f : PrimInt63.int -> PrimInt63.int -> val) (vs : list val) : option val :=
  match vs with
  | [a; b] => match as_int a, as_int b with Some a, Some b => Some (f a b) | _, _ => None end
  | _ => None
  end.

Section Prims.
  (** The tags of [Bool.false] and [Bool.true]: the comparisons return them. *)
  Variables (fT tT : ctor_tag).

  Definition vbool (b : bool) : val := Vconstr (if b then tT else fT) [].

  Definition prim_impl (s : string) : list val -> option val :=
    if s =? "add" then prim_bin (fun a b => vint (PrimInt63.add a b))
    else if s =? "sub" then prim_bin (fun a b => vint (PrimInt63.sub a b))
    else if s =? "mul" then prim_bin (fun a b => vint (PrimInt63.mul a b))
    else if s =? "div" then prim_bin (fun a b => vint (PrimInt63.div a b))
    else if s =? "mod" then prim_bin (fun a b => vint (PrimInt63.mod a b))
    else if s =? "land" then prim_bin (fun a b => vint (PrimInt63.land a b))
    else if s =? "lor" then prim_bin (fun a b => vint (PrimInt63.lor a b))
    else if s =? "lxor" then prim_bin (fun a b => vint (PrimInt63.lxor a b))
    else if s =? "lsl" then prim_bin (fun a b => vint (PrimInt63.lsl a b))
    else if s =? "lsr" then prim_bin (fun a b => vint (PrimInt63.lsr a b))
    else if s =? "eqb" then prim_bin (fun a b => vbool (PrimInt63.eqb a b))
    else if s =? "ltb" then prim_bin (fun a b => vbool (PrimInt63.ltb a b))
    else if s =? "leb" then prim_bin (fun a b => vbool (PrimInt63.leb a b))
    else fun _ => None.

  (** The primitive environment of [bstep_e]: identifier [prim_id k] of
      [prim_ops] is the operation of that name. *)
  Definition lp_prims : prims :=
    fold_left (fun m '(s, k) => M.set (prim_id k) (prim_impl s) m) prim_ops (M.empty _).
End Prims.

(** The tags of [Bool.false]/[Bool.true] in the constructor environment of a
    program, as [bool_tags] of [ToANF.v] computes them. *)
Definition cd_bool_tags (cd : cenv_data) : ctor_tag * ctor_tag :=
  match lookup (cd_inds cd) "Bool" with
  | Some tags => (match lookupN tags 0 with Some t => t | None => box_tag end,
                  match lookupN tags 1 with Some t => t | None => box_tag end)
  | None => (box_tag, box_tag)
  end.

Definition prims_of (cd : cenv_data) : prims :=
  let '(fT, tT) := cd_bool_tags cd in lp_prims fT tT.

(** ** Inlined builtins

    The value computed by the code of an inlined builtin ([inline_ctx] of
    [ToANF.v]). [nsub63] is the composition of the primitive operations of
    [Nat.sub]. *)
Definition nsub63 (a b : PrimInt63.int) : PrimInt63.int :=
  let one := Uint63.of_Z 1 in let two := Uint63.of_Z 2 in let s62 := Uint63.of_Z 62 in
  PrimInt63.mul (PrimInt63.sub a b)
    (PrimInt63.sub one
       (PrimInt63.lsr
          (PrimInt63.sub (PrimInt63.sub (PrimInt63.lsr a one) (PrimInt63.lsr b one))
             (PrimInt63.mul (PrimInt63.mod b two) (PrimInt63.sub one (PrimInt63.mod a two))))
          s62)).

Definition inline_sem (pr : prims) (k : inline_kind) (ws : list val) : option val :=
  match k with
  | IOp o => match M.get (pop o) pr with Some f => f ws | None => None end
  | IMask o w =>
    match M.get (pop o) pr with
    | Some f =>
      match f ws with
      | Some t => match as_int t with
                  | Some ti => Some (vint (PrimInt63.land ti (Uint63.of_Z (Z.of_N (2 ^ w - 1)))))
                  | None => None
                  end
      | None => None
      end
    | None => None
    end
  | ISub =>
    match ws with
    | [wa; wb] => match as_int wa, as_int wb with Some a, Some b => Some (vint (nsub63 a b)) | _, _ => None end
    | _ => None
    end
  end.

Definition bool_tags_ok (cd : cenv_data) : Prop :=
  exists tags fT tT, lookup (cd_inds cd) "Bool" = Some tags /\ lookupN tags 0 = Some fT /\ lookupN tags 1 = Some tT.

Lemma has_bool_ok cd : has_bool cd = true -> bool_tags_ok cd.
Proof.
  unfold has_bool, bool_tags_ok. destruct (lookup (cd_inds cd) "Bool") as [tags |]; [| discriminate].
  destruct (lookupN tags 0) as [fT |] eqn:E0, (lookupN tags 1) as [tT |] eqn:E1; try discriminate.
  intros _. exists tags, fT, tT. auto.
Qed.

(** ** Well-formedness (decidable) *)

(** [mark_code] changes nothing: no literal needs the enumeration inference
    (true of the 188 programs of [test/lambdapure]). *)
Fixpoint marks_noop (h : list (N * string)) (c : code) : bool :=
  match c with
  | CLet x (BTy _) v k =>
    negb (small_lit v && match lookupN h x with Some _ => true | None => false end)
    && marks_noop h k
  | CLet _ _ _ k | CUset _ _ _ k | CSset _ _ _ _ _ k => marks_noop h k
  | CJp _ _ b k => marks_noop h b && marks_noop h k
  | CCases _ alts =>
    (fix go (l : list (alt_head * code)) : bool :=
       match l with [] => true | (_, k) :: l => marks_noop h k && go l end) alts
  | _ => true
  end.

Definition decl_wf (cd : cenv_data) (ds : list decl) (d : decl) : bool :=
  match d with
  | Decl n _ _ b =>
    (* a declaration is not shadowed by a builtin of the interpreter *)
    match impurePrims n with Some _ => false | None => true end
    && marks_noop (code_hints cd ds (code_jps b) b) b
  | ExternDecl _ _ _ => true
  end.

Fixpoint names_nodup (l : list string) : bool :=
  match l with
  | [] => true
  | x :: l => negb (mem x l) && names_nodup l
  end.

Fixpoint pos_nodup (l : list positive) : bool :=
  match l with
  | [] => true
  | x :: l => negb (existsb (Pos.eqb x) l) && pos_nodup l
  end.

(** The tags of the constructors of each inductive are distinct and belong
    to one inductive of the constructor environment. *)
Definition inds_ok (cd : cenv_data) : bool :=
  forallb (fun '(_, tags) =>
             pos_nodup (map snd tags) &&
             match tags with
             | [] => true
             | (_, t0) :: _ =>
               forallb (fun '(_, t) =>
                          match M.get t (cd_cenv cd), M.get t0 (cd_cenv cd) with
                          | Some i, Some i0 => Pos.eqb (ctor_ind_tag i) (ctor_ind_tag i0)
                          | _, _ => false
                          end) tags
             end) (cd_inds cd).

Definition wf_prog (p : program) : bool :=
  let cd := build_cenv (prog_inductives p) in
  names_nodup (map decl_name (prog_decls p))
  && names_nodup (map fst (cd_ctors cd))
  && forallb (decl_wf cd (prog_decls p)) (prog_decls p)
  && inds_ok cd.

(** ** References to values

    A declaration without parameters that no function refers to is a value
    ([GVal]), bound before the entry. [gval_refs_in G bvs c]: the code [c]
    refers to values only in [bvs], and partially applies only functions
    with a curried wrapper or of arity 1. *)
Fixpoint gval_refs_in (G : genv) (bvs : list string) (c : code) : bool :=
  match c with
  | CLet _ _ v k =>
    match v with
    | VFap f _ =>
      match lookup (g_globals G) f with
      | Some (GVal _) => mem f bvs
      | _ => true
      end
    | VPap f _ =>
      match lookup (g_globals G) f with
      | Some (GVal _) => mem f bvs
      | Some (GFun fv ar w) => Nat.ltb ar 2 || negb (Pos.eqb w fv)
      | None => true
      end
    | _ => true
    end && gval_refs_in G bvs k
  | CJp _ _ b k => gval_refs_in G bvs b && gval_refs_in G bvs k
  | CCases _ alts =>
    (fix go (l : list (alt_head * code)) : bool :=
       match l with [] => true | (_, k) :: l => gval_refs_in G bvs k && go l end) alts
  | CUset _ _ _ k | CSset _ _ _ _ _ k => gval_refs_in G bvs k
  | _ => true
  end.


(** ** The value relation and the environment relation *)

Section Relations.
  (** The constructors of the program, its globals, and the block of
      functions ([Efun B main] is the translated term). *)
  Variables (cd : cenv_data) (G : genv) (B : fundefs).
  (** [vof c w]: the value [c] (a [GVal] global) evaluates to [w]. *)
  Variable (vof : string -> kval -> Prop).

  Definition num_val (n : N) : val := Vprim (prim_int (Z.of_N n)).

  (** The closure of a function of the block. *)
  Definition gclo (f : var) : val := Vfun (M.empty _) B f.

  (** The body of the curried wrapper of a function [fv] of arity [ar] after
      [k] more lambdas, with the parameters [acc] already bound (last first):
      the shape of [go k acc] in [curried_body]. *)
  Inductive cur_go (fv : var) (ar : nat) : nat -> list var -> exp -> Prop :=
  | CG0 : forall acc r,
      cur_go fv ar 0 acc (Eletapp r fv (ft ar) (rev acc) (Ehalt r))
  | CGS : forall k acc g x b,
      cur_go fv ar k (x :: acc) b ->
      NoDup (g :: x :: fv :: acc) ->
      cur_go fv ar (S k) acc (Efun (Fcons g (ft 1) [x] b Fnil) (Ehalt g)).

  (** [V v v']: the λpure value [v] is represented by the λANF value [v'].
      A number is a 63-bit primitive integer, an enumeration value the
      nullary constructor of its [cidx]; an erased value the constructor
      [box_tag]; an object the constructor of its name with the fields of its
      layout; a partial application of [f] to [us] the curried closure of [f]
      after [us]. *)
  (** A string: the list of its code points ([str_nil], [str_cons]). *)
  Fixpoint str_val (tn tc : ctor_tag) (cs : list N) : val :=
    match cs with
    | [] => Vconstr tn []
    | c :: cs => Vconstr tc [num_val c; str_val tn tc cs]
    end.

  Inductive V : kval -> val -> Prop :=
  | V_erased : V KErased (Vconstr box_tag [])
  | V_num : forall n, small n = true -> V (KNum n) (num_val n)
  | V_str : forall s cn cc,
      lookup (cd_ctors cd) str_nil = Some cn -> lookup (cd_ctors cd) str_cons = Some cc ->
      forallb (fun c => N.ltb c (2 ^ 63)) (code_points s) = true ->
      V (KStr s) (str_val (c_tag cn) (c_tag cc) (code_points s))
  | V_enum : forall ind tags n t,
      lookup (cd_inds cd) ind = Some tags -> lookupN tags n = Some t ->
      V (KEnum ind n) (Vconstr t [])
  | V_ctor : forall ci objs sc c vs,
      lookup (cd_ctors cd) (ci_name ci) = Some c ->
      Vfields objs sc (c_size c + c_usize c) (c_layout c) vs ->
      V (KCtor ci objs sc) (Vconstr (c_tag c) vs)
  | V_pap0 : forall f fv ar w,
      lookup (g_globals G) f = Some (GFun fv ar w) -> 1 <= ar -> (w <> fv \/ ar = 1) ->
      V (KPap f []) (gclo w)
  | V_papk : forall f fv ar w us rho g x b acc,
      lookup (g_globals G) f = Some (GFun fv ar w) ->
      length us = length acc -> 1 <= length us -> length us < ar ->
      cur_go fv ar (ar - 1 - length us) (x :: acc) b ->
      NoDup (g :: x :: fv :: acc) ->
      M.get fv rho = Some (gclo fv) ->
      Vargs (rev us) acc rho ->
      V (KPap f us) (Vfun rho (Fcons g (ft 1) [x] b Fnil) g)
  (** The fields of an object, in the order of the layout: object fields by
      index, [USize] fields by key [i], the other scalar fields by key
      [size + usize + offset] ([base] is [size + usize]). *)
  with Vfields : list kval -> list (N * kval) -> N -> list field -> list val -> Prop :=
  | VF_nil : forall objs sc base, Vfields objs sc base [] []
  | VF_obj : forall objs sc base i t o v lay vs,
      nth_opt objs i = Some o -> V o v -> Vfields objs sc base lay vs ->
      Vfields objs sc base (FObject i t :: lay) (v :: vs)
  | VF_usize : forall objs sc base i w v lay vs,
      kassoc (rev sc) i = Some w -> V w v -> Vfields objs sc base lay vs ->
      Vfields objs sc base (FUSize i :: lay) (v :: vs)
  | VF_scalar : forall objs sc base bytes off t w v lay vs,
      kassoc (rev sc) (base + off) = Some w -> V w v -> Vfields objs sc base lay vs ->
      Vfields objs sc base (FScalar bytes off t :: lay) (v :: vs)
  (** The arguments of a curried closure: [Vargs us xs rho], the variables
      [xs] bound in [rho] to values related to [us]. *)
  with Vargs : list kval -> list var -> M.t val -> Prop :=
  | VA_nil : forall rho, Vargs [] [] rho
  | VA_cons : forall u us x xs rho u',
      M.get x rho = Some u' -> V u u' -> Vargs us xs rho -> Vargs (u :: us) (x :: xs) rho.

  (** The globals in a λANF environment: the functions of the block are
      bound to their closures, the values of [bvs] to values related to
      theirs. *)
  Definition globals_in (bvs : list string) (s : positive) (rho : M.t val) : Prop :=
    forall f gi, lookup (g_globals G) f = Some gi ->
      match gi with
      | GFun fv _ w => (fv < s)%positive /\ (w < s)%positive /\
                      M.get fv rho = Some (gclo fv) /\ M.get w rho = Some (gclo w)
      | GVal x => (x < s)%positive /\
                 (mem f bvs = true -> exists w w', vof f w /\ M.get x rho = Some w' /\ V w w')
      end.

  (** The environment of a join point's body: [σ'] extended with the
      parameters. *)
  Definition jp_lenv (σ' : lenv) (pps : list param) (ps' : list var) : lenv :=
    fold_left (fun σ '((p, bt), p') => with_enum (with_var σ p p') p bt) (combine pps ps') σ'.

  (** [env_rel σ s ρ κ rho]: the environment [σ] of the translation, after
      the variables [< s] were allocated, relates the environment [ρ] and the
      knowledge of constructors [κ] of the checked interpreter to the λANF
      environment [rho]: variables to related values, join points to the
      closures of their translations, whose environments are related in
      turn; the knowledge of constructors is the translation's. *)
  Inductive env_rel (bvs : list string) : lenv -> positive -> kenv -> list (N * string) -> M.t val -> Prop :=
  | ER : forall σ s ρ κ rho,
      l_pending σ = [] ->
      l_known σ = κ ->
      (forall x x', lookupN (l_vars σ) x = Some x' ->
         (x' < s)%positive /\
         forall w, kfind ρ x = Some w -> not_jp w = true ->
                   exists w', M.get x' rho = Some w' /\ V w w') ->
      (forall j j' m, lookupN (l_jps σ) j = Some (j', m) ->
         (j' < s)%positive /\
         forall ρ' κ' pps body, kfind ρ j = Some (KJp ρ' κ' pps body) ->
           length pps = m /\ gval_refs_in G bvs body = true /\
           exists σ' s1 ps' s2 b rho',
             tmap (fun _ => fresh) pps (Pos.succ j') = inr (ps', s1) /\
             tr_code G (jp_lenv σ' pps ps') body s1 = inr (b, s2) /\
             M.get j' rho = Some (Vfun rho' (Fcons j' (ft m) ps' b Fnil) j') /\
             env_rel bvs σ' j' ρ' κ' rho') ->
      globals_in bvs s rho ->
      env_rel bvs σ s ρ κ rho.

  Lemma env_rel_inv bvs σ s ρ κ rho :
    env_rel bvs σ s ρ κ rho ->
    l_pending σ = [] /\ l_known σ = κ /\
    (forall x x', lookupN (l_vars σ) x = Some x' ->
       (x' < s)%positive /\
       forall w, kfind ρ x = Some w -> not_jp w = true ->
                 exists w', M.get x' rho = Some w' /\ V w w') /\
    (forall j j' m, lookupN (l_jps σ) j = Some (j', m) ->
       (j' < s)%positive /\
       forall ρ' κ' pps body, kfind ρ j = Some (KJp ρ' κ' pps body) ->
         length pps = m /\ gval_refs_in G bvs body = true /\
         exists σ' s1 ps' s2 b rho',
           tmap (fun _ => fresh) pps (Pos.succ j') = inr (ps', s1) /\
           tr_code G (jp_lenv σ' pps ps') body s1 = inr (b, s2) /\
           M.get j' rho = Some (Vfun rho' (Fcons j' (ft m) ps' b Fnil) j') /\
           env_rel bvs σ' j' ρ' κ' rho') /\
    globals_in bvs s rho.
  Proof. intros H; destruct H; auto 6. Qed.
End Relations.

(** ** The simulation *)

Definition cd (p : program) := build_cenv (prog_inductives p).
Definition pr (p : program) := prims_of (cd p).
Definition cenv (p : program) := cd_cenv (cd p).

Section Sim.
  (** The program, the fuel of its run, its globals and its block. *)
  Variables (p : program) (fuel0 : nat) (G : genv) (B : fundefs).

  Notation cd := (cd p).
  Notation pr := (pr p).
  Notation cenv := (cenv p).

  (** The value of a [GVal] global: the result of running it (with the
      fuel of the run). *)
  Definition value_of (c : string) (w : kval) : Prop :=
    ceval_decl p cd fuel0 c = Ok w.

  Notation V := (V cd G B).
  Notation env_rel := (env_rel cd G B value_of).

  (** Applying a value to arguments one at a time, in λANF. *)
  Inductive app_chain : val -> list val -> val -> Prop :=
  | AC_nil : forall v, app_chain v [] v
  | AC_cons : forall rho fl g x b w ws rho1 v1 k r,
      find_def g fl = Some (ft 1, [x], b) ->
      set_lists [x] [w] (def_funs fl fl rho rho) = Some rho1 ->
      bstep_e pr cenv rho1 b v1 k ->
      app_chain v1 ws r ->
      app_chain (Vfun rho fl g) (w :: ws) r.

  (** The simulation of code at fuel [n], for the code [c]: if the
      translation of [c] is [e] and the environments are related, a run of
      the checked interpreter that returns [v] is matched by an evaluation
      of [e] to a value related to [v]. *)
  Definition sim_code_at (n : nat) (c : code) : Prop :=
    forall bvs σ s e s' ρ κ rho v,
      gval_refs_in G bvs c = true ->
      tr_code G σ c s = inr (e, s') ->
      env_rel bvs σ s ρ κ rho ->
      ceval_code p cd n ρ κ c = Ok v ->
      exists v' k, bstep_e pr cenv rho e v' k /\ V v v'.

  (** The simulation of [let x := v]: the context [C] of the translation
      leads from [rho] to an environment related to the extended one. (A
      constructor with scalar fields, whose allocation is emitted later, is
      excluded: [l_pending σ' = []].) *)
  Definition sim_let_at (n : nat) (v : value) : Prop :=
    forall bvs σ s x bt C σ' s1 ρ κ rho w,
      gval_refs_in G bvs (CLet x bt v (CRet x)) = true ->
      tr_let G σ x bt v s = inr ((C, σ'), s1) ->
      l_pending σ' = [] ->
      env_rel bvs σ s ρ κ rho ->
      ceval_let p cd n ρ κ bt v = Ok w ->
      exists rho', env_rel bvs σ' s1 ((x, w) :: ρ) (known_after x v κ) rho' /\
        forall e v' k, bstep_e pr cenv rho' e v' k -> exists k', bstep_e pr cenv rho (C e) v' k'.

  (** The simulation of a call of a global of the block. *)
  Definition sim_call_at (n : nat) (f : string) : Prop :=
    forall fv ar w vs ws r,
      lookup (g_globals G) f = Some (GFun fv ar w) ->
      Forall2 V vs ws -> length vs = ar ->
      ccall p cd n f vs = Ok r ->
      exists xs body rho'' r' k,
        find_def fv B = Some (ft ar, xs, body) /\
        set_lists xs ws (def_funs B B (M.empty _) (M.empty _)) = Some rho'' /\
        bstep_e pr cenv rho'' body r' k /\ V r r'.

  (** The simulation of the application of a closure. *)
  Definition sim_apply_at (n : nat) : Prop :=
    forall u u' vs ws r,
      V u u' -> Forall2 V vs ws ->
      capply p cd n u vs = Ok r ->
      exists r', app_chain u' ws r' /\ V r r'.

  Definition Sim (n : nat) : Prop :=
    (forall c, sim_code_at n c) /\ (forall v, sim_let_at n v) /\
    (forall f, sim_call_at n f) /\ sim_apply_at n.

  (** *** The cases that remain hypotheses

      Each is the step of the induction for one construct, from the
      simulation at fuel [n] to the construct at fuel [S n]. *)

  (** Builtins: the λANF functions of [builtin_impl] compute the builtins
      on 63-bit integers. *)
  Definition inline_spec : Prop :=
    forall f k vs ws r g,
      bool_tags_ok cd -> inline_op f = Some k -> kprim f = Some (length vs, g) ->
      Forall2 V vs ws -> g vs = Some r ->
      exists v, inline_sem pr k ws = Some v /\ V r v.

  (** And the builtins of [inline_ops], translated to primitive operations
      at their calls, compute them ([inline_spec]). *)
  Definition H_builtins : Prop :=
    (forall n f, ip_decl (CEval.P p) f = None -> Sim n -> sim_call_at (S n) f) /\ inline_spec.

  (** *** The structure of the translated program

      Facts about the output of [to_anf_tm] that the simulation uses: the
      globals and the block of functions, the translations of the
      declarations, and the chain of values before the entry. *)

  Definition find_def_some (f : var) : Prop := exists t xs e, find_def f B = Some (t, xs, e).

  Definition glob_facts (gb : positive) : Prop :=
    (forall f t xs e, find_def f B = Some (t, xs, e) -> (f < gb)%positive) /\
    forall f gi, lookup (g_globals G) f = Some gi ->
      match gi with
      | GFun fv ar w =>
        find_def_some fv /\ find_def_some w /\ arity (CEval.P p) f = Some ar /\
        (w <> fv -> 2 <= ar /\
                   exists x1 b, find_def w B = Some (ft 1, [x1], b) /\
                                cur_go fv ar (ar - 1) [x1] b /\ x1 <> fv)
      | GVal x => (x < gb)%positive /\ ~ find_def_some x /\
                 (forall f' , lookup (g_globals G) f' = Some (GVal x) -> f' = f) /\
                 exists nm rt body, ip_decl (CEval.P p) f = Some (Decl nm [] rt body)
      end.

  Definition decl_facts (gb : positive) : Prop :=
    forall f n ps rt body fv ar w,
      ip_decl (CEval.P p) f = Some (Decl n ps rt body) ->
      lookup (g_globals G) f = Some (GFun fv ar w) ->
      ar = length ps /\ gval_refs_in G [] body = true /\
      exists ps' b s0 s1 s2,
        find_def fv B = Some (ft ar, ps', b) /\ (gb <= s0)%positive /\
        tmap (fun _ => fresh) ps s0 = inr (ps', s1) /\
        tr_code G (jp_lenv lenv0 ps ps') body s1 = inr (b, s2).

  (** The chain of values, then the entry. *)
  Inductive main_rel (gb : positive) : list string -> list string -> exp -> Prop :=
  | MR_val_entry : forall bvs x,
      lookup (g_globals G) (prog_entry p) = Some (GVal x) ->
      mem (prog_entry p) bvs = true ->
      main_rel gb [] bvs (Ehalt x)
  | MR_fun_entry : forall bvs fv w r,
      lookup (g_globals G) (prog_entry p) = Some (GFun fv 0 w) ->
      main_rel gb [] bvs (Eletapp r fv (ft 0) [] (Ehalt r))
  | MR_pap_entry : forall bvs fv ar w,
      lookup (g_globals G) (prog_entry p) = Some (GFun fv (S ar) w) ->
      w <> fv \/ ar = 0 ->
      main_rel gb [] bvs (Ehalt w)
  | MR_value : forall c vs bvs x n rt body tmp ec s1 rest,
      lookup (g_globals G) c = Some (GVal x) ->
      ip_decl (CEval.P p) c = Some (Decl n [] rt body) ->
      gval_refs_in G bvs body = true ->
      (gb <= tmp)%positive ->
      tr_code G lenv0 body (Pos.succ tmp) = inr (ec, s1) ->
      main_rel gb vs (c :: bvs) rest ->
      main_rel gb (c :: vs) bvs (Efun (Fcons tmp (ft 0) [] ec Fnil) (Eletapp x tmp (ft 0) [] rest)).

  Definition tr_facts (main : exp) : Prop :=
    g_cd G = cd /\
    exists gb, glob_facts gb /\ decl_facts gb /\ main_rel gb (values_of p) [] main.
End Sim.

(** The translation produces a program of this structure. *)
Definition H_to_anf (p : program) : Prop :=
  forall env e prs, to_anf p = inr ((env, e), prs) ->
    exists G B main, e = Efun B main /\ tr_facts p G B main /\
      (let '(_, _, cenv', _, _, _, _, _) := env in cenv' = cenv p).

Lemma bs_eqb_eq (a b : string) : (a =? b) = true <-> a = b.
Proof.
  pose proof (@ReflectEq.eqb_spec _ StringOT.reflect_eq_string a b) as Hr.
  change (@ReflectEq.eqb _ StringOT.reflect_eq_string a b) with (a =? b) in Hr.
  destruct Hr as [H | H]; split; intros; subst; auto; try congruence.
Qed.

(** The builtins of [inline_ops] are builtins of the interpreter: no
    declaration of the program has their names. *)
Lemma lookup_In_key {A} (l : list (string * A)) f a : lookup l f = Some a -> In (f, a) l.
Proof.
  induction l as [| [g b] l IH]; cbn [lookup]; [discriminate |].
  destruct (f =? g) eqn:E.
  - intros H. injection H as <-. apply bs_eqb_eq in E. subst. left. reflexivity.
  - intros H. right. auto.
Qed.

Lemma inline_ops_prims :
  forallb (fun '(g, _) => match impurePrims g with Some _ => true | None => false end) inline_ops = true.
Proof. vm_compute. reflexivity. Qed.

Lemma inline_op_ip p f k : inline_op f = Some k -> ip_decl (CEval.P p) f = None.
Proof.
  intros H. apply lookup_In_key in H.
  pose proof inline_ops_prims as Hp. rewrite forallb_forall in Hp. specialize (Hp _ H).
  cbv beta iota in Hp.
  unfold CEval.P, iprog_of. cbn [ip_decl].
  destruct (impurePrims f); [reflexivity | discriminate Hp].
Qed.

(** ** Facts about the translation monad *)

Definition mono {A} (m : TM A) : Prop := forall s a s', m s = inr (a, s') -> (s <= s')%positive.

Lemma mono_tret {A} (a : A) : mono (tret a).
Proof. intros s b s' H. inversion H; subst. lia. Qed.

Lemma mono_fresh : mono fresh.
Proof. intros s a s' H. inversion H; subst. lia. Qed.

Lemma mono_tfail {A} msg : mono (@tfail A msg).
Proof. intros s a s' H. discriminate. Qed.

Lemma mono_tbind {A B} (m : TM A) (f : A -> TM B) :
  mono m -> (forall a, mono (f a)) -> mono (tbind m f).
Proof.
  intros Hm Hf s b s' H. unfold tbind in H.
  destruct (m s) as [e | [a s1]] eqn:E; [discriminate |].
  pose proof (Hm _ _ _ E). pose proof (Hf _ _ _ _ H). lia.
Qed.

Lemma mono_opt {A} msg (o : option A) : mono (opt_to_tm msg o).
Proof. destruct o; [apply mono_tret | apply mono_tfail]. Qed.

Lemma mono_tmap {A B} (f : A -> TM B) l : (forall a, mono (f a)) -> mono (tmap f l).
Proof.
  intros Hf. induction l as [| a l IH]; simpl; [apply mono_tret |].
  apply mono_tbind; [apply Hf | intros b]. apply mono_tbind; [apply IH | intros; apply mono_tret].
Qed.

Ltac mono_tac :=
  repeat first
    [ assumption
    | apply mono_tret | apply mono_fresh | apply mono_tfail | apply mono_opt
    | apply mono_tbind; [ | intros ? ]
    | apply mono_tmap; intros ?
    | progress cbv zeta
    | match goal with
      | |- mono (match ?x with _ => _ end) => destruct x
      | |- mono (if ?x then _ else _) => destruct x
      end ].

Lemma mono_tr_args σ args : mono (tr_args σ args).
Proof.
  induction args as [| a args IH]; simpl; [apply mono_tret |].
  unfold tr_arg, get_var, box_var. destruct a; mono_tac.
Qed.

Lemma mono_apply_one_by_one f ys x : mono (apply_one_by_one f ys x).
Proof.
  revert f. induction ys as [| y ys IH]; intros f; simpl; [apply mono_tfail |].
  destruct ys as [| y' ys']; [apply mono_tret |].
  apply mono_tbind; [apply mono_fresh | intros t].
  apply mono_tbind; [apply IH | intros; apply mono_tret].
Qed.

Lemma mono_flush G σ : mono (flush G σ).
Proof.
  unfold flush. apply mono_tbind; [| intros; apply mono_tret].
  generalize (rev (l_pending σ)) as l.
  induction l as [| [x [[c objs] scs]] l IH]; simpl; unfold get_ctor, get_var; mono_tac.
Qed.

Lemma mono_str_build tc cs : forall tl C, mono (str_build tc cs tl C).
Proof.
  induction cs as [| c cs IH]; intros tl C; simpl; [apply mono_tret |].
  apply mono_tbind; [apply mono_fresh | intros cv].
  apply mono_tbind; [apply mono_fresh | intros r]. apply IH.
Qed.

Lemma mono_inline_ctx k a b x' : mono (inline_ctx k a b x').
Proof.
  destruct k; unfold inline_ctx;
    repeat (apply mono_tbind; [apply mono_fresh | intros ?]); apply mono_tret.
Qed.

Lemma mono_tr_let G σ x bt v : mono (tr_let G σ x bt v).
Proof.
  pose proof mono_tr_args. pose proof mono_apply_one_by_one. pose proof mono_str_build.
  pose proof mono_inline_ctx.
  unfold tr_let, enum_tag, get_ctor, get_var, ctor_of.
  destruct v; mono_tac. all: try apply H. all: try apply H0. all: try apply H1. all: try apply H2.
Qed.

Lemma mono_tr_code G : forall c σ, mono (tr_code G σ c).
Proof.
  fix IH 1. intros c σ.
  destruct c; simpl; unfold get_var;
    try (apply mono_tbind; [apply mono_flush | intros [F σ1]]; simpl;
         apply mono_tbind; [| intros; apply mono_tret]).
  - apply mono_tbind; [apply mono_tr_let | intros [C σ']].
    apply mono_tbind; [apply IH | intros; apply mono_tret].
  - mono_tac; apply IH.
  - pose proof mono_tr_args. mono_tac. apply H.
  - apply mono_tbind; [apply mono_opt | intros x']. cbv zeta.
    set (ca := flat_map _ alts).
    destruct ca as [| c0 l] eqn:Eca.
    + destruct alts as [| [h k] alts']; [apply mono_tfail | apply IH].
    + unfold get_ctor. apply mono_tbind; [apply mono_opt | intros ci0].
      apply mono_tbind; [apply mono_opt | intros tags].
      apply mono_tbind; [| intros; apply mono_tret].
      clearbody ca. clear Eca. revert alts. fix IHa 1. intros [| [h k] alts]; [apply mono_tret |].
      destruct h.
      * apply mono_tbind; [apply mono_opt | intros cc].
        apply mono_tbind; [apply IH | intros e].
        apply mono_tbind; [apply IHa | intros; apply mono_tret].
      * apply mono_tbind; [apply mono_tmap; intros [? ?]; apply mono_tbind; [apply IH | intros; apply mono_tret] | intros es].
        apply mono_tbind; [apply IHa | intros; apply mono_tret].
  - mono_tac.
  - mono_tac.
  - mono_tac; apply IH.
  - mono_tac; apply IH.
Qed.

Lemma tbind_fresh {B} (f : var -> TM B) s : tbind fresh f s = f s (Pos.succ s).
Proof. reflexivity. Qed.

Lemma tmap_fresh_range {A} (l : list A) s ps' s1 :
  tmap (fun _ => fresh) l s = inr (ps', s1) ->
  length ps' = length l /\ (s <= s1)%positive /\
  Forall (fun y => (s <= y)%positive /\ (y < s1)%positive) ps' /\ NoDup ps'.
Proof.
  revert s ps' s1. induction l as [| a l IH]; intros s ps' s1 H; simpl in H.
  - inversion H; subst. repeat split; auto; try lia; constructor.
  - rewrite tbind_fresh in H. cbv beta in H. unfold tbind in H.
    destruct (tmap (fun _ => fresh) l (Pos.succ s)) as [e | [ys s2]] eqn:E; [discriminate H |].
    unfold tret in H. inversion H; subst. destruct (IH _ _ _ E) as (Hl & Hle & Hf & Hnd).
    repeat split; simpl; try lia.
    + constructor; [lia |]. eapply Forall_impl; [| exact Hf]. simpl; intros; lia.
    + constructor; auto. intros Hin. rewrite Forall_forall in Hf. apply Hf in Hin. lia.
Qed.

(** ** The environment relation: basic lemmas *)

(** The arguments of a call are variables below the state after them. *)
Lemma tr_args_lt σ args : forall s ys C s',
  tr_args σ args s = inr ((ys, C), s') ->
  (forall x x', lookupN (l_vars σ) x = Some x' -> (x' < s)%positive) ->
  Forall (fun y => (y < s')%positive) ys.
Proof.
  induction args as [| a args IH]; intros s ys C s' Htr Hb; cbn [tr_args] in Htr.
  - unfold tret in Htr. injection Htr as <- _ _. constructor.
  - unfold tbind at 1 in Htr. destruct (tr_arg σ a s) as [? | [[v C1] s1]] eqn:E1; [discriminate |].
    cbv beta iota in Htr.
    unfold tbind at 1 in Htr. destruct (tr_args σ args s1) as [? | [[vs C2] s2]] eqn:E2; [discriminate |].
    cbv beta iota in Htr. unfold tret in Htr. injection Htr as <- _ <-.
    pose proof (mono_tr_args σ args _ _ _ E2) as Hm2.
    assert (Hv : (v < s1)%positive /\ (s <= s1)%positive).
    { destruct a as [x |]; cbn [tr_arg] in E1.
      - unfold tbind, get_var, opt_to_tm in E1.
        destruct (lookupN (l_vars σ) x) as [x' |] eqn:Ex; [| discriminate].
        cbn in E1. injection E1 as <- _ <-. split; [apply (Hb _ _ Ex) | lia].
      - unfold box_var in E1. rewrite tbind_fresh in E1. cbn in E1. injection E1 as <- _ <-. split; lia. }
    constructor; [lia |]. eapply IH; [exact E2 |]. intros x x' Hx. specialize (Hb _ _ Hx). lia.
Qed.

Lemma as_int_inv w i : as_int w = Some i -> w = vint i.
Proof.
  destruct w as [| | [t a] |]; try discriminate. destruct t; cbn; try discriminate.
  intros H. injection H as <-. reflexivity.
Qed.

Section EnvLemmas.
  Variables (cd : cenv_data) (G : genv) (B : fundefs) (vof : string -> kval -> Prop).
  Notation V := (V cd G B).
  Notation env_rel := (env_rel cd G B vof).
  Notation globals_in := (globals_in cd G B vof).

  Lemma globals_in_agree bvs s s' rho rho' :
    globals_in bvs s rho -> (s <= s')%positive ->
    (forall y, (y < s)%positive -> M.get y rho' = M.get y rho) ->
    globals_in bvs s' rho'.
  Proof.
    intros H Hle Hag f gi Hf. specialize (H f gi Hf). destruct gi as [fv ar w | x].
    - destruct H as (H1 & H2 & H3 & H4). repeat split; try lia; rewrite Hag; auto.
    - destruct H as [H1 H2]. split; [lia |]. intros Hm.
      destruct (H2 Hm) as (w & w' & ? & ? & ?). exists w, w'. rewrite Hag; auto.
  Qed.

  (** Weakening: a larger bound, and an environment that agrees below the
      bound. *)
  Lemma env_rel_agree bvs σ s ρ κ rho s' rho' :
    env_rel bvs σ s ρ κ rho -> (s <= s')%positive ->
    (forall y, (y < s)%positive -> M.get y rho' = M.get y rho) ->
    env_rel bvs σ s' ρ κ rho'.
  Proof.
    intros H Hle Hag. destruct H as [σ s ρ κ rho Hp Hk Hv Hj Hg].
    constructor; auto.
    - intros x x' Hx. destruct (Hv x x' Hx) as [Hlt Hw]. split; [lia |].
      intros w Hf Hnj. destruct (Hw w Hf Hnj) as (w' & ? & ?). exists w'. rewrite Hag; auto.
    - intros j j' m Hjm. destruct (Hj j j' m Hjm) as [Hlt Hjp]. split; [lia |].
      intros ρ' κ' pps body Hf. destruct (Hjp _ _ _ _ Hf) as (Hl & Hr & σ' & s1 & ps' & s2 & b & rho'' & H1 & H2 & H3 & H4).
      split; auto. split; auto. exists σ', s1, ps', s2, b, rho''. split; [exact H1 | split; [exact H2 | split; [rewrite Hag; auto | exact H4]]].
    - eapply globals_in_agree; eauto.
  Qed.

  Lemma env_rel_ext bvs σ s ρ κ rho rho' :
    env_rel bvs σ s ρ κ rho -> (forall y, M.get y rho' = M.get y rho) -> env_rel bvs σ s ρ κ rho'.
  Proof. intros H Hag. eapply env_rel_agree; eauto. lia. Qed.

  Lemma env_rel_enum bvs σ s ρ κ rho x bt :
    env_rel bvs σ s ρ κ rho -> env_rel bvs (with_enum σ x bt) s ρ κ rho.
  Proof. intros H. destruct bt; simpl; auto. destruct H; constructor; auto. Qed.

  Lemma env_rel_enum' bvs σ s ρ κ rho en :
    env_rel bvs σ s ρ κ rho ->
    env_rel bvs (mk_lenv (l_vars σ) (l_jps σ) (l_known σ) en (l_pending σ)) s ρ κ rho.
  Proof. intros H. destruct H; constructor; auto. Qed.

  Lemma env_rel_known bvs σ s ρ κ rho x c :
    env_rel bvs σ s ρ κ rho -> env_rel bvs (with_known σ x c) s ρ ((x, c) :: κ) rho.
  Proof. intros H. destruct H; constructor; simpl; subst; auto. Qed.

  Lemma V_not_jp v v' : V v v' -> not_jp v = true.
  Proof. intros H; destruct H; reflexivity. Qed.

  (** Extension by a fresh variable. *)
  Lemma env_rel_set bvs σ s ρ κ rho x x' w w' s1 :
    env_rel bvs σ s ρ κ rho -> (s <= x')%positive -> (x' < s1)%positive ->
    V w w' ->
    env_rel bvs (with_var σ x x') s1 ((x, w) :: ρ) κ (M.set x' w' rho).
  Proof.
    intros H Hs Hs1 Hw. destruct H as [σ s ρ κ rho Hp Hk Hv Hj Hg].
    constructor; simpl; auto.
    - intros y y' Hy. simpl in Hy. destruct (N.eqb y x) eqn:Eyx.
      + inversion Hy; subst. split; [lia |]. intros w0 Hf _. simpl in Hf. rewrite ?Eyx in Hf.
        inversion Hf; subst. exists w'. rewrite M.gss. auto.
      + destruct (Hv y y' Hy) as [Hlt Hw']. split; [lia |]. intros w0 Hf Hnj.
        simpl in Hf. rewrite ?Eyx in Hf. destruct (Hw' w0 Hf Hnj) as (w1 & ? & ?).
        exists w1. rewrite M.gso by lia. auto.
    - intros j j' m Hjm. destruct (Hj j j' m Hjm) as [Hlt Hjp]. split; [lia |].
      intros ρ' κ' pps body Hf. simpl in Hf. destruct (N.eqb j x) eqn:Ejx.
      + inversion Hf; subst. inversion Hw.
      + destruct (Hjp _ _ _ _ Hf) as (Hl & Hr & σ' & s2 & ps' & s3 & b & rho'' & H1 & H2 & H3 & H4).
        split; auto. split; auto. exists σ', s2, ps', s3, b, rho''.
        split; [exact H1 | split; [exact H2 | split; [rewrite M.gso by lia; auto | exact H4]]].
    - eapply globals_in_agree; eauto; [lia |]. intros y Hy. rewrite M.gso by lia. auto.
  Qed.

  (** Binding a variable to a target variable that already holds a related
      value. *)
  Lemma env_rel_alias bvs σ s ρ κ rho xb x w w' :
    env_rel bvs σ s ρ κ rho -> (x < s)%positive -> M.get x rho = Some w' -> V w w' ->
    env_rel bvs (with_var σ xb x) s ((xb, w) :: ρ) κ rho.
  Proof.
    intros H Hx Hg Hw. destruct H as [σ s ρ κ rho Hp Hk Hv Hj Hgl].
    constructor; simpl; auto.
    - intros y y' Hy. simpl in Hy. destruct (N.eqb y xb) eqn:Eyx.
      + inversion Hy; subst. split; [lia |]. intros w0 Hf _. simpl in Hf. rewrite ?Eyx in Hf.
        inversion Hf; subst. exists w'. auto.
      + destruct (Hv y y' Hy) as [Hlt Hw']. split; [lia |]. intros w0 Hf Hnj.
        simpl in Hf. rewrite ?Eyx in Hf. exact (Hw' w0 Hf Hnj).
    - intros j j' m Hjm. destruct (Hj j j' m Hjm) as [Hlt Hjp]. split; [lia |].
      intros ρ' κ' pps body Hf. simpl in Hf. destruct (N.eqb j xb) eqn:Ejx.
      + inversion Hf; subst. inversion Hw.
      + exact (Hjp _ _ _ _ Hf).
  Qed.
End EnvLemmas.

(** ** The simulation, construct by construct *)

Ltac destruct_pairs a :=
  match type of a with
  | prod _ _ =>
    let a1 := fresh "a" in let a2 := fresh "a" in
    destruct a as [a1 a2]; destruct_pairs a1; destruct_pairs a2
  | _ => idtac
  end.

Ltac inj_eqs :=
  repeat match goal with
  | |- ?a = ?b -> _ =>
    let E := fresh "Eq" in intros E; first [is_var b; subst b | is_var a; subst a | idtac]
  end.

Ltac tm_step :=
  match goal with
  | H : tbind ?m ?f ?s = inr _ |- _ =>
    let E := fresh "E" in let a := fresh "a" in let s1 := fresh "s" in
    unfold tbind at 1 in H; destruct (m s) as [? | [a s1]] eqn:E; [discriminate H |];
    destruct_pairs a; cbv beta iota in H
  | H : tret _ _ = inr _ |- _ => unfold tret in H; injection H; clear H; inj_eqs
  | H : inr _ = inr _ |- _ => injection H; clear H; inj_eqs
  | H : fresh _ = inr _ |- _ => unfold fresh in H; injection H; clear H; inj_eqs
  | H : tfail _ _ = inr _ |- _ => discriminate H
  | H : opt_to_tm _ ?o _ = inr _ |- _ =>
    let Eo := fresh "Eo" in destruct o eqn:Eo; cbn in H; [injection H; clear H; inj_eqs | discriminate H]
  | H : get_var _ _ _ = inr _ |- _ => unfold get_var in H
  | H : (match ?x with _ => _ end) _ = inr _ |- _ =>
    let Em := fresh "Em" in destruct x eqn:Em; cbv beta iota in H
  end.

Ltac tm_inv := repeat tm_step.

Ltac res_inv H :=
  repeat match type of H with
  | res_bind ?m ?f = Ok _ =>
    let E := fresh "E" in
    unfold res_bind at 1 in H; destruct m eqn:E; [| discriminate H | discriminate H]; cbv beta in H
  end.

Lemma get_list_length {A} xs (rho : M.t A) vs : get_list xs rho = Some vs -> length xs = length vs.
Proof.
  revert vs. induction xs as [| x xs IH]; intros vs H; simpl in H.
  - inversion H; reflexivity.
  - destruct (M.get x rho); [| discriminate]. destruct (get_list xs rho) eqn:E; [| discriminate].
    inversion H; subst. simpl. f_equal. auto.
Qed.

Lemma set_lists_length {A} xs (vs : list A) rho :
  length xs = length vs -> exists rho', set_lists xs vs rho = Some rho'.
Proof.
  revert vs. induction xs as [| x xs IH]; intros [| v vs] H; simpl in *; try discriminate; eauto.
  destruct (IH vs) as [rho' E]; [lia |]. rewrite E. eauto.
Qed.

Lemma Forall2_length' {A B} (R : A -> B -> Prop) l1 l2 : Forall2 R l1 l2 -> length l1 = length l2.
Proof. induction 1; simpl; auto. Qed.

Lemma flush_nil G σ s : l_pending σ = [] -> flush G σ s = inr ((hole, σ), s).
Proof.
  intros H. unfold flush. rewrite H. cbn. destruct σ; simpl in *; subst; reflexivity.
Qed.

Lemma set_lists_set_comm {A} xs vs (rho : M.t A) x v rho1 :
  ~ In x xs -> set_lists xs vs rho = Some rho1 ->
  exists rho2, set_lists xs vs (M.set x v rho) = Some rho2 /\
               forall y, M.get y rho2 = M.get y (M.set x v rho1).
Proof.
  revert vs rho1. induction xs as [| a xs IH]; intros [| w vs] rho1 Hn H; simpl in H; try discriminate.
  - inversion H; subst. eexists; split; [reflexivity | auto].
  - destruct (set_lists xs vs rho) as [r |] eqn:E; [| discriminate]. inversion H; subst; clear H.
    destruct (IH vs r) as (r2 & E2 & Hg); auto. { intros Hin; apply Hn; right; auto. }
    simpl. rewrite E2. eexists; split; [reflexivity |]. intros y.
    assert (a <> x) by (intros ->; apply Hn; left; auto).
    destruct (Pos.eq_dec y a) as [-> | Hya].
    + rewrite M.gss, M.gso by auto. rewrite M.gss. reflexivity.
    + rewrite M.gso by auto. rewrite Hg. destruct (Pos.eq_dec y x) as [-> | Hyx].
      * rewrite !M.gss. reflexivity.
      * rewrite !M.gso by auto. reflexivity.
Qed.

Lemma env_rel_bind_params cd G B vof bvs pps : forall σ s ρ κ rho ps' s1 vs ws rho_b,
  env_rel cd G B vof bvs σ s ρ κ rho ->
  tmap (fun _ => fresh) pps s = inr (ps', s1) ->
  Forall2 (V cd G B) vs ws -> length pps = length vs ->
  set_lists ps' ws rho = Some rho_b ->
  env_rel cd G B vof bvs (jp_lenv σ pps ps') s1 (kbind ρ (param_vars pps) vs) κ rho_b.
Proof.
  induction pps as [| [x bt] pps IH]; intros σ s ρ κ rho ps' s1 vs ws rho_b Henv Htm HF Hl Hset.
  - simpl in Htm. inversion Htm; subst. destruct vs; [| discriminate]. inversion HF; subst.
    simpl in Hset. inversion Hset; subst. exact Henv.
  - simpl in Htm. rewrite tbind_fresh in Htm. cbv beta in Htm. unfold tbind in Htm.
    destruct (tmap (fun _ => fresh) pps (Pos.succ s)) as [e | [ps2 s2]] eqn:E; [discriminate Htm |].
    unfold tret in Htm. inversion Htm; subst; clear Htm.
    destruct vs as [| v vs]; [discriminate |]. inversion HF as [| ? w ? ws' HV HF']; subst.
    simpl in Hset. destruct (set_lists ps2 ws' rho) as [rho2 |] eqn:Es; [| discriminate].
    inversion Hset; subst; clear Hset.
    destruct (tmap_fresh_range _ _ _ _ E) as (Hlen & Hle & Hr & Hnd).
    assert (Hni : ~ In s ps2).
    { intros Hin. rewrite Forall_forall in Hr. apply Hr in Hin. lia. }
    destruct (set_lists_set_comm ps2 ws' rho s w rho2 Hni Es) as (rho3 & E3 & Hg3).
    assert (H1 : env_rel cd G B vof bvs (with_enum (with_var σ x s) x bt) (Pos.succ s) ((x, v) :: ρ) κ (M.set s w rho)).
    { apply env_rel_enum. eapply env_rel_set; eauto; lia. }
    simpl in Hl.
    specialize (IH _ _ _ _ _ _ _ _ _ _ H1 E HF' ltac:(lia) E3).
    unfold jp_lenv in *. simpl.
    replace (kbind ρ (x :: param_vars pps) (v :: vs)) with (kbind ((x, v) :: ρ) (param_vars pps) vs).
    + eapply env_rel_ext; [exact IH |]. intros y. rewrite Hg3. reflexivity.
    + unfold kbind. simpl. rewrite <- app_assoc. reflexivity.
Qed.

Section SimLemmas.
  Variables (p : program) (fuel0 : nat) (G : genv) (B : fundefs).
  Hypothesis Hcd : g_cd G = cd p.
  Notation V := (V (cd p) G B).
  Notation env_rel := (env_rel (cd p) G B (value_of p fuel0)).
  Notation bstep := (bstep_e (pr p) (cenv p)).

  Lemma tr_args_sim bvs σ s args ys C s' ρ κ rho vs :
    tr_args σ args s = inr ((ys, C), s') ->
    env_rel bvs σ s ρ κ rho ->
    kargs ρ args = Ok vs ->
    exists rho' ws, (s <= s')%positive /\
      (forall y, (y < s)%positive -> M.get y rho' = M.get y rho) /\
      env_rel bvs σ s' ρ κ rho' /\
      get_list ys rho' = Some ws /\ Forall2 V vs ws /\
      (forall e v k, bstep rho' e v k -> bstep rho (C e) v k).
  Proof.
    revert s ys C s' rho vs. induction args as [| a args IH]; intros s ys C s' rho vs Htr Henv Hk.
    - simpl in Htr, Hk. inversion Htr; inversion Hk; subst.
      exists rho, []. split; [lia |]. split; [auto |]. split; [exact Henv |].
      split; [reflexivity |]. split; [constructor | auto].
    - simpl in Htr. tm_inv. simpl in Hk. res_inv Hk. inversion Hk; subst; clear Hk.
      match goal with E : tr_arg _ _ _ = _ |- _ => rename E into Etr1 end.
      match goal with E : tr_args _ _ _ = _ |- _ => rename E into Etr2 end.
      match goal with E : karg _ _ = Ok _ |- _ => rename E into Ekarg end.
      destruct a as [x |].
      + simpl in Etr1. unfold get_var, opt_to_tm in Etr1.
        destruct (lookupN (l_vars σ) x) as [x' |] eqn:Ex; [| discriminate].
        cbn in Etr1. inversion Etr1; subst; clear Etr1.
        simpl in Ekarg. unfold kvar in Ekarg.
        destruct (kfind ρ x) as [w |] eqn:Ef; [| discriminate].
        destruct (not_jp w) eqn:Enj; [| discriminate]. inversion Ekarg; subst; clear Ekarg.
        destruct (env_rel_inv _ _ _ _ _ _ _ _ _ _ Henv) as (_ & _ & Hv & _ & _).
        destruct (Hv x _ Ex) as [Hlt Hw]. destruct (Hw _ Ef Enj) as (w' & Hg & HV).
        edestruct IH as (rho' & ws & Hle & Hag & Henv2 & Hgl & HF & Hst); [exact Etr2 | exact Henv | reflexivity |].
        exists rho', (w' :: ws). split; [lia |]. split; [auto |]. split; [exact Henv2 |].
        split; [simpl; rewrite Hag by auto; rewrite Hg, Hgl; reflexivity |]. split; [constructor; auto | auto].
      + unfold tr_arg, box_var in Etr1. rewrite tbind_fresh in Etr1. cbn in Etr1.
        injection Etr1 as Ea1 Ea2 Es0; subst a1 a2 s0.
        simpl in Ekarg. inversion Ekarg; subst; clear Ekarg.
        set (rho1 := M.set s (Vconstr box_tag []) rho).
        assert (Henv1 : env_rel bvs σ (Pos.succ s) ρ κ rho1).
        { eapply env_rel_agree; eauto; [lia |]. intros y Hy. unfold rho1. rewrite M.gso by lia. auto. }
        edestruct IH as (rho' & ws & Hle & Hag & Henv2 & Hgl & HF & Hst); [exact Etr2 | exact Henv1 | reflexivity |].
        exists rho', (Vconstr box_tag [] :: ws). split; [lia |].
        split; [intros y Hy; rewrite Hag by lia; unfold rho1; rewrite M.gso by lia; auto |].
        split; [exact Henv2 |].
        split; [simpl; rewrite Hag by lia; unfold rho1; rewrite M.gss, Hgl; reflexivity |].
        split; [constructor; auto; constructor |].
        intros e v k Hb. econstructor; [reflexivity | reflexivity | apply Hst; auto].
  Qed.

  (** Unfold [tr_code] on a construct other than [uset]/[sset]. *)
  Ltac tr_code_unfold Htr Hp :=
    simpl in Htr; unfold tbind at 1 in Htr; rewrite flush_nil in Htr by exact Hp; cbv beta iota in Htr.

  (** [ret] *)
  Lemma sim_ret n x : sim_code_at p fuel0 G B (S n) (CRet x).
  Proof.
    intros bvs σ s e s' ρ κ rho v _ Htr Henv Hev.
    destruct (env_rel_inv _ _ _ _ _ _ _ _ _ _ Henv) as (Hp & _ & Hv & _ & _).
    tr_code_unfold Htr Hp. unfold get_var, opt_to_tm in Htr.
    destruct (lookupN (l_vars σ) x) as [x' |] eqn:Ex; [| discriminate].
    cbn in Htr. inversion Htr; subst; clear Htr.
    simpl in Hev. unfold kvar in Hev.
    destruct (kfind ρ x) as [w |] eqn:Ef; [| discriminate].
    destruct (not_jp w) eqn:Enj; [| discriminate]. inversion Hev; subst; clear Hev.
    destruct (Hv x x' Ex) as [_ Hw]. destruct (Hw _ Ef Enj) as (w' & Hg & HV).
    exists w', 0. split; auto. constructor. auto.
  Qed.

  (** [unreach]: the checked interpreter is stuck. *)
  Lemma sim_unreach n : sim_code_at p fuel0 G B (S n) CUnreach.
  Proof. intros bvs σ s e s' ρ κ rho v _ Htr Henv Hev. discriminate. Qed.

  (** [uset]/[sset] outside an allocation: the translation fails. *)
  Lemma sim_uset n x i y k : sim_code_at p fuel0 G B (S n) (CUset x i y k).
  Proof.
    intros bvs σ s e s' ρ κ rho v _ Htr Henv Hev.
    destruct (env_rel_inv _ _ _ _ _ _ _ _ _ _ Henv) as (Hp & _ & _ & _ & _). simpl in Htr.
    unfold is_pending in Htr. rewrite Hp in Htr. discriminate.
  Qed.

  Lemma sim_sset n x m off y t k : sim_code_at p fuel0 G B (S n) (CSset x m off y t k).
  Proof.
    intros bvs σ s e s' ρ κ rho v _ Htr Henv Hev.
    destruct (env_rel_inv _ _ _ _ _ _ _ _ _ _ Henv) as (Hp & _ & _ & _ & _). simpl in Htr.
    unfold is_pending in Htr. rewrite Hp in Htr. discriminate.
  Qed.

  (** Join points *)
  Lemma sim_jp n j ps b k :
    (forall c, sim_code_at p fuel0 G B n c) -> sim_code_at p fuel0 G B (S n) (CJp j ps b k).
  Proof.
    intros IHc bvs σ s e s' ρ κ rho v Hg Htr Henv Hev.
    destruct (env_rel_inv _ _ _ _ _ _ _ _ _ _ Henv) as (Hp & Hk & Hv & Hj & Hgl).
    tr_code_unfold Htr Hp. tm_inv.
    simpl in Hev. simpl in Hg. apply andb_prop in Hg as [Hgb Hgk].
    match goal with
    | Etm : tmap _ ps _ = inr (?ps', ?s1), Eb : tr_code _ _ b ?s1 = inr (?b', ?s2),
      Ek : tr_code _ ?σk k ?s2 = inr (?k', ?s3) |- _ =>
      rename Etm into Etm0; rename Eb into Eb0; rename Ek into Ek0;
      set (F := Fcons s (ft (length ps)) ps' b' Fnil);
      destruct (tmap_fresh_range _ _ _ _ Etm0) as (Hlen & Hle1 & Hr & Hnd);
      pose proof (mono_tr_code _ _ _ _ _ _ Eb0) as Hle2;
      pose proof (mono_tr_code _ _ _ _ _ _ Ek0) as Hle3;
      assert (Henv1 : env_rel bvs σk s2 ((j, KJp ρ κ ps b) :: ρ) κ (def_funs F F rho rho))
    end.
    { simpl. constructor; simpl; auto.
      - intros x x' Hx. destruct (Hv x x' Hx) as [Hlt Hw]. split; [lia |].
        intros w Hf Hnj. destruct (N.eqb x j) eqn:Exj.
        + inversion Hf; subst. discriminate.
        + destruct (Hw w Hf Hnj) as (w' & ? & ?). exists w'. rewrite M.gso by lia. auto.
      - intros j0 j' m Hjm. destruct (N.eqb j0 j) eqn:Ej.
        + inversion Hjm; subst. split; [lia |]. intros ρ' κ' pps body Hf.
          inversion Hf; subst. split; [reflexivity |]. split; [exact Hgb |].
          do 6 eexists. split; [exact Etm0 |]. split; [exact Eb0 |].
          split; [rewrite M.gss; reflexivity |]. exact Henv.
        + destruct (Hj j0 j' m Hjm) as [Hlt Hjp]. split; [lia |].
          intros ρ' κ' pps body Hf. destruct (Hjp _ _ _ _ Hf) as (Hl & Hr' & σ' & t4 & ps2 & t5 & b2 & rho2 & H1 & H2 & H3 & H4).
          split; auto. split; auto. exists σ', t4, ps2, t5, b2, rho2.
          split; [exact H1 | split; [exact H2 | split; [rewrite M.gso by lia; auto | exact H4]]].
      - eapply globals_in_agree; eauto; [lia |]. intros y Hy. rewrite M.gso by lia. auto. }
    destruct (IHc k _ _ _ _ _ _ _ _ _ Hgk Ek0 Henv1 Hev) as (v' & k0 & Hst & HV).
    exists v', k0. split; auto. constructor. exact Hst.
  Qed.

  Lemma sim_jmp n j args :
    (forall c, sim_code_at p fuel0 G B n c) -> sim_code_at p fuel0 G B (S n) (CJmp j args).
  Proof.
    intros IHc bvs σ s e s' ρ κ rho v Hg Htr Henv Hev.
    destruct (env_rel_inv _ _ _ _ _ _ _ _ _ _ Henv) as (Hp & Hk & Hv & Hj & Hgl).
    tr_code_unfold Htr Hp. tm_inv.
    simpl in Hev. res_inv Hev.
    match goal with
    | Eo : lookupN (l_jps σ) j = Some (?j', ?m), Ea : tr_args σ args s = inr (?ys, ?C, ?sa),
      Emm : Nat.eqb (length ?ys) ?m = true, Ek : kargs ρ args = Ok ?vs |- _ =>
      rename Eo into Ejp; rename Ea into Eargs; rename Emm into Elen; rename Ek into Ekargs;
      rename j' into jv; rename m into mm; rename ys into ysv; rename C into Cv; rename vs into vsv
    end.
    apply Nat.eqb_eq in Elen.
    destruct (kfind ρ j) as [[] |] eqn:Ef; try discriminate.
    destruct (Nat.eqb (length ps) (length vsv)) eqn:El; [| discriminate].
    apply Nat.eqb_eq in El.
    destruct (Hj _ _ _ Ejp) as [Hlt Hjp].
    destruct (Hjp _ _ _ _ Ef) as (Hlm & Hgb & σ' & t1 & ps' & t2 & bb & rho' & Etm & Etr & Hget & Henv').
    rename rho' into env0.
    destruct (tr_args_sim _ _ _ _ _ _ _ _ _ _ _ Eargs Henv Ekargs) as (rho_a & ws & Hle & Hag & Henva & Hgla & HF & Hst).
    destruct (tmap_fresh_range _ _ _ _ Etm) as (Hlen & Hle1 & Hr & Hnd).
    pose proof (get_list_length _ _ _ Hgla). pose proof (Forall2_length' _ _ _ HF).
    set (F := Fcons jv (ft mm) ps' bb Fnil).
    destruct (set_lists_length ps' ws (def_funs F F env0 env0)) as [rho_b Hset].
    { transitivity (length ps); [exact Hlen |]. transitivity (length vsv); [exact El | exact H0]. }
    assert (Henvb : env_rel bvs (jp_lenv σ' ps ps') t1 (kbind env (param_vars ps) vsv) known rho_b).
    { eapply env_rel_bind_params; [| exact Etm | exact HF | lia | exact Hset].
      eapply env_rel_agree; [exact Henv' | lia |]. intros y Hy. unfold F. simpl. rewrite M.gso by lia. reflexivity. }
    destruct (IHc _ _ _ _ _ _ _ _ _ _ Hgb Etr Henvb Hev) as (v' & k0 & Hb & HV).
    exists v', (k0 + 1). split; auto.
    apply Hst. econstructor.
    - rewrite Hag by lia. exact Hget.
    - exact Hgla.
    - simpl. destruct (M.elt_eq jv jv); [reflexivity | congruence].
    - exact Hset.
    - exact Hb.
  Qed.

  (** [let]: the context of the translation of the value, then the
      continuation. *)
  Lemma tr_let_pending σ x bt v s C σ' s1 :
    tr_let G σ x bt v s = inr ((C, σ'), s1) -> l_pending σ = [] ->
    (forall ci args, v = VCtor ci args -> ci_usize ci = 0%N /\ ci_ssize ci = 0%N) ->
    l_pending σ' = [].
  Proof.
    intros Htr Hp Hns. unfold tr_let in Htr. cbv zeta in Htr.
    destruct v; tm_inv; simpl; try (destruct bt; simpl; auto; fail); auto.
    all: try (destruct bt; simpl in *; tm_inv; simpl; auto; fail).
    destruct (Hns ci args eq_refl) as [Hu Hs].
    match goal with H : (_ && _)%bool = false |- _ => rewrite Hu, Hs in H; discriminate H end.
  Qed.

  Lemma sim_let_code n x bt v k :
    (forall c, sim_code_at p fuel0 G B n c) -> sim_let_at p fuel0 G B n v ->
    (forall ci args, v = VCtor ci args -> ci_usize ci = 0%N /\ ci_ssize ci = 0%N) ->
    sim_code_at p fuel0 G B (S n) (CLet x bt v k).
  Proof.
    intros IHc IHl Hns bvs σ s e s' ρ κ rho r Hg Htr Henv Hev.
    destruct (env_rel_inv _ _ _ _ _ _ _ _ _ _ Henv) as (Hp & _ & _ & _ & _).
    tr_code_unfold Htr Hp. tm_inv.
    match goal with
    | El : tr_let G σ x bt v s = inr (?C, ?σ1, ?s1), Ek : tr_code _ ?σ1 k ?s1 = inr _ |- _ =>
      rename El into Elet; rename Ek into Ek0; rename C into Cv; rename σ1 into σv; rename s1 into sv
    end.
    simpl in Hev. res_inv Hev.
    match goal with Ew : ceval_let _ _ _ _ _ _ _ = Ok _ |- _ => rename Ew into Ew0 end.
    simpl in Hg. apply andb_prop in Hg as [Hgv Hgk].
    assert (Hp1 : l_pending σv = []) by (eapply tr_let_pending; eauto).
    destruct (IHl bvs σ s x bt Cv σv sv ρ κ rho _ ltac:(simpl; rewrite Hgv; reflexivity) Elet Hp1 Henv Ew0)
      as (rho' & Henv1 & Hctx).
    destruct (IHc k _ _ _ _ _ _ _ _ _ Hgk Ek0 Henv1 Hev) as (v' & k0 & Hst & HV).
    destruct (Hctx _ _ _ Hst) as [k1 Hst1]. exists v', k1. auto.
  Qed.

  (** Literals *)
  Ltac env_set_tac Henv :=
    eapply env_rel_set; [first [exact Henv | apply env_rel_enum; exact Henv | apply env_rel_enum'; exact Henv] | lia | lia | ].

  Lemma sim_let_lit n v m :
    (v = VLitNat m \/ v = VLitU8 m \/ v = VLitU16 m \/ v = VLitU32 m \/ v = VLitU64 m \/ v = VLitUSize m) ->
    sim_let_at p fuel0 G B (S n) v.
  Proof.
    intros Hv bvs σ s x bt C σ' s1 ρ κ rho w _ Htr _ Henv Hev.
    assert (Hev' : klit bt m = Ok w) by (destruct Hv as [-> | [-> | [-> | [-> | [-> | ->]]]]]; exact Hev).
    assert (Hkn : known_after x v κ = κ) by (destruct Hv as [-> | [-> | [-> | [-> | [-> | ->]]]]]; reflexivity).
    rewrite Hkn. clear Hev Hkn.
    destruct Hv as [-> | [-> | [-> | [-> | [-> | ->]]]]];
      unfold tr_let in Htr; cbv zeta in Htr;
      (destruct bt as [t | ind t]; simpl in Hev';
       [ destruct (N.ltb m (2 ^ 63)) eqn:Em; [| discriminate];
         unfold small in Hev'; rewrite Em in Hev'; injection Hev' as <-;
         tm_inv; exists (M.set s (num_val m) rho); split;
         [ env_set_tac Henv; apply V_num; exact Em
         | intros e v' k Hb; exists k; eapply BStep_prim_val; [reflexivity | exact Hb] ]
       | injection Hev' as <-; unfold enum_tag in Htr; tm_inv;
         match goal with Eo : lookupN _ m = Some ?t |- _ =>
           exists (M.set s (Vconstr t []) rho) end; split;
           [ env_set_tac Henv; eapply V_enum; [rewrite <- Hcd; eassumption | eassumption]
           | intros e v' k Hb; exists k; eapply BStep_constr; [reflexivity | reflexivity | exact Hb] ] ]).
  Qed.

  (** The list of the code points of a string literal ([str_build]). *)
  Lemma str_build_sem tn tc l : forall tl C s r C' s' acc rho rhoC,
    str_build tc l tl C s = inr ((r, C'), s') ->
    (forall e v k, bstep rhoC e v k -> exists k', bstep rho (C e) v k') ->
    M.get tl rhoC = Some (str_val tn tc acc) -> (tl < s)%positive ->
    Forall (fun c => (c < 2 ^ 63)%N) l ->
    exists rhoC', (forall e v k, bstep rhoC' e v k -> exists k', bstep rho (C' e) v k') /\
      M.get r rhoC' = Some (str_val tn tc (rev l ++ acc)) /\
      (forall y, (y < s)%positive -> M.get y rhoC' = M.get y rhoC) /\
      (tl <= r)%positive /\ (r < s')%positive.
  Proof.
    induction l as [| c l IH]; intros tl C s r C' s' acc rho rhoC Hb Hctx Htl Hlt HF; simpl in Hb.
    - unfold tret in Hb. injection Hb as <- <- <-.
      exists rhoC. split; [exact Hctx |]. split; [exact Htl |]. split; [auto | lia].
    - unfold tbind, fresh in Hb.
      inversion HF as [| ? ? Hc HF']; subst.
      destruct (IH (Pos.succ s) _ _ _ _ _ (c :: acc) rho
                   (M.set (Pos.succ s) (Vconstr tc [num_val c; str_val tn tc acc]) (M.set s (num_val c) rhoC)) Hb)
        as (rhoC' & H1 & H2 & H3 & H4 & H5).
      + intros e v k Hst. apply Hctx with (k := k).
        eapply BStep_prim_val; [reflexivity |].
        eapply BStep_constr; [| reflexivity | exact Hst].
        cbn [get_list]. rewrite M.gss. rewrite M.gso by lia. rewrite Htl. reflexivity.
      + rewrite M.gss. reflexivity.
      + lia.
      + exact HF'.
      + exists rhoC'. split; [exact H1 |]. split.
        * rewrite H2. cbn [rev]. rewrite <- app_assoc. reflexivity.
        * split; [| lia]. intros y Hy. rewrite H3 by lia. rewrite !M.gso by lia. reflexivity.
  Qed.

  Lemma sim_let_str n str : sim_let_at p fuel0 G B (S n) (VLitStr str).
  Proof.
    intros bvs σ s x bt C σ' s1 ρ κ rho w _ Htr _ Henv Hev.
    simpl in Hev. destruct (forallb _ (code_points str)) eqn:Hcp; [| discriminate Hev].
    injection Hev as <-.
    unfold tr_let in Htr. cbv zeta in Htr.
    unfold tbind, get_ctor, opt_to_tm, tret, fresh in Htr.
    destruct (lookup (cd_ctors (g_cd G)) str_nil) as [cn |] eqn:Hn; [| discriminate Htr].
    destruct (lookup (cd_ctors (g_cd G)) str_cons) as [cc |] eqn:Hc; [| discriminate Htr].
    destruct (str_build (c_tag cc) (rev (code_points str)) s (fun e => Econstr s (c_tag cn) [] e) (Pos.succ s))
      as [err | [[r C0] s2]] eqn:Hb; [discriminate Htr |].
    injection Htr as <- <- <-.
    assert (HF : Forall (fun c => (c < 2 ^ 63)%N) (rev (code_points str))).
    { apply Forall_rev. apply Forall_forall. intros c Hin. rewrite forallb_forall in Hcp.
      apply N.ltb_lt. exact (Hcp c Hin). }
    destruct (str_build_sem (c_tag cn) (c_tag cc) _ s _ (Pos.succ s) r C0 s2 [] rho
                (M.set s (Vconstr (c_tag cn) []) rho) Hb) as (rhoC' & H1 & H2 & H3 & H4 & H5).
    - intros e v k Hst. exists k. eapply BStep_constr; [reflexivity | reflexivity | exact Hst].
    - rewrite M.gss. reflexivity.
    - lia.
    - exact HF.
    - rewrite rev_involutive, app_nil_r in H2.
      assert (H0 : env_rel bvs (with_enum σ x bt) s ρ κ rho)
        by (first [exact Henv | apply env_rel_enum; exact Henv | apply env_rel_enum'; exact Henv]).
      assert (H6 : env_rel bvs (with_enum σ x bt) r ρ κ rhoC').
      { eapply env_rel_agree; [exact H0 | lia |]. intros y Hy. rewrite H3 by lia. rewrite M.gso by lia. reflexivity. }
      exists rhoC'. split.
      + eapply env_rel_ext.
        * eapply env_rel_set; [exact H6 | lia | exact H5 |].
          rewrite Hcd in Hn, Hc. eapply V_str; eassumption.
        * intros y. destruct (Pos.eq_dec y r) as [-> | Hy]; [rewrite M.gss; exact H2 |].
          rewrite M.gso by exact Hy. reflexivity.
      + exact H1.
  Qed.

  Lemma sim_let_erased n : sim_let_at p fuel0 G B (S n) VErased.
  Proof.
    intros bvs σ s x bt C σ' s1 ρ κ rho w _ Htr _ Henv Hev.
    unfold tr_let in Htr. cbv zeta in Htr. tm_inv. simpl in Hev. injection Hev as <-.
    exists (M.set s (Vconstr box_tag []) rho). split.
    - simpl. env_set_tac Henv. constructor.
    - intros e v' k Hb. exists k. eapply BStep_constr; [reflexivity | reflexivity | exact Hb].
  Qed.

  Lemma get_list_nth (ys : list var) (rho : M.t val) ws i y :
    get_list ys rho = Some ws -> nth_error ys i = Some y ->
    exists w, nth_error ws i = Some w /\ M.get y rho = Some w.
  Proof.
    revert ws i. induction ys as [| y0 ys IH]; intros ws i Hg Hn; [destruct i; discriminate |].
    simpl in Hg. destruct (M.get y0 rho) as [w0 |] eqn:E0; [| discriminate].
    destruct (get_list ys rho) as [ws0 |] eqn:E1; [| discriminate]. inversion Hg; subst.
    destruct i; simpl in Hn.
    - inversion Hn; subst. exists w0. auto.
    - destruct (IH ws0 i eq_refl Hn) as (w & ? & ?). exists w. auto.
  Qed.

  Lemma Forall2_nth_r {A C} (R : A -> C -> Prop) l1 l2 i b :
    Forall2 R l1 l2 -> nth_error l2 i = Some b -> exists a, nth_error l1 i = Some a /\ R a b.
  Proof.
    intros H. revert i. induction H; intros [| i] Hn; simpl in Hn; try discriminate.
    - inversion Hn; subst. eexists; split; [reflexivity | auto].
    - apply IHForall2. auto.
  Qed.

  Lemma tmap_fields_sim lay ys ws vs (rho : M.t val) s fields s' base :
    tmap (fun f => match f with
                   | FObject i _ => opt_to_tm "object field" (nth_error ys (N.to_nat i))
                   | _ => tfail "scalar field of a constructor without scalars"
                   end) lay s = inr (fields, s') ->
    get_list ys rho = Some ws -> Forall2 V vs ws ->
    exists fvs, get_list fields rho = Some fvs /\ Vfields (cd p) G B vs [] base lay fvs.
  Proof.
    revert s fields. induction lay as [| f lay IH]; intros s fields Htm Hg HF.
    - simpl in Htm. inversion Htm; subst. exists []. split; [reflexivity | constructor].
    - simpl in Htm. tm_inv.
      all: try (match goal with H : tfail _ _ = inr _ |- _ => discriminate H end).

      all: match goal with Eo : nth_error _ _ = Some ?y |- _ =>
        destruct (get_list_nth _ _ _ _ _ Hg Eo) as (w & Hw & Hy) end.
      all: destruct (Forall2_nth_r _ _ _ _ _ HF Hw) as (o & Ho & HV).
      all: match goal with Et : tmap _ _ _ = inr _ |- _ => destruct (IH _ _ Et Hg HF) as (fvs & Hgl & Hvf) end.
      all: exists (w :: fvs); split; [simpl; rewrite Hy, Hgl; reflexivity | eapply VF_obj; [exact Ho | exact HV | exact Hvf]].
  Qed.

  (** Constructors without scalar fields *)
  Lemma sim_let_ctor n ci args :
    ci_usize ci = 0%N -> ci_ssize ci = 0%N ->
    sim_let_at p fuel0 G B (S n) (VCtor ci args).
  Proof.
    intros Hu Hs bvs σ s x bt C σ' s1 ρ κ rho w _ Htr _ Henv Hev.
    unfold tr_let in Htr. cbv zeta in Htr. unfold get_ctor in Htr.
    tm_inv.
    all: try (match goal with Em : (_ && _)%bool = false |- _ => rewrite Hu, Hs in Em; discriminate Em end).
    all: simpl in Hev; res_inv Hev.
    all: match goal with Hev : (if ?b then _ else _) = Ok _ |- _ =>
           destruct b; [injection Hev as <- | discriminate Hev] end.
    all: match goal with Ea : tr_args _ _ _ = inr (?ys, ?C0, ?sa), Ek : kargs _ _ = Ok ?vs |- _ =>
           destruct (tr_args_sim _ _ _ _ _ _ _ _ _ _ _ Ea Henv Ek) as (rho_a & ws & Hle & Hag & Henva & Hgla & HF & Hst);
           rename sa into sx
         end.
    all: match goal with Eo : lookup (cd_ctors (g_cd G)) _ = Some ?c |- _ =>
           rewrite Hcd in Eo; rename Eo into Ec; rename c into cc end.
    1:{ exists (M.set sx (Vconstr (c_tag cc) []) rho_a). split.
        - cbn [known_after]. apply env_rel_known. env_set_tac Henva. eapply V_ctor. exact Ec. rewrite Em0. constructor.
        - intros e v' k Hb; exists k; apply Hst; eapply BStep_constr; [reflexivity | reflexivity | exact Hb]. }
    match goal with Em : c_layout cc = _ :: _, Et : tmap _ _ _ = inr (?fields, _) |- _ =>
      rewrite <- Em in Et;
      destruct (tmap_fields_sim _ _ _ _ rho_a _ _ _ (c_size cc + c_usize cc) Et Hgla HF) as (fvs & Hfv & Hvf);
      match type of Et with tmap ?fn ?l ?st = inr (_, ?s0) =>
        assert (Hm : (st <= s0)%positive)
          by (refine (mono_tmap fn l _ _ _ _ Et); intros []; first [apply mono_opt | apply mono_tfail])
      end
    end.
    exists (M.set sx (Vconstr (c_tag cc) fvs) rho_a). split.
    - cbn [known_after]. apply env_rel_known. env_set_tac Henva. eapply V_ctor; [exact Ec | exact Hvf].
    - intros e v' k Hb; exists k; apply Hst; eapply BStep_constr; [exact Hfv | reflexivity | exact Hb].
  Qed.


  (** Calls of functions of the block *)
  Lemma pr_get_c o :
    (forall fT tT, M.get (pop o) (lp_prims fT tT) = Some (prim_impl fT tT o)) ->
    M.get (pop o) (pr p) = Some (prim_impl (fst (cd_bool_tags (cd p))) (snd (cd_bool_tags (cd p))) o).
  Proof. intros H. unfold pr, prims_of. destruct (cd_bool_tags (cd p)) as [fT tT]. apply H. Qed.

  Ltac getset' := repeat (rewrite M.gss || rewrite M.gso by lia).

  Ltac getargs :=
    cbn [get_list]; getset';
    repeat match goal with H : ?l = Some _ |- context [?l] => rewrite H end.

  Ltac pstep o :=
    eapply BStep_prim;
      [ getargs; reflexivity
      | apply (pr_get_c o (fun _ _ => eq_refl))
      | reflexivity | reflexivity | ].

  (** The code of an inlined builtin computes [inline_sem]; it binds fresh
      variables above [x'] and then [x']. *)
  Lemma inline_ctx_sem k a b x' s0 C' s2 rho ws v :
    inline_ctx k a b x' s0 = inr (C', s2) -> (x' < s0)%positive ->
    (a < x')%positive -> (b < x')%positive ->
    get_list [a; b] rho = Some ws -> inline_sem (pr p) k ws = Some v ->
    exists rho_m, (s0 <= s2)%positive /\ (forall y, (y < s0)%positive -> M.get y rho_m = M.get y rho) /\
      forall e v' c, bstep (M.set x' v rho_m) e v' c -> bstep rho (C' e) v' c.
  Proof.
    intros Hk Hx Ha Hb Hg Hs. destruct k as [o | o w |].
    - unfold inline_ctx, tret in Hk. injection Hk as <- <-.
      exists rho. split; [lia |]. split; [auto |].
      intros e v' c He. cbn [inline_sem] in Hs.
      destruct (M.get (pop o) (pr p)) as [fo |] eqn:Eo; [| discriminate Hs].
      eapply BStep_prim; [exact Hg | exact Eo | exact Hs | reflexivity | exact He].
    - unfold inline_ctx in Hk. repeat rewrite tbind_fresh in Hk. unfold tret in Hk. injection Hk as <- <-.
      cbn [inline_sem] in Hs.
      destruct (M.get (pop o) (pr p)) as [fo |] eqn:Eo; [| discriminate Hs].
      destruct (fo ws) as [t |] eqn:Ef; [| discriminate Hs].
      destruct (as_int t) as [ti |] eqn:Ei; [| discriminate Hs].
      injection Hs as <-. apply as_int_inv in Ei. subst t.
      eexists. split; [lia |]. split.
      2: { intros e v' c He.
           eapply BStep_prim; [exact Hg | exact Eo | exact Ef | reflexivity |].
           eapply BStep_prim_val; [reflexivity |].
           eapply BStep_prim; [getargs; reflexivity
                              | apply (pr_get_c "land" (fun _ _ => eq_refl)) | reflexivity | reflexivity | exact He]. }
      intros y Hy. getset'. reflexivity.
    - unfold inline_ctx in Hk. repeat rewrite tbind_fresh in Hk. unfold tret in Hk. injection Hk as <- <-.
      cbn [get_list] in Hg. destruct (M.get a rho) as [wa |] eqn:Ea; [| discriminate].
      destruct (M.get b rho) as [wb |] eqn:Eb; [| discriminate]. injection Hg as <-.
      cbn [inline_sem] in Hs. destruct (as_int wa) as [ia |] eqn:Ia; [| discriminate].
      destruct (as_int wb) as [ib |] eqn:Ib; [| discriminate]. injection Hs as <-.
      apply as_int_inv in Ia, Ib. subst wa wb.
      eexists. split; [lia |]. split.
      2: { intros e v' c He.
           do 3 (eapply BStep_prim_val; [reflexivity |]).
           pstep "lsr". pstep "lsr". pstep "mod". pstep "mod". pstep "sub". pstep "mul".
           pstep "sub". pstep "sub". pstep "lsr". pstep "sub". pstep "sub".
           eapply BStep_prim; [getargs; reflexivity
                              | apply (pr_get_c "mul" (fun _ _ => eq_refl)) | reflexivity | reflexivity | exact He]. }
      intros y Hy. getset'. reflexivity.
  Qed.

  Lemma sim_let_fap n f args :
    inline_spec p G B ->
    (forall g, sim_call_at p G B n g) ->
    (forall x, lookup (g_globals G) f <> Some (GVal x)) ->
    sim_let_at p fuel0 G B (S n) (VFap f args).
  Proof.
    intros Hinl IHcall Hnv bvs σ s x bt C σ' s1 ρ κ rho w _ Htr _ Henv Hev.
    unfold tr_let in Htr. cbv zeta in Htr. tm_inv.
    all: try (exfalso; eapply Hnv; reflexivity).
    all: simpl in Hev; res_inv Hev.
    all: match goal with Ea : tr_args _ _ _ = inr _, Ek : kargs _ _ = Ok _ |- _ =>
      destruct (tr_args_sim _ _ _ _ _ _ _ _ _ _ _ Ea Henv Ek) as (rho_a & ws & Hle & Hag & Henva & Hgla & HF & Hst)
    end.
    all: match goal with Eq : Nat.eqb _ _ = true |- _ => apply Nat.eqb_eq in Eq end.
    2: {
    match goal with
      | Eg : lookup (g_globals G) f = Some (GFun ?fv ?ar ?w0), Eq : length ?ys = ?ar, Ek : kargs _ _ = Ok ?vs |- _ =>
        assert (Hlen : length vs = ar)
          by (rewrite (Forall2_length' _ _ _ HF); rewrite <- (get_list_length _ _ _ Hgla); exact Eq);
        destruct (IHcall f fv ar w0 vs ws _ Eg HF Hlen Hev) as (xs & body & rho'' & r' & k & Hfd & Hset & Hb & HV);
        destruct (env_rel_inv _ _ _ _ _ _ _ _ _ _ Henva) as (_ & _ & _ & _ & Hgl);
        destruct (Hgl f _ Eg) as (_ & _ & Hfv & _)
      end.
      match goal with Ea : tr_args _ _ _ = inr (_, _, ?sa) |- _ => rename sa into sx end.
      exists (M.set sx r' rho_a). split.
      - cbn [known_after]. env_set_tac Henva. exact HV.
      - intros e v' k' Hb'. exists (k + k' + 1). apply Hst.
        eapply BStep_letapp; [exact Hfv | exact Hgla | exact Hfd | exact Hset | exact Hb | exact Hb'].
    }
    (* a builtin of [inline_ops]: its primitive operations *)
    repeat match goal with H : ?q = (_, _) |- _ => is_var q; subst q end.
    match goal with Ein : inline_args _ _ ?ys = Some _ |- _ =>
      unfold inline_args in Ein; destruct (has_bool (g_cd G)) eqn:Hhb; [| discriminate Ein];
      destruct (inline_op f) as [k0 |] eqn:Eo; [| discriminate Ein];
      destruct ys as [| ya [| yb [|]]]; try discriminate Ein; injection Ein as <- <- <-
    end.
    match goal with Ea : tr_args _ _ _ = inr (_, _, ?sa) |- _ => rename sa into sx end.
    pose proof (inline_op_ip p f _ Eo) as Hip.
    destruct n as [| n]; [cbn [ccall] in Hev; discriminate Hev |].
    cbn [ccall] in Hev. rewrite Hip in Hev.
    destruct (kprim f) as [[ar' gk] |] eqn:Ek; [| discriminate Hev].
    match type of Hev with context [Nat.eqb ar' ?l] =>
      destruct (Nat.eqb ar' l) eqn:Ear; [| discriminate Hev] end.
    apply Nat.eqb_eq in Ear. subst ar'.
    unfold of_option in Hev.
    match type of Hev with context [gk ?l] => destruct (gk l) as [r |] eqn:Eg; [| discriminate Hev] end.
    injection Hev as <-.
    rewrite Hcd in Hhb.
    destruct (Hinl _ _ _ _ _ _ (has_bool_ok _ Hhb) Eo Ek HF Eg) as (v & Hsem & HV).
    assert (Hlt : Forall (fun y => (y < sx)%positive) [ya; yb]).
    { match goal with Ea : tr_args _ _ _ = inr _ |- _ => eapply tr_args_lt; [exact Ea |] end.
      destruct (env_rel_inv _ _ _ _ _ _ _ _ _ _ Henv) as (_ & _ & Hv & _ & _).
      intros y y' Hy. apply (Hv y y' Hy). }
    inversion Hlt as [| ? ? Ha1 Hlt']; subst. inversion Hlt' as [| ? ? Hb1 _]; subst.
    match goal with Ec : inline_ctx _ _ _ _ _ = inr _ |- _ =>
      destruct (inline_ctx_sem _ _ _ _ _ _ _ _ _ _ Ec ltac:(lia) Ha1 Hb1 Hgla Hsem) as (rho_m & Hs2 & Hagm & Hrun)
    end.
    exists (M.set sx v rho_m). split.
    - cbn [known_after].
      assert (Henvm : env_rel bvs σ sx ρ κ rho_m)
        by (eapply env_rel_agree; [exact Henva | lia | intros y Hy; apply Hagm; lia]).
      env_set_tac Henvm. exact HV.
    - intros e v' k' Hb'. exists k'. cbv beta. apply Hst. apply Hrun. exact Hb'.
  Qed.

  (** The environment of the body of a function of the block, before its
      parameters. *)
  Lemma env_rel_block gb bvs :
    glob_facts p G B gb -> bvs = [] ->
    env_rel bvs lenv0 gb [] [] (def_funs B B (M.empty _) (M.empty _)).
  Proof.
    intros [Hnames Hglob] ->. constructor; simpl; auto; try (intros; discriminate).
    intros f gi Hf. specialize (Hglob f gi Hf). destruct gi as [fv ar w | x].
    - destruct Hglob as ((t1 & xs1 & e1 & Hf1) & (t2 & xs2 & e2 & Hf2) & _).
      repeat split.
      + eapply Hnames; eauto.
      + eapply Hnames; eauto.
      + apply def_funs_eq. eapply find_def_name_in_fundefs; eauto.
      + apply def_funs_eq. eapply find_def_name_in_fundefs; eauto.
    - destruct Hglob as (Hx & _ & _). split; [lia | discriminate].
  Qed.

  Lemma sim_call_decl n f gb :
    glob_facts p G B gb -> decl_facts p G B gb ->
    (forall c, sim_code_at p fuel0 G B n c) ->
    ip_decl (CEval.P p) f <> None ->
    sim_call_at p G B (S n) f.
  Proof.
    intros Hglob Hdecl IHc Hd fv ar w vs ws r Hf HF Hl Hev.
    cbn [ccall] in Hev. destruct (ip_decl (CEval.P p) f) as [d |] eqn:Ed; [| congruence].
    destruct d as [nm ps rt body | nm ps rt]; cbv iota beta in Hev; [| discriminate Hev].
    destruct (Nat.eqb (length ps) (length vs)) eqn:El; [| discriminate]. apply Nat.eqb_eq in El.
    destruct (Hdecl f nm ps rt body fv ar w Ed Hf) as (Har & Hgr & ps' & b & s0 & s1 & s2 & Hfd & Hgb & Etm & Etr).
    destruct (tmap_fresh_range _ _ _ _ Etm) as (Hlen & Hle1 & Hr & Hnd).
    pose proof (Forall2_length' _ _ _ HF).
    destruct (set_lists_length ps' ws (def_funs B B (M.empty _) (M.empty _))) as [rho'' Hset].
    { transitivity (length ps); [exact Hlen |]. transitivity (length vs); [exact El | exact H]. }
    assert (Henv : env_rel [] (jp_lenv lenv0 ps ps') s1 (kbind [] (param_vars ps) vs) [] rho'').
    { eapply env_rel_bind_params; [| exact Etm | exact HF | lia | exact Hset].
      eapply env_rel_agree; [eapply env_rel_block; eauto | exact Hgb | auto]. }
    destruct (IHc body _ _ _ _ _ _ _ _ _ Hgr Etr Henv Hev) as (r' & k & Hb & HV).
    exists ps', b, rho'', r', k. subst ar. auto.
  Qed.

  (** *** Projections *)

  Lemma ctor_of_norm σ y i :
    ctor_of G σ y i = ctor_of (mk_genv [] (g_cd G)) (mk_lenv [] [] (l_known σ) [] []) y i.
  Proof. reflexivity. Qed.

  Lemma ctor_of_state G' σ' y i s c ci s' :
    ctor_of G' σ' y i s = inr ((c, ci), s') ->
    s' = s /\ (forall s0, ctor_of G' σ' y i s0 = inr ((c, ci), s0)) /\
    (In (c, ci) (cd_ctors (g_cd G')) \/ lookup (cd_ctors (g_cd G')) c = Some ci).
  Proof.
    unfold ctor_of, get_ctor, opt_to_tm. destruct (lookupN (l_known σ') y) as [c0 |].
    - destruct (lookup (cd_ctors (g_cd G')) c0) as [ci0 |] eqn:E; cbn; intros H; inversion H; subst.
      split; [reflexivity |]. split; [intros; reflexivity |]. right; exact E.
    - match goal with |- (match ?l with _ => _ end) _ = _ -> _ => destruct l as [| [c0 ci0] [| ]] eqn:El end;
        cbn; intros H; inversion H; subst; try discriminate.
      split; [reflexivity |]. split; [intros; reflexivity |]. left.
      assert (Hin : In (c, ci) [(c, ci)]) by (left; reflexivity). rewrite <- El in Hin.
      apply filter_In in Hin. tauto.
  Qed.

  Lemma lookup_nodup {A} (l : list (string * A)) c a :
    names_nodup (map fst l) = true -> In (c, a) l -> lookup l c = Some a.
  Proof.
    induction l as [| [c0 a0] l IH]; simpl; [tauto |].
    intros Hnd [Heq | Hin].
    - inversion Heq; subst. rewrite (proj2 (bs_eqb_eq c c) eq_refl). reflexivity.
    - apply andb_prop in Hnd as [Hn Hnd].
      destruct (c =? c0) eqn:E.
      + apply bs_eqb_eq in E; subst. exfalso.
        apply negb_true_iff in Hn. unfold mem in Hn.
        assert (Hex : existsb (String.eqb c0) (map fst l) = true).
        { apply existsb_exists. exists c0. split; [apply in_map_iff; exists (c0, a); auto |].
          apply bs_eqb_eq; reflexivity. }
        congruence.
      + apply IH; auto.
  Qed.

  Definition fld_rel objs sc base (f : field) (v : val) : Prop :=
    match f with
    | FObject i _ => exists o, nth_opt objs i = Some o /\ V o v
    | FUSize i => exists w, kassoc (rev sc) i = Some w /\ V w v
    | FScalar _ off _ => exists w, kassoc (rev sc) (base + off) = Some w /\ V w v
    | _ => False
    end.

  Lemma nthN_succ {A} (a : A) l k : nthN (a :: l) (N.succ k) = nthN l k.
  Proof.
    destruct k as [| q]; [reflexivity |]. simpl. f_equal.
    change (N.pos (Pos.succ q) - 1 = N.pos q)%N. lia.
  Qed.

  Lemma Vfields_position objs sc base lay vs (P : field -> bool) k :
    Vfields (cd p) G B objs sc base lay vs -> position P lay = Some k ->
    exists f v, P f = true /\ nthN vs k = Some v /\ fld_rel objs sc base f v.
  Proof.
    intros H. revert k. induction H as [| ? ? ? i t o v lay vs Ho HV H IH | ? ? ? i w v lay vs Hw HV H IH
                                        | ? ? ? bytes off t w v lay vs Hw HV H IH]; intros k Hp; simpl in Hp.
    - discriminate.
    - destruct (P (FObject i t)) eqn:EP.
      + inversion Hp; subst. exists (FObject i t), v. split; auto. split; [reflexivity |]. exists o; auto.
      + destruct (position P lay) as [k' |]; simpl in Hp; [| discriminate]. inversion Hp; subst.
        destruct (IH k' eq_refl) as (f & v' & H1 & H2 & H3). exists f, v'. rewrite nthN_succ. auto.
    - destruct (P (FUSize i)) eqn:EP.
      + inversion Hp; subst. exists (FUSize i), v. split; auto. split; [reflexivity |]. exists w; auto.
      + destruct (position P lay) as [k' |]; simpl in Hp; [| discriminate]. inversion Hp; subst.
        destruct (IH k' eq_refl) as (f & v' & H1 & H2 & H3). exists f, v'. rewrite nthN_succ. auto.
    - destruct (P (FScalar bytes off t)) eqn:EP.
      + inversion Hp; subst. exists (FScalar bytes off t), v. split; auto. split; [reflexivity |]. exists w; auto.
      + destruct (position P lay) as [k' |]; simpl in Hp; [| discriminate]. inversion Hp; subst.
        destruct (IH k' eq_refl) as (f & v' & H1 & H2 & H3). exists f, v'. rewrite nthN_succ. auto.
  Qed.

  Hypothesis Hctors : names_nodup (map fst (cd_ctors (cd p))) = true.

  (** The constructor that the translation takes for a projection from [y]
      is the constructor of the object in [y]. *)
  Lemma proj_common bvs σ s ρ κ rho y i c cinf s2 y' ci' objs sc :
    env_rel bvs σ s ρ κ rho ->
    ctor_of G σ y i s = inr ((c, cinf), s2) ->
    lookupN (l_vars σ) y = Some y' ->
    proj_check (cd p) κ y i (kfind ρ y) = Ok (ci', objs, sc) ->
    s2 = s /\ lookup (cd_ctors (cd p)) (ci_name ci') = Some cinf /\
    exists vs, M.get y' rho = Some (Vconstr (c_tag cinf) vs) /\
               Vfields (cd p) G B objs sc (c_size cinf + c_usize cinf) (c_layout cinf) vs.
  Proof.
    intros Henv Hc Hy Hpc.
    destruct (env_rel_inv _ _ _ _ _ _ _ _ _ _ Henv) as (_ & Hk & Hv & _ & _).
    destruct (ctor_of_state _ _ _ _ _ _ _ _ Hc) as (-> & Hall & Hin).
    unfold proj_check in Hpc.
    destruct (kfind ρ y) as [[| | | | ci0 objs0 sc0 | |] |] eqn:Ef; try discriminate.
    destruct (proj_ctor (cd p) κ y i) as [c' |] eqn:Epc; [| discriminate].
    destruct (c' =? ci_name ci0) eqn:Ec'; [| discriminate]. inversion Hpc; subst; clear Hpc.
    apply bs_eqb_eq in Ec'. subst c'.
    unfold proj_ctor in Epc. rewrite ctor_of_norm in Hall. rewrite Hcd in Hall. try rewrite Hk in Hall.
    rewrite (Hall 1%positive) in Epc. inversion Epc; subst c.
    rewrite Hcd in Hin.
    assert (Hl : lookup (cd_ctors (cd p)) (ci_name ci') = Some cinf)
      by (destruct Hin as [Hin | Hin]; [apply lookup_nodup; auto | exact Hin]).
    split; [reflexivity |]. split; [exact Hl |].
    destruct (Hv y y' Hy) as [_ Hw]. destruct (Hw _ Ef eq_refl) as (w' & Hg & HV).
    inversion HV as [| | | | ci1 objs1 sc1 c1 vs1 Hl1 Hvf1 | |]; subst.
    rewrite Hl in Hl1. inversion Hl1; subst.
    exists vs1. split; auto.
  Qed.

  Lemma sim_let_oproj n i y : sim_let_at p fuel0 G B (S n) (VOproj i y).
  Proof.
    intros bvs σ s x bt C σ' s1 ρ κ rho w _ Htr _ Henv Hev.
    unfold tr_let in Htr. cbv zeta in Htr. tm_inv.
    simpl in Hev. res_inv Hev.
    match goal with E : proj_check _ _ _ _ _ = Ok ?a |- _ => destruct a as [[ci' objs] sc] end.
    match goal with
    | Ec : ctor_of G σ y i s = inr (?c, ?cinf, ?s2), Ey : lookupN (l_vars σ) y = Some ?y',
      Ep : proj_check _ _ _ _ _ = Ok _ |- _ =>
      destruct (proj_common _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Henv Ec Ey Ep) as (-> & Hl & vs & Hgy & Hvf)
    end.
    match goal with Eo : oproj_index _ i = Some ?k |- _ => rename Eo into Eidx end.
    unfold oproj_index in Eidx.
    match type of Eidx with (match ?l with [] => _ | _ :: _ => _ end) = _ =>
      destruct l eqn:El; [discriminate |] end.
    rewrite <- El in Eidx, Hvf.
    destruct (Vfields_position _ _ _ _ _ _ _ Hvf Eidx) as (fl & fv & HP & Hn & Hf).
    destruct fl as [j t | | | |]; try discriminate; simpl in Hf.
    apply N.eqb_eq in HP. subst j.
    destruct Hf as (o & Ho & HV). simpl in Hev. rewrite Ho in Hev. simpl in Hev. inversion Hev; subst w.
    match goal with |- exists rho', env_rel _ (with_var _ _ ?xv) _ _ _ _ /\ _ =>
      exists (M.set xv fv rho) end.
    split.
    - cbn [known_after]. env_set_tac Henv. exact HV.
    - intros e v' k' Hb. exists k'. eapply BStep_proj; [exact Hgy | exact Hn | exact Hb].
  Qed.

  Lemma sim_let_uproj n i y : sim_let_at p fuel0 G B (S n) (VUproj i y).
  Proof.
    intros bvs σ s x bt C σ' s1 ρ κ rho w _ Htr _ Henv Hev.
    unfold tr_let in Htr. cbv zeta in Htr. tm_inv.
    simpl in Hev. res_inv Hev.
    match goal with E : proj_check _ _ _ _ _ = Ok ?a |- _ => destruct a as [[ci' objs] sc]; rename E into Epc end.
    match goal with
    | Ec : ctor_of G σ y 0 s = inr (?c, ?cinf, ?s2), Ey : lookupN (l_vars σ) y = Some ?y' |- _ =>
      destruct (proj_common _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Henv Ec Ey Epc) as (-> & Hl & vs & Hgy & Hvf)
    end.
    assert (Hsc : kassoc (rev sc) i = Some w).
    { unfold proj_check in Epc. unfold kscalar in Hev.
      destruct (kfind ρ y) as [[| | | | ci0 objs0 sc0 | |] |]; try discriminate.
      destruct (proj_ctor _ _ _ _); [| discriminate]. destruct (_ =? _); [| discriminate].
      inversion Epc; subst. destruct (kassoc (rev sc) i) as [[] |]; inversion Hev; reflexivity. }
    match goal with Eo : uproj_index _ i = Some ?k |- _ => rename Eo into Eidx end.
    unfold uproj_index in Eidx.
    destruct (Vfields_position _ _ _ _ _ _ _ Hvf Eidx) as (fl & fv & HP & Hn & Hf).
    destruct fl as [| j | | |]; try discriminate; simpl in Hf.
    apply N.eqb_eq in HP. subst j.
    destruct Hf as (w1 & Hw1 & HV). rewrite Hsc in Hw1. inversion Hw1; subst w1.
    match goal with |- exists rho', env_rel _ (with_var _ _ ?xv) _ _ _ _ /\ _ =>
      exists (M.set xv fv rho) end.
    split.
    - cbn [known_after]. env_set_tac Henv. exact HV.
    - intros e v' k' Hb. exists k'. eapply BStep_proj; [exact Hgy | exact Hn | exact Hb].
  Qed.

  Lemma sim_let_sproj n m off y : sim_let_at p fuel0 G B (S n) (VSproj m off y).
  Proof.
    intros bvs σ s x bt C σ' s1 ρ κ rho w _ Htr _ Henv Hev.
    unfold tr_let in Htr. cbv zeta in Htr. tm_inv.
    simpl in Hev. res_inv Hev.
    match goal with E : proj_check _ _ _ _ _ = Ok ?a |- _ => destruct a as [[ci' objs] sc]; rename E into Epc end.
    match goal with
    | Ec : ctor_of G σ y 0 s = inr (?c, ?cinf, ?s2), Ey : lookupN (l_vars σ) y = Some ?y' |- _ =>
      destruct (proj_common _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Henv Ec Ey Epc) as (-> & Hl & vs & Hgy & Hvf)
    end.
    assert (Hsc : kassoc (rev sc) (m + off) = Some w).
    { unfold proj_check in Epc. unfold kscalar in Hev.
      destruct (kfind ρ y) as [[| | | | ci0 objs0 sc0 | |] |]; try discriminate.
      destruct (proj_ctor _ _ _ _); [| discriminate]. destruct (_ =? _); [| discriminate].
      inversion Epc; subst. destruct (kassoc (rev sc) (m + off)) as [[] |]; inversion Hev; reflexivity. }
    match goal with Eo : sproj_index _ m off = Some ?k |- _ => rename Eo into Eidx end.
    unfold sproj_index in Eidx.
    destruct (N.eqb m _) eqn:Em; [| discriminate]. apply N.eqb_eq in Em.
    destruct (Vfields_position _ _ _ _ _ _ _ Hvf Eidx) as (fl & fv & HP & Hn & Hf).
    destruct fl as [| | bytes o t | |]; try discriminate; simpl in Hf.
    apply N.eqb_eq in HP. subst o.
    destruct Hf as (w1 & Hw1 & HV). rewrite <- Em in Hw1. rewrite Hsc in Hw1. inversion Hw1; subst w1.
    match goal with |- exists rho', env_rel _ (with_var _ _ ?xv) _ _ _ _ /\ _ =>
      exists (M.set xv fv rho) end.
    split.
    - cbn [known_after]. env_set_tac Henv. exact HV.
    - intros e v' k' Hb. exists k'. eapply BStep_proj; [exact Hgy | exact Hn | exact Hb].
  Qed.

  (** A [fap] of a value: the λANF variable of the value. *)
  Lemma sim_let_val n f args x gb :
    glob_facts p G B gb -> lookup (g_globals G) f = Some (GVal x) ->
    sim_let_at p fuel0 G B (S n) (VFap f args).
  Proof.
    intros [_ Hgf] Hx bvs σ s xb bt C σ' s1 ρ κ rho w Hg Htr _ Henv Hev.
    destruct (Hgf _ _ Hx) as (_ & _ & _ & nm & rt & body & Hd).
    unfold tr_let in Htr. cbv zeta in Htr. rewrite Hx in Htr.
    destruct args; [| discriminate]. cbn in Htr. inversion Htr; subst; clear Htr.
    simpl in Hg. rewrite Hx in Hg. simpl in Hg. rewrite andb_true_r in Hg.
    destruct (env_rel_inv _ _ _ _ _ _ _ _ _ _ Henv) as (_ & _ & _ & _ & Hgl).
    destruct (Hgl _ _ Hx) as (Hxs & Hval). destruct (Hval Hg) as (w0 & w0' & Hw0 & Hget & HV).
    unfold value_of, ceval_decl in Hw0. rewrite Hd in Hw0. simpl in Hw0.
    cbn [ceval_let kargs res_bind] in Hev. destruct n as [| n]; [discriminate |].
    cbn [ccall] in Hev. rewrite Hd in Hev. simpl in Hev.
    assert (w = w0) by (eapply (ceval_code_det p (cd p) n fuel0); [exact Hev | exact Hw0]). subst w.
    exists rho. split.
    - cbn [known_after]. eapply env_rel_alias; [first [exact Henv | apply env_rel_enum; exact Henv | apply env_rel_enum'; exact Henv] | exact Hxs | exact Hget | exact HV].
    - intros e v' k Hb. exists k. exact Hb.
  Qed.

  (** *** [cases] *)

  Lemma lookupN_In {A} (l : list (N * A)) a t : lookupN l a = Some t -> In t (map snd l).
  Proof.
    induction l as [| [k t0] l IH]; simpl; [discriminate |].
    destruct (N.eqb a k); intros H; [inversion H; subst; left; auto | right; auto].
  Qed.

  Lemma pos_nodup_notin x l : pos_nodup (x :: l) = true -> ~ In x l.
  Proof.
    simpl. intros H Hin. apply andb_prop in H as [H _]. apply negb_true_iff in H.
    assert (existsb (Pos.eqb x) l = true) by (apply existsb_exists; exists x; split; auto; apply Pos.eqb_refl).
    congruence.
  Qed.

  Lemma lookupN_inj (l : list (N * positive)) a b t :
    pos_nodup (map snd l) = true -> lookupN l a = Some t -> lookupN l b = Some t -> a = b.
  Proof.
    induction l as [| [k t0] l IH]; simpl; [discriminate |].
    intros Hnd Ha Hb. pose proof (pos_nodup_notin _ _ Hnd) as Hni.
    simpl in Hnd. apply andb_prop in Hnd as [_ Hnd].
    destruct (N.eqb a k) eqn:Ea, (N.eqb b k) eqn:Eb.
    - apply N.eqb_eq in Ea, Eb. congruence.
    - inversion Ha; subst. exfalso. apply Hni. eapply lookupN_In; eauto.
    - inversion Hb; subst. exfalso. apply Hni. eapply lookupN_In; eauto.
    - eauto.
  Qed.

  Lemma findtag_app (l1 l2 : list (ctor_tag * exp)) t :
    findtag (app l1 l2) t = match findtag l1 t with Some e => Some e | None => findtag l2 t end.
  Proof.
    induction l1 as [| [c e] l1 IH]; simpl; auto. destruct (M.elt_eq c t); auto.
  Qed.

  Lemma findtag_none (l : list (ctor_tag * exp)) t :
    Forall (fun '(c, _) => c <> t) l -> findtag l t = None.
  Proof.
    induction 1 as [| [c e] l Hc Hl IH]; simpl; auto. destruct (M.elt_eq c t); congruence.
  Qed.

  Definition cases_go (σ : lenv) (x : N) (ca : list string) (tags : list (N * ctor_tag)) :=
    fix go (l : list (alt_head * code)) : TM (list (ctor_tag * exp)) :=
      match l with
      | [] => tret []
      | (AltCtor ci, k) :: l =>
        tbind (get_ctor G (ci_name ci)) (fun cc =>
        tbind (tr_code G (with_known σ x (ci_name ci)) k) (fun e =>
        tbind (go l) (fun r => tret ((c_tag cc, e) :: r))))
      | (AltDefault, k) :: l =>
        let missing := List.filter (fun '(_, t) =>
                         negb (existsb (fun c => match lookup (cd_ctors (g_cd G)) c with
                                                | Some cc => Pos.eqb (c_tag cc) t
                                                | None => false end) ca)) tags in
        tbind (tmap (fun '(_, t) => tbind (tr_code G σ k) (fun e => tret (t, e))) missing) (fun es =>
        tbind (go l) (fun r => tret (app es r)))
      end.

  Lemma tmap_missing σ k (ms : list (N * ctor_tag)) s es s' :
    tmap (fun '(_, t) => tbind (tr_code G σ k) (fun e => tret (t, e))) ms s = inr (es, s') ->
    (s <= s')%positive /\
    Forall (fun '(t, _) => In t (map snd ms)) es /\
    (forall t, In t (map snd ms) ->
       exists e s1 s2, findtag es t = Some e /\ tr_code G σ k s1 = inr (e, s2) /\ (s <= s1)%positive).
  Proof.
    revert s es s'. induction ms as [| [a t0] ms IH]; intros s es s' H; simpl in H.
    - inversion H; subst. split; [lia |]. split; [constructor |]. intros t [].
    - tm_inv.
      match goal with
      | E1 : tr_code G σ k s = inr (?e0, ?s1), E2 : tmap _ ms ?s1 = inr (?es0, _) |- _ =>
        pose proof (mono_tr_code _ _ _ _ _ _ E1) as Hm1;
        destruct (IH _ _ _ E2) as (Hm2 & Hf & Hfind);
        split; [lia |]; split;
        [ constructor; [simpl; left; reflexivity | eapply Forall_impl; [| exact Hf]; intros [? ?] Hin; simpl; right; exact Hin]
        | intros t Ht; simpl; destruct (M.elt_eq t0 t) as [<- | Hne];
          [ exists e0, s, s1; split; [reflexivity | split; [exact E1 | lia]]
          | destruct Ht as [Ht | Ht]; [simpl in Ht; congruence |];
            destruct (Hfind t Ht) as (e & s3 & s4 & H1 & H2 & H3); exists e, s3, s4; split; [exact H1 | split; [exact H2 | lia]] ] ]
      end.
  Qed.

  Fixpoint fc (m : N) (l : list (alt_head * code)) : option (ctor_info * code) :=
    match l with
    | [] => None
    | (AltCtor ci, k) :: l => if N.eqb (ci_cidx ci) m then Some (ci, k) else fc m l
    | _ :: l => fc m l
    end.

  Fixpoint fd (l : list (alt_head * code)) : option code :=
    match l with
    | [] => None
    | (AltDefault, k) :: _ => Some k
    | _ :: l => fd l
    end.

  Lemma kalt_fc alts m o k :
    kalt alts m = Some (o, k) ->
    (exists ci1, fc m alts = Some (ci1, k) /\ o = Some (ci_name ci1)) \/
    (fc m alts = None /\ fd alts = Some k /\ o = None).
  Proof.
    unfold kalt.
    assert (Hc : forall l, (fix find_ctor (l : list (alt_head * code)) : option (option string * code) :=
                              match l with
                              | [] => None
                              | (AltCtor i, k) :: l => if N.eqb (ci_cidx i) m then Some (Some (ci_name i), k) else find_ctor l
                              | _ :: l => find_ctor l
                              end) l = option_map (fun '(ci, k) => (Some (ci_name ci), k)) (fc m l)).
    { induction l as [| [[ci |] k0] l IH]; simpl; auto. destruct (N.eqb (ci_cidx ci) m); auto. }
    assert (Hd : forall l, (fix find_default (l : list (alt_head * code)) : option (option string * code) :=
                              match l with
                              | [] => None
                              | (AltDefault, k) :: _ => Some (None, k)
                              | _ :: l => find_default l
                              end) l = option_map (fun k => (None, k)) (fd l)).
    { induction l as [| [[ci |] k0] l IH]; simpl; auto. }
    rewrite Hc, Hd. destruct (fc m alts) as [[ci1 k1] |]; simpl.
    - intros H; inversion H; subst. left. eauto.
    - destruct (fd alts); simpl; intros H; inversion H; subst. right. auto.
  Qed.

  Lemma fc_none m l ci k : fc m l = None -> In (AltCtor ci, k) l -> ci_cidx ci <> m.
  Proof.
    induction l as [| [[ci' |] k'] l IH]; simpl; [tauto | |].
    - destruct (N.eqb (ci_cidx ci') m) eqn:E; [discriminate |].
      intros Hf [Heq | Hin]; [inversion Heq; subst; apply N.eqb_neq; exact E | eauto].
    - intros Hf [Heq | Hin]; [discriminate | eauto].
  Qed.

  Lemma alt_ok_tag tags ci k :
    alt_ok (cd p) tags (AltCtor ci, k) = true ->
    exists cc, lookup (cd_ctors (cd p)) (ci_name ci) = Some cc /\ lookupN tags (ci_cidx ci) = Some (c_tag cc).
  Proof.
    unfold alt_ok, ctor_tag_of. simpl.
    destruct (lookup (cd_ctors (cd p)) (ci_name ci)) as [cc |]; [| discriminate].
    destruct (lookupN tags (ci_cidx ci)) as [t' |]; [| discriminate].
    intros H. apply Pos.eqb_eq in H. subst. eauto.
  Qed.

  Lemma cases_go_spec σ x ca tags m T :
    pos_nodup (map snd tags) = true -> lookupN tags m = Some T ->
    forall l s brs s',
      cases_go σ x ca tags l s = inr (brs, s') ->
      forallb (alt_ok (cd p) tags) l = true ->
      (s <= s')%positive /\
      Forall (fun '(t, _) => In t (map snd tags)) brs /\
      (forall ci1 k1, fc m l = Some (ci1, k1) ->
         (exists c cc, In c ca /\ lookup (cd_ctors (cd p)) c = Some cc /\ c_tag cc = T) ->
         exists e s1 s2, findtag brs T = Some e /\
           tr_code G (with_known σ x (ci_name ci1)) k1 s1 = inr (e, s2) /\ (s <= s1)%positive) /\
      (forall kd, fc m l = None -> fd l = Some kd ->
         (forall c cc, In c ca -> lookup (cd_ctors (cd p)) c = Some cc -> c_tag cc <> T) ->
         exists e s1 s2, findtag brs T = Some e /\ tr_code G σ kd s1 = inr (e, s2) /\ (s <= s1)%positive).
  Proof.
    intros Hnd HT l. induction l as [| [[ci |] k] l IH]; intros s brs s' Hgo Hok.
    - simpl in Hgo. inversion Hgo; subst. split; [lia |]. split; [constructor |].
      split; intros; discriminate.
    - simpl in Hgo, Hok. apply andb_prop in Hok as [Hok1 Hok].
      destruct (alt_ok_tag _ _ _ Hok1) as (cc & Hcc & Htag).
      unfold get_ctor in Hgo. tm_inv.
      match goal with Eo : lookup (cd_ctors (g_cd G)) (ci_name ci) = Some ?c0 |- _ =>
        rewrite Hcd, Hcc in Eo; injection Eo as Ecc; subst c0 end.
      match goal with
      | E1 : tr_code G _ k s = inr (?e0, ?s1), E2 : cases_go _ _ _ _ l ?s1 = inr (?r, ?s2) |- _ =>
        rename E1 into Ek; rename E2 into Er
      end.
      pose proof (mono_tr_code _ _ _ _ _ _ Ek) as Hm1.
      destruct (IH _ _ _ Er Hok) as (Hm2 & Hf & Hctor & Hdef).
      split; [lia |]. split.
      { constructor; [eapply lookupN_In; exact Htag | exact Hf]. }
      split.
      + intros ci1 k1 Hfc Hex. simpl in Hfc. simpl.
        destruct (N.eqb (ci_cidx ci) m) eqn:Em.
        * inversion Hfc; subst. apply N.eqb_eq in Em. subst m.
          rewrite HT in Htag. inversion Htag; subst.
          destruct (M.elt_eq (c_tag cc) (c_tag cc)) as [_ | Hne]; [| congruence].
          do 3 eexists. split; [reflexivity | split; [exact Ek | lia]].
        * destruct (M.elt_eq (c_tag cc) T) as [Heq | _].
          { exfalso. apply N.eqb_neq in Em. apply Em. rewrite Heq in Htag. exact (lookupN_inj _ _ _ _ Hnd Htag HT). }
          destruct (Hctor _ _ Hfc Hex) as (e & s3 & s4 & H1 & H2 & H3).
          exists e, s3, s4. split; [exact H1 | split; [exact H2 | lia]].
      + intros kd Hfc Hfd Hnot. simpl in Hfc, Hfd. simpl.
        destruct (N.eqb (ci_cidx ci) m) eqn:Em; [discriminate |].
        destruct (M.elt_eq (c_tag cc) T) as [Heq | _].
        { exfalso. apply N.eqb_neq in Em. apply Em. rewrite Heq in Htag. exact (lookupN_inj _ _ _ _ Hnd Htag HT). }
        destruct (Hdef _ Hfc Hfd Hnot) as (e & s3 & s4 & H1 & H2 & H3).
        exists e, s3, s4. split; [exact H1 | split; [exact H2 | lia]].
    - simpl in Hgo, Hok. cbv zeta in Hgo. tm_inv.
      match goal with
      | E1 : tmap _ _ s = inr (?es, ?s1), E2 : cases_go _ _ _ _ l ?s1 = inr (?r, ?s2) |- _ =>
        rename E1 into Ees; rename E2 into Er
      end.
      destruct (tmap_missing _ _ _ _ _ _ Ees) as (Hm1 & Hfes & Hfind).
      destruct (IH _ _ _ Er Hok) as (Hm2 & Hf & Hctor & Hdef).
      split; [lia |]. split.
      { apply Forall_app. split; [| exact Hf].
        eapply Forall_impl; [| exact Hfes]. intros [t e] Hin. simpl in Hin.
        apply in_map_iff in Hin as ([ka t'] & Heq & Hin). simpl in Heq. subst t'.
        apply filter_In in Hin as [Hin _]. apply in_map_iff. exists (ka, t). auto. }
      split.
      + intros ci1 k1 Hfc (c & cc & Hc & Hlc & Htc). simpl in Hfc.
        rewrite findtag_app, findtag_none.
        * destruct (Hctor _ _ Hfc (ex_intro _ c (ex_intro _ cc (conj Hc (conj Hlc Htc)))))
            as (e & s3 & s4 & H1 & H2 & H3).
          exists e, s3, s4. split; [exact H1 | split; [exact H2 | lia]].
        * eapply Forall_impl; [| exact Hfes]. intros [t e] Hin Heq. subst t. simpl in Hin.
          apply in_map_iff in Hin as ([ka t'] & Heq & Hin). simpl in Heq. subst t'.
          apply filter_In in Hin as [_ Hin]. apply negb_true_iff in Hin.
          assert (existsb (fun c0 => match lookup (cd_ctors (g_cd G)) c0 with
                                    | Some cc0 => Pos.eqb (c_tag cc0) T | None => false end) ca = true).
          { apply existsb_exists. exists c. split; auto. rewrite Hcd, Hlc. apply Pos.eqb_eq. auto. }
          congruence.
      + intros kd Hfc Hfd Hnot. simpl in Hfd. inversion Hfd; subst kd.
        assert (Hin : In T (map snd (List.filter (fun '(_, t) =>
                         negb (existsb (fun c => match lookup (cd_ctors (g_cd G)) c with
                                                | Some cc => Pos.eqb (c_tag cc) t
                                                | None => false end) ca)) tags))).
        { apply in_map_iff. pose proof (lookupN_In _ _ _ HT) as HiT.
          apply in_map_iff in HiT as ([ka t] & Heq & HiT). simpl in Heq. subst t.
          exists (ka, T). split; [reflexivity |]. apply filter_In. split; [exact HiT |].
          apply negb_true_iff. apply Bool.not_true_iff_false. intros Hex.
          apply existsb_exists in Hex as (c & Hc & Hm). rewrite Hcd in Hm.
          destruct (lookup (cd_ctors (cd p)) c) as [cc |] eqn:Hlc; [| discriminate].
          apply Pos.eqb_eq in Hm. eapply Hnot; eauto. }
        destruct (Hfind _ Hin) as (e & s3 & s4 & H1 & H2 & H3).
        rewrite findtag_app, H1. exists e, s3, s4. split; [reflexivity | split; [exact H2 | lia]].
  Qed.

  Definition alt_names (alts : list (alt_head * code)) : list string :=
    flat_map (fun '(h, _) => match h with AltCtor ci => [ci_name ci] | _ => [] end) alts.

  Lemma alt_names_In alts ci k : In (AltCtor ci, k) alts -> In (ci_name ci) (alt_names alts).
  Proof. intros H. unfold alt_names. apply in_flat_map. exists (AltCtor ci, k). simpl. auto. Qed.

  Lemma alt_names_In' alts c : In c (alt_names alts) -> exists ci k, In (AltCtor ci, k) alts /\ ci_name ci = c.
  Proof.
    unfold alt_names. intros H. apply in_flat_map in H as ([[ci |] k] & Hin & Hc); simpl in Hc; [| tauto].
    destruct Hc as [<- | []]. eauto.
  Qed.

  Lemma fc_In m l ci k : fc m l = Some (ci, k) -> In (AltCtor ci, k) l /\ ci_cidx ci = m.
  Proof.
    induction l as [| [[ci' |] k'] l IH]; simpl; [discriminate | |].
    - destruct (N.eqb (ci_cidx ci') m) eqn:E.
      + intros H; inversion H; subst. apply N.eqb_eq in E. auto.
      + intros H. destruct (IH H). auto.
    - intros H. destruct (IH H). auto.
  Qed.

  Lemma fd_In l k : fd l = Some k -> In (AltDefault, k) l.
  Proof.
    induction l as [| [[ci' |] k'] l IH]; simpl; [discriminate | |].
    - intros H. right. auto.
    - intros H. inversion H; subst. auto.
  Qed.

  Lemma gval_alts bvs x alts h k :
    gval_refs_in G bvs (CCases x alts) = true -> In (h, k) alts -> gval_refs_in G bvs k = true.
  Proof.
    simpl. induction alts as [| [h' k'] alts IH]; simpl; [tauto |].
    intros H [Heq | Hin]; apply andb_prop in H as [H1 H2]; [inversion Heq; subst; auto | eauto].
  Qed.

  Lemma lookup_In_val {A} (l : list (string * A)) k a : lookup l k = Some a -> exists k', In (k', a) l.
  Proof.
    induction l as [| [k0 a0] l IH]; simpl; [discriminate |].
    destruct (k =? k0); intros H; [inversion H; subst; eauto | destruct (IH H); eauto].
  Qed.

  Lemma inds_ok_tags ind tags :
    inds_ok (cd p) = true -> lookup (cd_inds (cd p)) ind = Some tags ->
    pos_nodup (map snd tags) = true /\
    forall T brs, In T (map snd tags) -> Forall (fun '(t, _) => In t (map snd tags)) brs ->
      caseConsistent (cenv p) brs T.
  Proof.
    intros Hok Hl. destruct (lookup_In_val _ _ _ Hl) as [k' Hin].
    unfold inds_ok in Hok. rewrite forallb_forall in Hok. specialize (Hok _ Hin). simpl in Hok.
    apply andb_prop in Hok as [Hnd Hall]. split; [exact Hnd |].
    intros T brs HT Hbrs.
    destruct tags as [| [k0 t0] tags']; [destruct HT |].
    rewrite forallb_forall in Hall.
    assert (Hget : forall t, In t (map snd ((k0, t0) :: tags')) ->
                   exists i i0, M.get t (cd_cenv (cd p)) = Some i /\ M.get t0 (cd_cenv (cd p)) = Some i0 /\
                                ctor_ind_tag i = ctor_ind_tag i0).
    { intros t Ht. apply in_map_iff in Ht as ([kk t'] & Heq & Ht). simpl in Heq. subst t'.
      specialize (Hall _ Ht). simpl in Hall.
      destruct (M.get t (cd_cenv (cd p))) as [i |]; [| discriminate].
      destruct (M.get t0 (cd_cenv (cd p))) as [i0 |]; [| discriminate].
      apply Pos.eqb_eq in Hall. eauto. }
    destruct (Hget T HT) as (iT & i0 & HiT & Hi0 & HeqT).
    induction Hbrs as [| [t' e] brs Ht' Hbrs IH]; [constructor |].
    destruct (Hget t' Ht') as (i' & i0' & Hi' & Hi0' & Heq').
    econstructor; [exact HiT | exact Hi' | congruence | exact IH].
  Qed.

  Lemma cases_ok_spec w alts c0 cs :
    cases_ok (cd p) w alts = true -> alt_names alts = c0 :: cs ->
    exists cc0 tags m T,
      lookup (cd_ctors (cd p)) c0 = Some cc0 /\
      lookup (cd_inds (cd p)) (c_ind cc0) = Some tags /\
      forallb (alt_ok (cd p) tags) alts = true /\
      ktag_of w = Some m /\ lookupN tags m = Some T /\
      (forall w', V w w' -> exists vl, w' = Vconstr T vl).
  Proof.
    unfold cases_ok. intros H Hn. unfold alt_names in Hn. rewrite Hn in H.
    unfold ctor_tag_of in H. destruct (lookup (cd_ctors (cd p)) c0) as [cc0 |] eqn:Ec0; [| discriminate].
    destruct (lookup (cd_inds (cd p)) (c_ind cc0)) as [tags |] eqn:Et; [| discriminate].
    apply andb_prop in H as [Hall Hv].
    destruct w as [| | ind n | | ci objs sc | |]; try discriminate.
    - apply andb_prop in Hv as [Hind Hn0]. apply bs_eqb_eq in Hind. subst ind.
      destruct (lookupN tags n) as [T |] eqn:ET; [| discriminate].
      exists cc0, tags, n, T. repeat split; auto.
      intros w' HV. inversion HV as [| | | ind1 tags1 n1 t1 Hl1 Hn1 | | |]; subst.
      rewrite Et in Hl1. inversion Hl1; subst. rewrite ET in Hn1. inversion Hn1; subst. eauto.
    - destruct (lookup (cd_ctors (cd p)) (ci_name ci)) as [cc |] eqn:Ecc; [| discriminate].
      destruct (lookupN tags (ci_cidx ci)) as [t' |] eqn:Et'; [| discriminate].
      apply andb_prop in Hv as [Hind Ht]. apply Pos.eqb_eq in Ht. subst t'.
      exists cc0, tags, (ci_cidx ci), (c_tag cc). repeat split; auto.
      intros w' HV. inversion HV as [| | | | ci1 objs1 sc1 c1 vs1 Hl1 Hvf1 | |]; subst.
      rewrite Ecc in Hl1. inversion Hl1; subst. eauto.
  Qed.

  Lemma sim_cases n x alts :
    inds_ok (cd p) = true ->
    (forall c, sim_code_at p fuel0 G B n c) -> sim_code_at p fuel0 G B (S n) (CCases x alts).
  Proof.
    intros Hinds IHc bvs σ s e s' ρ κ rho v Hg Htr Henv Hev.
    destruct (env_rel_inv _ _ _ _ _ _ _ _ _ _ Henv) as (Hp & Hk & Hv & _ & _).
    (* the λpure side *)
    simpl in Hev. destruct (kfind ρ x) as [w |] eqn:Ef; [| discriminate].
    match type of Hev with context [if ?b then _ else _] => destruct b eqn:Eok; [| discriminate] end.
    change (cases_ok (cd p) w alts = true) in Eok.
    destruct (ktag_of w) as [m |] eqn:Em; [| discriminate]. simpl in Hev.
    destruct (kalt alts m) as [[o k] |] eqn:Ekalt; [| discriminate].
    assert (Hnj : not_jp w = true).
    { destruct w; try reflexivity; exfalso; unfold cases_ok in Eok;
        destruct (flat_map _ alts) as [| c0 cs]; [discriminate Eok |];
        destruct (ctor_tag_of _ c0) as [[? ?] |]; [| discriminate Eok];
        destruct (lookup _ _); [| discriminate Eok]; rewrite andb_false_r in Eok; discriminate Eok. }
    (* the translation *)
    tr_code_unfold Htr Hp. tm_inv.
    all: match goal with Eo : lookupN (l_vars _) _ = Some ?x' |- _ =>
           destruct (Hv _ x' Eo) as [_ Hw]; destruct (Hw _ Ef Hnj) as (w' & Hget & HV) end.
    all: try (match goal with Ena : flat_map _ _ = _ :: _ |- _ => change (alt_names alts = _) in Ena end).
    - (* only default alternatives: [alts] was destructed *)
      match goal with
      | Ena : flat_map _ ((?h1, ?k1) :: ?rest) = [], Ea : alts = _ :: _, Ek1 : tr_code G σ ?k1 s = inr _ |- _ =>
        change (alt_names ((h1, k1) :: rest) = []) in Ena; subst alts;
        assert (Hk1 : o = None /\ k = k1);
        [ destruct (kalt_fc _ _ _ _ Ekalt) as [(ci1 & Hfc & _) | (_ & Hfd & ->)];
          [ exfalso; destruct (fc_In _ _ _ _ Hfc) as [Hin _]; apply alt_names_In in Hin; rewrite Ena in Hin; destruct Hin
          | destruct h1 as [ci1 |];
            [ exfalso; assert (Hin : In (ci_name ci1) (alt_names ((AltCtor ci1, k1) :: rest)))
                by (apply alt_names_In with (k := k1); left; reflexivity);
              rewrite Ena in Hin; destruct Hin
            | simpl in Hfd; inversion Hfd; subst; auto ] ]
        | destruct Hk1 as [-> ->];
          assert (Hg1 : gval_refs_in G bvs k1 = true) by (eapply gval_alts; [exact Hg | left; reflexivity]);
          destruct (IHc k1 _ _ _ _ _ _ _ _ _ Hg1 Ek1 Henv Hev) as (v' & k' & Hst & HV');
          exists v', k'; auto ]
      end.
    - (* constructor alternatives *)
      match goal with Ena : flat_map _ alts = ?c0 :: ?cs |- _ =>
        change (alt_names alts = c0 :: cs) in Ena;
        destruct (cases_ok_spec _ _ _ _ Eok Ena) as (cc0 & tags & m' & T & Hcc0 & Htags & Hall & Hm & HT & HVT);
        rename Ena into Ena0
      end.
      rewrite Em in Hm. inversion Hm; subst m'.
      match goal with E0 : get_ctor G _ s = inr (?ci0, ?s1) |- _ =>
        unfold get_ctor, opt_to_tm in E0; rewrite Hcd, Hcc0 in E0; cbn in E0;
        injection E0 as Eci0 Es1; subst ci0 s1 end.
      match goal with Eo : lookup (cd_inds (g_cd G)) (c_ind cc0) = Some ?tg |- _ =>
        rewrite Hcd, Htags in Eo; injection Eo as Etg; subst tg end.
      match goal with
      | Ena : alt_names alts = ?c0 :: ?cs, E : _ s = inr (?brs, ?s2) |- _ =>
        change (cases_go σ x (c0 :: cs) tags alts s = inr (brs, s2)) in E; rename E into Ego
      end.
      destruct (inds_ok_tags _ _ Hinds Htags) as [Hnd Hcc].
      destruct (cases_go_spec _ _ _ _ _ _ Hnd HT _ _ _ _ Ego Hall) as (Hm2 & Hfb & Hctor & Hdef).
      destruct (HVT _ HV) as [vl ->].
      destruct (kalt_fc _ _ _ _ Ekalt) as [(ci1 & Hfc & ->) | (Hfc & Hfd & ->)].
      + destruct (fc_In _ _ _ _ Hfc) as [Hin Hcidx].
        assert (Hok1 : alt_ok (cd p) tags (AltCtor ci1, k) = true) by (rewrite forallb_forall in Hall; apply Hall; exact Hin).
        destruct (alt_ok_tag _ _ _ Hok1) as (cc1 & Hl1 & Ht1). rewrite Hcidx in Ht1. pose proof (eq_trans (eq_sym HT) Ht1) as HTT. inversion HTT; subst T.
        destruct (Hctor _ _ Hfc) as (ek & sk1 & sk3 & Hft & Htk & Hle).
        { exists (ci_name ci1), cc1. split; [rewrite <- Ena0; eapply alt_names_In; exact Hin | split; auto]. }
        assert (Henv1 : env_rel bvs (with_known σ x (ci_name ci1)) sk1 ρ ((x, ci_name ci1) :: κ) rho).
        { apply env_rel_known. eapply env_rel_agree; [exact Henv | exact Hle | auto]. }
        assert (Hgk : gval_refs_in G bvs k = true) by (eapply gval_alts; eauto).
        destruct (IHc k _ _ _ _ _ _ _ _ _ Hgk Htk Henv1 Hev) as (v' & k' & Hst & HV').
        exists v', k'. split; auto.
        eapply BStep_case; [exact Hget | | exact Hft | exact Hst].
        apply Hcc; [eapply lookupN_In; exact HT | exact Hfb].
      + destruct (Hdef _ Hfc Hfd) as (ek & sk1 & sk3 & Hft & Htk & Hle).
        { intros c cc Hc Hlc HcT. rewrite <- Ena0 in Hc. destruct (alt_names_In' _ _ Hc) as (ci'' & k'' & Hin & <-).
          assert (Hok1 : alt_ok (cd p) tags (AltCtor ci'', k'') = true) by (rewrite forallb_forall in Hall; apply Hall; exact Hin).
          destruct (alt_ok_tag _ _ _ Hok1) as (cc'' & Hl'' & Ht''). rewrite Hlc in Hl''. inversion Hl''; subst cc''.
          rewrite HcT in Ht''. apply (fc_none _ _ _ _ Hfc Hin). exact (lookupN_inj _ _ _ _ Hnd Ht'' HT). }
        assert (Henv1 : env_rel bvs σ sk1 ρ κ rho) by (eapply env_rel_agree; [exact Henv | exact Hle | auto]).
        assert (Hgk : gval_refs_in G bvs k = true) by (eapply gval_alts; [exact Hg | apply fd_In; exact Hfd]).
        destruct (IHc k _ _ _ _ _ _ _ _ _ Hgk Htk Henv1 Hev) as (v' & k' & Hst & HV').
        exists v', k'. split; auto.
        eapply BStep_case; [exact Hget | | exact Hft | exact Hst].
        apply Hcc; [eapply lookupN_In; exact HT | exact Hfb].
  Qed.

  (** *** Closures: partial applications and applications *)

  Definition app_step (u w r : val) : Prop :=
    exists rho fl g x b rho1 k, u = Vfun rho fl g /\ find_def g fl = Some (ft 1, [x], b) /\
      set_lists [x] [w] (def_funs fl fl rho rho) = Some rho1 /\ bstep rho1 b r k.

  Lemma app_chain_step u w ws r1 r :
    app_step u w r1 -> app_chain p r1 ws r -> app_chain p u (w :: ws) r.
  Proof. intros (rho & fl & g & x & b & rho1 & k & -> & H1 & H2 & H3) H. econstructor; eauto. Qed.

  Lemma app_chain_app u ws1 ws2 r1 r :
    app_chain p u ws1 r1 -> app_chain p r1 ws2 r -> app_chain p u (app ws1 ws2) r.
  Proof. induction 1; simpl; intros; auto. econstructor; eauto. Qed.

  Lemma Vargs_set us xs rho y v :
    Vargs (cd p) G B us xs rho -> ~ In y xs -> Vargs (cd p) G B us xs (M.set y v rho).
  Proof.
    induction 1 as [| u us x xs rho u' Hg HV H IH]; intros Hn; [apply VA_nil |].
    apply VA_cons with (u' := u').
    - rewrite M.gso; [exact Hg | intros ->; apply Hn; left; reflexivity].
    - exact HV.
    - apply IH. intros Hin; apply Hn; right; exact Hin.
  Qed.

  Lemma Vargs_get us xs rho :
    Vargs (cd p) G B us xs rho -> exists ws, get_list xs rho = Some ws /\ Forall2 V us ws.
  Proof.
    induction 1 as [| u us x xs rho u' Hg HV H IH]; [exists []; split; [reflexivity | constructor] |].
    destruct IH as (ws & Hgl & HF). exists (u' :: ws). simpl. rewrite Hg, Hgl. split; [reflexivity | constructor; auto].
  Qed.

  Lemma get_list_app (xs ys : list var) (rho : M.t val) ws1 ws2 :
    get_list xs rho = Some ws1 -> get_list ys rho = Some ws2 -> get_list (app xs ys) rho = Some (app ws1 ws2).
  Proof.
    revert ws1. induction xs as [| x xs IH]; intros ws1 H1 H2; simpl in *.
    - inversion H1; subst. exact H2.
    - destruct (M.get x rho) as [a |]; [| discriminate]. destruct (get_list xs rho) as [l |] eqn:E; [| discriminate].
      inversion H1; subst. rewrite (IH l eq_refl H2). reflexivity.
  Qed.

  Lemma get_list_rev (xs : list var) (rho : M.t val) ws :
    get_list xs rho = Some ws -> get_list (rev xs) rho = Some (rev ws).
  Proof.
    revert ws. induction xs as [| x xs IH]; intros ws H; simpl in *.
    - inversion H; reflexivity.
    - destruct (M.get x rho) as [a |] eqn:Ea; [| discriminate]. destruct (get_list xs rho) as [l |] eqn:E; [| discriminate].
      inversion H; subst. simpl. apply get_list_app; [apply IH; reflexivity | simpl; rewrite Ea; reflexivity].
  Qed.

  Lemma Forall2_rev' {A C} (R : A -> C -> Prop) l1 l2 : Forall2 R l1 l2 -> Forall2 R (rev l1) (rev l2).
  Proof. induction 1; simpl; [constructor |]. apply Forall2_app; auto. Qed.

  Lemma def_funs_B_get g : find_def_some B g -> M.get g (def_funs B B (M.empty _) (M.empty _)) = Some (gclo B g).
  Proof. intros (t & xs & e & Hf). apply def_funs_eq. eapply find_def_name_in_fundefs; eauto. Qed.

  Lemma cur_go_S fv ar k acc b :
    cur_go fv ar (S k) acc b ->
    exists g x b', b = Efun (Fcons g (ft 1) [x] b' Fnil) (Ehalt g) /\
                   cur_go fv ar k (x :: acc) b' /\ NoDup (g :: x :: fv :: acc).
  Proof. intros H. inversion H; subst. eauto 10. Qed.

  Lemma cur_go_0 fv ar acc b :
    cur_go fv ar 0 acc b -> exists r, b = Eletapp r fv (ft ar) (rev acc) (Ehalt r).
  Proof. intros H. inversion H; subst. eauto. Qed.

  Section Step.
    Variable (gb : positive).
    Hypothesis Hglob : glob_facts p G B gb.

    Lemma apply_step n f fv ar w0 us u' v w :
      (forall g, sim_call_at p G B n g) ->
      lookup (g_globals G) f = Some (GFun fv ar w0) ->
      V (KPap f us) u' -> V v w ->
      length us < ar /\
      (S (length us) < ar -> exists r, app_step u' w r /\ V (KPap f (app us [v])) r) /\
      (S (length us) = ar -> forall res, ccall p (cd p) n f (app us [v]) = Ok res ->
         exists r, app_step u' w r /\ V res r).
    Proof.
      intros Hcall Hf HV Hvw.
      destruct Hglob as [Hnames Hgf]. destruct (Hgf _ _ Hf) as (Hfv & Hw0 & Har & Hwrap).
      inversion HV as [| | | | | f1 fv1 ar1 w1 Hf1 Har1 Hor | f1 fv1 ar1 w1 us1 rho g x b acc Hf1 Hlen H1us Hlt Hcur Hnd Hgfv Hva]; subst.
      - (* the closure of [f] or of its wrapper *)
        rewrite Hf in Hf1. injection Hf1 as E1 E2 E3; subst fv1 ar1 w1. simpl.
        destruct (Pos.eq_dec w0 fv) as [-> | Hne].
        + assert (ar = 1) by (destruct Hor as [Hor | Hor]; [congruence | exact Hor]). subst ar.
          split; [lia |]. split; [intros; lia |]. intros _ res Hres.
          destruct (Hcall f fv 1 fv [v] [w] res Hf (List.Forall2_cons _ _ Hvw (@List.Forall2_nil _ _ _)) eq_refl Hres)
            as (xs & body & rho'' & r' & k & Hfd & Hset & Hb & HVr).
          destruct xs as [| x [| ]]; simpl in Hset; try discriminate.
          exists r'. split; [| exact HVr]. exists (M.empty _), B, fv, x, body, rho'', k. auto.
        + destruct (Hwrap Hne) as (H2 & x1 & b & Hfw & Hcur & Hx1).
          split; [lia |]. split.
          * intros Hlt. destruct (ar - 1) as [| k'] eqn:Ek; [lia |].
            destruct (cur_go_S _ _ _ _ _ Hcur) as (g & x & b' & -> & Hcur' & Hnd).
            set (rho1 := M.set x1 w (def_funs B B (M.empty _) (M.empty _))).
            set (F := Fcons g (ft 1) [x] b' Fnil).
            exists (Vfun rho1 F g). split.
            -- exists (M.empty _), B, w0, x1, (Efun F (Ehalt g)), rho1, 0. split; [reflexivity |].
               split; [exact Hfw |]. split; [reflexivity |].
               constructor. constructor. unfold F. simpl. rewrite M.gss. reflexivity.
            -- simpl. eapply V_papk with (acc := [x1]); eauto.
               ++ simpl length. replace (ar - 1 - 1) with k' by lia. exact Hcur'.
               ++ unfold rho1. rewrite M.gso by auto. apply def_funs_B_get. exact Hfv.
               ++ simpl. apply VA_cons with (u' := w); [unfold rho1; rewrite M.gss; reflexivity | exact Hvw | apply VA_nil].
          * intros Heq. lia.
      - (* a curried closure after [us] *)
        rewrite Hf in Hf1. injection Hf1 as E1 E2 E3; subst fv1 ar1 w1.
        split; [lia |].
        set (F := Fcons g (ft 1) [x] b Fnil).
        set (rho1 := M.set x w (def_funs F F rho rho)).
        assert (Hng : ~ In g (x :: fv :: acc)) by (inversion Hnd; auto).
        assert (Hnx : ~ In x (fv :: acc)) by (inversion Hnd as [| ? ? _ Hnd1]; inversion Hnd1; auto).
        assert (Hfv1 : M.get fv rho1 = Some (gclo B fv)).
        { unfold rho1, F. rewrite M.gso by (intros ->; apply Hnx; left; reflexivity).
          simpl. rewrite M.gso by (intros ->; apply Hng; right; left; reflexivity). exact Hgfv. }
        assert (Hva1 : Vargs (cd p) G B (rev us) acc rho1).
        { unfold rho1, F. apply Vargs_set; [simpl; apply Vargs_set; [exact Hva |] |].
          - intros Hin; apply Hng; right; right; exact Hin.
          - intros Hin; apply Hnx; right; exact Hin. }
        assert (Hfind : find_def g F = Some (ft 1, [x], b))
          by (unfold F; simpl; destruct (M.elt_eq g g); [reflexivity | congruence]).
        split.
        + intros Hlt'.
          destruct (ar - 1 - length us) as [| k'] eqn:Ek; [lia |].
          destruct (cur_go_S _ _ _ _ _ Hcur) as (g' & x' & b' & -> & Hcur' & Hnd').
          set (F' := Fcons g' (ft 1) [x'] b' Fnil).
          exists (Vfun rho1 F' g'). split.
          * exists rho, F, g, x, (Efun F' (Ehalt g')), rho1, 0.
            split; [reflexivity |]. split; [exact Hfind |]. split; [reflexivity |].
            constructor. constructor. unfold F'. simpl. rewrite M.gss. reflexivity.
          * eapply V_papk with (acc := x :: acc); eauto.
            -- rewrite length_app; simpl; lia.
            -- rewrite length_app; simpl; lia.
            -- rewrite length_app; simpl; lia.
            -- rewrite length_app; simpl. replace (ar - 1 - (length us + 1)) with k' by lia. exact Hcur'.
            -- rewrite rev_app_distr; simpl. apply VA_cons with (u' := w);
                 [unfold rho1; rewrite M.gss; reflexivity | exact Hvw | exact Hva1].
        + intros Hsat res Hres.
          assert (Hk0 : ar - 1 - length us = 0) by lia. rewrite Hk0 in Hcur.
          destruct (cur_go_0 _ _ _ _ Hcur) as (r0 & ->).
          destruct (Vargs_get _ _ _ Hva1) as (wsr & Hglr & HFr).
          assert (Hgl : get_list (rev (x :: acc)) rho1 = Some (app (rev wsr) [w])).
          { simpl. apply get_list_app; [apply get_list_rev; exact Hglr |].
            simpl. unfold rho1. rewrite M.gss. reflexivity. }
          assert (HF : Forall2 V (app us [v]) (app (rev wsr) [w])).
          { apply Forall2_app; [rewrite <- (rev_involutive us); apply Forall2_rev'; exact HFr |].
            apply List.Forall2_cons; [exact Hvw | apply List.Forall2_nil]. }
          destruct (Hcall f fv ar w0 _ _ res Hf HF ltac:(rewrite length_app; simpl; lia) Hres)
            as (xs & body & rho'' & r' & k & Hfd & Hset & Hb & HVr).
          exists r'. split; [| exact HVr].
          exists rho, F, g, x, (Eletapp r0 fv (ft ar) (rev (x :: acc)) (Ehalt r0)), rho1, (k + 0 + 1).
          split; [reflexivity |]. split; [exact Hfind |]. split; [reflexivity |].
          eapply BStep_letapp; [exact Hfv1 | exact Hgl | exact Hfd | exact Hset | exact Hb | constructor; apply M.gss].
    Qed.

    Lemma apply_partial n f fv ar w0 :
      (forall g, sim_call_at p G B n g) ->
      lookup (g_globals G) f = Some (GFun fv ar w0) ->
      forall vs ws us u', V (KPap f us) u' -> Forall2 V vs ws -> length us + length vs < ar ->
      exists r, app_chain p u' ws r /\ V (KPap f (app us vs)) r.
    Proof.
      intros Hcall Hf vs. induction vs as [| v vs IH]; intros ws us u' HV HF Hlt;
        inversion HF as [| ? w ? ws' Hvw HF']; subst.
      - exists u'. split; [constructor | rewrite app_nil_r; exact HV].
      - destruct (apply_step n f fv ar w0 us u' v w Hcall Hf HV Hvw) as (_ & Hpart & _).
        simpl in Hlt. destruct (Hpart ltac:(lia)) as (r1 & Hs & HV1).
        destruct (IH ws' (app us [v]) r1 HV1 HF' ltac:(rewrite length_app; simpl; lia)) as (r & Hc & HVr).
        exists r. split; [eapply app_chain_step; eauto |].
        rewrite <- app_assoc in HVr. exact HVr.
    Qed.

    Lemma Forall2_firstn' {A C} (R : A -> C -> Prop) n l1 l2 :
      Forall2 R l1 l2 -> Forall2 R (firstn n l1) (firstn n l2).
    Proof.
      intros H. revert n. induction H; intros [| n]; simpl; constructor; auto.
    Qed.

    Lemma Forall2_skipn' {A C} (R : A -> C -> Prop) n l1 l2 :
      Forall2 R l1 l2 -> Forall2 R (skipn n l1) (skipn n l2).
    Proof.
      intros H. revert n. induction H as [| x y l l' Hxy H IH]; intros [| n]; simpl.
      - constructor.
      - constructor.
      - constructor; auto.
      - apply IH.
    Qed.

    Lemma sim_apply_step n :
      (forall g, sim_call_at p G B n g) -> sim_apply_at p G B n -> sim_apply_at p G B (S n).
    Proof.
      intros Hcall IHa u u' vs ws r HV HF Hev.
      simpl in Hev. destruct vs as [| v vs].
      { inversion Hev; subst. inversion HF; subst. exists u'. split; [constructor | exact HV]. }
      destruct u as [| | | | | f us |]; try discriminate.
      assert (Hf : exists fv ar w0, lookup (g_globals G) f = Some (GFun fv ar w0))
        by (inversion HV; subst; eauto).
      destruct Hf as (fv & ar & w0 & Hf).
      destruct Hglob as [Hnames Hgf]. destruct (Hgf _ _ Hf) as (_ & _ & Har & _).
      unfold CEval.P in Hev. unfold CEval.P in Har. rewrite Har in Hev.
      destruct (Nat.ltb (length (app us (v :: vs))) ar) eqn:Elt.
      - inversion Hev; subst. apply Nat.ltb_lt in Elt. rewrite length_app in Elt.
        destruct (apply_partial n f fv ar w0 Hcall Hf (v :: vs) ws us u' HV HF Elt) as (r & Hc & HVr).
        exists r. auto.
      - apply Nat.ltb_ge in Elt. rewrite length_app in Elt.
        unfold res_bind in Hev. destruct (ccall p (cd p) n f (firstn ar (app us (v :: vs)))) as [r0 | |] eqn:Ec;
          try discriminate.
        destruct (apply_step n f fv ar w0 us u' v (hd (Vprim (prim_int 0)) ws) Hcall Hf HV) as (Hus & _).
        { inversion HF; subst; simpl; auto. }
        set (d := ar - length us).
        set (all := v :: vs).
        assert (Hfa : firstn ar (app us all) = app us (firstn d all)).
        { rewrite firstn_app. rewrite firstn_all2 by lia. reflexivity. }
        assert (Hsa : skipn ar (app us all) = skipn d all).
        { rewrite skipn_app. rewrite skipn_all2 by lia. reflexivity. }
        fold all in Ec, Hev. rewrite Hfa in Ec. rewrite Hsa in Hev.
        assert (Hd : 1 <= d) by (unfold d; lia).
        assert (Hdl : d <= length all) by (unfold d, all in *; simpl in *; lia).
        destruct (exists_last (l := firstn d all)) as (pre' & vl & Epre).
        { intros Heq. apply (f_equal (@length _)) in Heq. rewrite length_firstn in Heq. simpl in Heq. lia. }
        pose proof (Forall2_firstn' _ d _ _ HF) as HFpre. fold all in HFpre. rewrite Epre in HFpre.
        apply Forall2_app_inv_l in HFpre as (wpre' & wl' & HFpre' & HFl & Ewpre).
        inversion HFl as [| ? wl ? wnil Hvl Hnil]; subst. inversion Hnil; subst.
        pose proof (Forall2_skipn' _ d _ _ HF) as HFpost. fold all in HFpost.
        assert (Hlenpre' : length pre' = d - 1).
        { apply (f_equal (@length _)) in Epre. rewrite length_firstn, length_app in Epre. unfold d, all in *. simpl in *. lia. }
        destruct (apply_partial n f fv ar w0 Hcall Hf pre' wpre' us u' HV HFpre' ltac:(lia)) as (r1 & Hc1 & HV1).
        destruct (apply_step n f fv ar w0 (app us pre') r1 vl wl Hcall Hf HV1 Hvl) as (_ & _ & Hsat).
        rewrite <- app_assoc in Hsat. simpl in Hsat. rewrite <- Epre in Hsat.
        destruct (Hsat ltac:(rewrite length_app; lia) r0 Ec) as (r2 & Hs2 & HV2).
        destruct (IHa r0 r2 (skipn d all) (skipn d ws) r HV2 HFpost Hev) as (r3 & Hc3 & HV3).
        exists r3. split; [| exact HV3].
        rewrite <- (firstn_skipn d ws). rewrite Ewpre. rewrite <- app_assoc.
        eapply app_chain_app; [exact Hc1 |]. simpl. eapply app_chain_step; [exact Hs2 | exact Hc3].
    Qed.

    Lemma get_list_cons (y : var) (l : list var) (rho : M.t val) :
      get_list (y :: l) rho = match M.get y rho, get_list l rho with
                              | Some v, Some vs => Some (v :: vs) | _, _ => None end.
    Proof. reflexivity. Qed.

    Lemma aobo_cons f y y2 ys x :
      apply_one_by_one f (y :: y2 :: ys) x =
      tbind fresh (fun t => tbind (apply_one_by_one t (y2 :: ys) x)
                                  (fun C => tret (fun e => Eletapp t f (ft 1) [y] (C e)))).
    Proof. reflexivity. Qed.

    Lemma aobo_sim ys : forall f x s C s' rho u' ws r',
      apply_one_by_one f ys x s = inr (C, s') ->
      M.get f rho = Some u' -> get_list ys rho = Some ws -> app_chain p u' ws r' ->
      Forall (fun y => (y < s)%positive) ys ->
      exists rho_t, (forall y, (y < s)%positive -> M.get y rho_t = M.get y rho) /\
        forall e v k, bstep (M.set x r' rho_t) e v k -> exists k', bstep rho (C e) v k'.
    Proof.
      induction ys as [| y ys IH]; intros f x s C s' rho u' ws r' Hc Hf Hgl Hch Hys; [discriminate |].
      destruct ys as [| y2 ys2].
      - simpl in Hc. inversion Hc; subst; clear Hc.
        simpl in Hgl. destruct (M.get y rho) as [w |] eqn:Ey; [| discriminate]. inversion Hgl; subst.
        inversion Hch as [| rho0 fl g x0 b w0 ws0 rho1 v1 k1 r1 Hfd Hset Hb Hch']; subst.
        inversion Hch'; subst.
        exists rho. split; [auto |]. intros e v k Hst. exists (k1 + k + 1).
        eapply BStep_letapp; [exact Hf | simpl; rewrite Ey; reflexivity | exact Hfd | exact Hset | exact Hb | exact Hst].
      - rewrite aobo_cons, tbind_fresh in Hc. unfold tbind in Hc.
        destruct (apply_one_by_one s (y2 :: ys2) x (Pos.succ s)) as [? | [C' s2]] eqn:Ec; [discriminate |].
        unfold tret in Hc. inversion Hc; subst; clear Hc.
        rewrite get_list_cons in Hgl. destruct (M.get y rho) as [w |] eqn:Ey; [| discriminate].
        destruct (get_list (y2 :: ys2) rho) as [ws2 |] eqn:Egl; [| discriminate].
        inversion Hgl; subst; clear Hgl.
        inversion Hch as [| rho0 fl g x0 b w0 ws0 rho1 v1 k1 r1 Hfd Hset Hb Hch']; subst.
        inversion Hys as [| ? ? Hy Hys']; subst.
        assert (Hgl2 : get_list (y2 :: ys2) (M.set s v1 rho) = Some ws2).
        { rewrite <- Egl. clear -Hys'. induction (y2 :: ys2) as [| z zs IHz]; [reflexivity |].
          inversion Hys' as [| ? ? Hz Hzs]; subst. simpl. rewrite M.gso by lia. rewrite IHz by auto. reflexivity. }
        destruct (IH s x (Pos.succ s) C' s' (M.set s v1 rho) v1 ws2 r' Ec (M.gss _ _ _) Hgl2 Hch'
                    ltac:(eapply Forall_impl; [| exact Hys']; simpl; intros; lia))
          as (rho_t & Hag & Hst).
        exists rho_t. split.
        + intros z Hz. rewrite Hag by lia. rewrite M.gso by lia. reflexivity.
        + intros e v k He. destruct (Hst e v k He) as [k' Hk'].
          exists (k1 + k' + 1).
          eapply BStep_letapp; [exact Hf | simpl; rewrite Ey; reflexivity | exact Hfd | exact Hset | exact Hb | exact Hk'].
    Qed.

    Lemma tr_args_bound σ args s ys C s' :
      tr_args σ args s = inr ((ys, C), s') ->
      (forall x x', lookupN (l_vars σ) x = Some x' -> (x' < s)%positive) ->
      (s <= s')%positive /\ Forall (fun y => (y < s')%positive) ys.
    Proof.
      revert s ys C s'. induction args as [| a args IH]; intros s ys C s' H Hb; simpl in H.
      - inversion H; subst. split; [lia | constructor].
      - unfold tbind at 1 in H. destruct (tr_arg σ a s) as [? | [[y C1] s1]] eqn:E1; [discriminate |].
        unfold tbind in H. destruct (tr_args σ args s1) as [? | [[ys' C2] s2]] eqn:E2; [discriminate |].
        unfold tret in H. inversion H; subst; clear H.
        assert (Hy : (s <= s1)%positive /\ (y < s1)%positive).
        { destruct a as [x |]; simpl in E1.
          - unfold get_var, opt_to_tm in E1. destruct (lookupN (l_vars σ) x) as [x' |] eqn:Ex; [| discriminate].
            cbn in E1. inversion E1; subst. specialize (Hb _ _ Ex). lia.
          - unfold box_var in E1. rewrite tbind_fresh in E1. cbn in E1. inversion E1; subst. lia. }
        destruct (IH s1 ys' C2 s' E2 ltac:(intros; specialize (Hb _ _ H); lia)) as [Hle HF].
        split; [lia | constructor; [lia | exact HF]].
    Qed.

    Lemma sim_let_pap n f args :
      (forall g, sim_call_at p G B n g) ->
      sim_let_at p fuel0 G B (S n) (VPap f args).
    Proof.
      intros Hcall bvs σ s x bt C σ' s1 ρ κ rho w Hg Htr _ Henv Hev.
      unfold tr_let in Htr. cbv zeta in Htr.
      destruct (lookup (g_globals G) f) as [[fv ar w0 | xv] |] eqn:Ef; try (tm_inv; fail).
      simpl in Hg. rewrite Ef in Hg. rewrite andb_true_r in Hg.
      destruct Hglob as [Hnames Hgf]. destruct (Hgf _ _ Ef) as (Hfv & Hw0 & Har & Hwrap).
      cbn [ceval_let] in Hev. unfold res_bind at 1 in Hev.
      destruct (kargs ρ args) as [vs | |] eqn:Ek; try discriminate.
      unfold CEval.P in Har, Hev. rewrite Har in Hev.
      destruct (Nat.ltb (length vs) ar) eqn:Elt; [| discriminate]. injection Hev as <-.
      apply Nat.ltb_lt in Elt.
      unfold tbind at 1 in Htr. destruct (tr_args σ args s) as [? | [[ys Ca] sa]] eqn:Ea; [discriminate |].
      cbv beta iota in Htr.
      destruct (tr_args_sim _ _ _ _ _ _ _ _ _ _ _ Ea Henv Ek) as (rho_a & ws & Hle & Hag & Henva & Hgla & HF & Hst).
      destruct (env_rel_inv _ _ _ _ _ _ _ _ _ _ Henv) as (_ & _ & Hv & _ & _).
      destruct (tr_args_bound _ _ _ _ _ _ Ea ltac:(intros y y' Hy; exact (proj1 (Hv _ _ Hy)))) as [_ Hys].
      destruct (env_rel_inv _ _ _ _ _ _ _ _ _ _ Henva) as (_ & _ & _ & _ & Hgla').
      destruct (Hgla' f _ Ef) as (Hfvs & Hw0s & Hgfv & Hgw0).
      assert (Hlen : length ys = length vs)
        by (transitivity (length ws); [exact (get_list_length _ _ _ Hgla) | symmetry; exact (Forall2_length' _ _ _ HF)]).
      assert (Hpap : w0 <> fv \/ ar = 1).
      { apply orb_prop in Hg as [Hg | Hg].
        - right. apply Nat.ltb_lt in Hg. lia.
        - left. intros ->. rewrite Pos.eqb_refl in Hg. discriminate. }
      assert (HV0 : V (KPap f []) (gclo B w0)) by (eapply V_pap0; eauto; lia).
      destruct (Nat.ltb (length ys) ar) eqn:Elt'; [| tm_inv].
      destruct ys as [| y ys'].
      - (* no argument: the wrapper itself *)
        destruct vs; [| discriminate]. tm_inv.
        exists rho_a. split.
        + cbn [known_after]. eapply env_rel_alias;
            [first [exact Henva | apply env_rel_enum; exact Henva | apply env_rel_enum'; exact Henva] | exact Hw0s | exact Hgw0 | exact HV0].
        + intros e v' k Hb. exists k. apply Hst. exact Hb.
      - rewrite tbind_fresh in Htr. unfold tbind in Htr.
        destruct (apply_one_by_one w0 (y :: ys') sa (Pos.succ sa)) as [? | [C' s2]] eqn:Ec; [discriminate |].
        unfold tret in Htr. inversion Htr; subst; clear Htr.
        destruct (apply_partial n f fv ar w0 Hcall Ef vs ws [] _ HV0 HF ltac:(simpl; lia)) as (r' & Hch & HVr).
        simpl in HVr.
        destruct (aobo_sim _ _ _ _ _ _ _ _ _ r' Ec Hgw0 Hgla Hch
                    ltac:(eapply Forall_impl; [| exact Hys]; simpl; intros; lia)) as (rho_t & Hagt & Hstt).
        pose proof (mono_apply_one_by_one _ _ _ _ _ _ Ec) as Hm.
        exists (M.set sa r' rho_t). split.
        + cbn [known_after]. eapply env_rel_set with (s := sa); [| lia | lia | exact HVr].
          apply env_rel_enum. eapply env_rel_agree; [exact Henva | lia |]. intros z Hz. apply Hagt. lia.
        + intros e v' k Hb. destruct (Hstt e v' k Hb) as [k' Hk']. exists k'. apply Hst. exact Hk'.
    Qed.

    Lemma sim_let_ap n y args :
      sim_apply_at p G B n ->
      sim_let_at p fuel0 G B (S n) (VAp y args).
    Proof.
      intros Happ bvs σ s x bt C σ' s1 ρ κ rho w Hg Htr _ Henv Hev.
      unfold tr_let in Htr. cbv zeta in Htr. tm_inv.
      match goal with
      | Ey : lookupN (l_vars σ) y = Some ?y0, Ea : tr_args σ args s = inr (?ys0, ?Ca0, ?sa0),
        Ec : apply_one_by_one ?y0 ?ys0 ?sa0 (Pos.succ ?sa0) = inr (?C0, ?s20) |- _ =>
        rename y0 into y'; rename ys0 into ys; rename sa0 into sa; rename Ey into Eyv; rename Ea into Eargs;
        rename Ec into Ecv
      end.
      cbn [ceval_let] in Hev. unfold res_bind at 1 in Hev.
      destruct (kargs ρ args) as [vs | |] eqn:Ek; try discriminate.
      destruct (kfind ρ y) as [u |] eqn:Ef; [| discriminate].
      destruct (tr_args_sim _ _ _ _ _ _ _ _ _ _ _ Eargs Henv Ek) as (rho_a & ws & Hle & Hag & Henva & Hgla & HF & Hst).
      destruct (env_rel_inv _ _ _ _ _ _ _ _ _ _ Henv) as (_ & _ & Hv & _ & _).
      destruct (tr_args_bound _ _ _ _ _ _ Eargs ltac:(intros z z' Hz; exact (proj1 (Hv _ _ Hz)))) as [_ Hys].
      destruct ys as [| y1 ys']; [discriminate Ecv |].
      assert (Hnj : not_jp u = true).
      { destruct ws as [| w1 ws']; [simpl in Hgla; destruct (M.get y1 rho_a); [destruct (get_list ys' rho_a)|]; discriminate |].
        inversion HF as [| v1 ? vs' ? Hv1 HF']; subst.
        destruct u; try reflexivity. destruct n; simpl in Hev; discriminate. }
      destruct (Hv y y' Eyv) as [Hy' Hw]. destruct (Hw u Ef Hnj) as (u' & Hgu & HVu).
      destruct (Happ u u' vs ws w HVu HF Hev) as (r' & Hch & HVr).
      destruct (aobo_sim _ _ _ _ _ _ _ _ _ r' Ecv ltac:(rewrite Hag by exact Hy'; exact Hgu) Hgla Hch
                  ltac:(eapply Forall_impl; [| exact Hys]; simpl; intros; lia)) as (rho_t & Hagt & Hstt).
      pose proof (mono_apply_one_by_one _ _ _ _ _ _ Ecv) as Hm.
      exists (M.set sa r' rho_t). split.
      + cbn [known_after]. eapply env_rel_set with (s := sa); [| lia | lia | exact HVr].
        apply env_rel_enum. eapply env_rel_agree; [exact Henva | lia |]. intros z Hz. apply Hagt. lia.
      + intros e v' k Hb. destruct (Hstt e v' k Hb) as [k' Hk']. exists k'. apply Hst. exact Hk'.
    Qed.
  End Step.

  (** *** Constructors with scalar fields *)

  Definition not_uset (c : code) : Prop :=
    match c with CUset _ _ _ _ | CSset _ _ _ _ _ _ => False | _ => True end.

  Lemma flush_shape σ s F σf s1 :
    flush G σ s = inr ((F, σf), s1) -> σf = with_pending σ [].
  Proof.
    unfold flush. intros H. unfold tbind at 1 in H.
    destruct (_ (rev (l_pending σ)) s) as [? | [C s2]]; [discriminate |].
    unfold tret in H. inversion H; reflexivity.
  Qed.

  Lemma with_pending_nil σ : l_pending σ = [] -> with_pending σ [] = σ.
  Proof. destruct σ; simpl; intros ->; reflexivity. Qed.

  Lemma tr_code_flush σ k s e s' :
    tr_code G σ k s = inr (e, s') -> not_uset k ->
    exists F s1 e0, flush G σ s = inr ((F, with_pending σ []), s1) /\ e = F e0 /\
                    tr_code G (with_pending σ []) k s1 = inr (e0, s').
  Proof.
    intros Htr Hk. destruct k; try contradiction; simpl in Htr |- *;
      unfold tbind at 1 in Htr;
      destruct (flush G σ s) as [? | [[F σf] s1]] eqn:Ef; try discriminate;
      pose proof (flush_shape _ _ _ _ _ Ef) as ->;
      cbv beta iota in Htr;
      unfold tbind at 1 in Htr;
      match type of Htr with (match ?m with _ => _ end) = _ => destruct m as [? | [e0 s2]] eqn:Ei; [discriminate |] end;
      unfold tret in Htr; inversion Htr; subst; clear Htr;
      exists F, s1, e0; (split; [reflexivity | split; [reflexivity |]]);
      unfold tbind at 1; rewrite flush_nil by reflexivity; cbv beta iota;
      unfold tbind at 1; rewrite Ei; reflexivity.
  Qed.

  Definition sc_rel (scs : list (N * var)) (sc : list (N * kval)) (rho : M.t val) : Prop :=
    Forall2 (fun '(k, y) '(k2, w) => k = k2 /\ exists w', M.get y rho = Some w' /\ V w w') scs sc.

  (** The last write of a key, in both lists. *)
  Lemma sc_lookup scs sc rho key y :
    sc_rel scs sc rho -> lookupN (rev scs) key = Some y ->
    exists w w', kassoc (rev sc) key = Some w /\ M.get y rho = Some w' /\ V w w'.
  Proof.
    intros H. assert (Hr : sc_rel (rev scs) (rev sc) rho) by (apply Forall2_rev'; exact H).
    clear H. revert Hr. generalize (rev scs), (rev sc). clear scs sc.
    intros scs sc. induction 1 as [| [k y0] [k2 w] scs sc Hh Ht IH]; simpl; [discriminate |].
    destruct Hh as [<- (w' & Hg & HV)].
    destruct (N.eqb key k); intros H; [inversion H; subst; eauto | eauto].
  Qed.

  Lemma flush_fields lay objv ws objs scs sc rho base s fields s' :
    tmap (fun f => match f with
                   | FObject i _ => opt_to_tm "object field" (nth_error objv (N.to_nat i))
                   | FUSize i => opt_to_tm "usize field not written" (lookupN (rev scs) i)
                   | FScalar _ off _ => opt_to_tm "scalar field not written" (lookupN (rev scs) (base + off))
                   | _ => tfail "erased field in a layout"
                   end) lay s = inr (fields, s') ->
    get_list objv rho = Some ws -> Forall2 V objs ws -> sc_rel scs sc rho ->
    exists fvs, get_list fields rho = Some fvs /\ Vfields (cd p) G B objs sc base lay fvs.
  Proof.
    revert s fields. induction lay as [| f lay IH]; intros s fields Htm Hg HF Hsc.
    - simpl in Htm. inversion Htm; subst. exists []. split; [reflexivity | constructor].
    - simpl in Htm. tm_inv.
      all: try (match goal with H : tfail _ _ = inr _ |- _ => discriminate H end).
      all: match goal with Et : tmap _ _ _ = inr _ |- _ => destruct (IH _ _ Et Hg HF Hsc) as (fvs & Hgl & Hvf) end.
      + match goal with Eo : nth_error objv _ = Some ?y |- _ =>
          destruct (get_list_nth _ _ _ _ _ Hg Eo) as (w & Hw & Hy) end.
        destruct (Forall2_nth_r _ _ _ _ _ HF Hw) as (o & Ho & HV).
        exists (w :: fvs). split; [simpl; rewrite Hy, Hgl; reflexivity | eapply VF_obj; eauto].
      + match goal with Eo : lookupN (rev scs) _ = Some ?y |- _ =>
          destruct (sc_lookup _ _ _ _ _ Hsc Eo) as (w & w' & Hk & Hy & HV) end.
        exists (w' :: fvs). split; [simpl; rewrite Hy, Hgl; reflexivity | eapply VF_usize; eauto].
      + match goal with Eo : lookupN (rev scs) _ = Some ?y |- _ =>
          destruct (sc_lookup _ _ _ _ _ Hsc Eo) as (w & w' & Hk & Hy & HV) end.
        exists (w' :: fvs). split; [simpl; rewrite Hy, Hgl; reflexivity | eapply VF_scalar; eauto].
  Qed.

  (** The state between the allocation of [x] with scalar fields and its
      emission: the λANF environment is the one before the allocation. *)
  Definition pend_inv bvs (σp : lenv) (sp : positive) (ρp : kenv) (κp : list (N * string))
             (rho : M.t val) (x : N) (x' : var) (ci : ctor_info) (objs : list kval)
             (sc : list (N * kval)) (objv : list var) (scs : list (N * var)) : Prop :=
    exists σ0 s0 ρ0 κ0 bt cinf ws,
      env_rel bvs σ0 s0 ρ0 κ0 rho /\
      σp = with_pending (with_known (with_var (with_enum σ0 x bt) x x') x (ci_name ci))
                        [(x, (ci_name ci, objv, scs))] /\
      κp = (x, ci_name ci) :: κ0 /\
      (s0 <= x')%positive /\ (x' < sp)%positive /\
      (forall z, z <> x -> kfind ρp z = kfind ρ0 z) /\ kfind ρp x = Some (KCtor ci objs sc) /\
      lookup (cd_ctors (cd p)) (ci_name ci) = Some cinf /\
      get_list objv rho = Some ws /\ Forall2 V objs ws /\ sc_rel scs sc rho.

  Lemma env_rel_kfind bvs σ s ρ ρ' κ rho :
    env_rel bvs σ s ρ κ rho -> (forall z, kfind ρ' z = kfind ρ z) -> env_rel bvs σ s ρ' κ rho.
  Proof.
    intros H Hf. destruct H as [σ s ρ κ rho Hp Hk Hv Hj Hg]. constructor; auto.
    - intros y y' Hy. destruct (Hv y y' Hy) as [Hlt Hw]. split; auto. intros w Hfw. rewrite Hf in Hfw. auto.
    - intros j j' m Hjm. destruct (Hj j j' m Hjm) as [Hlt Hjp]. split; auto. intros ρj κj pps body Hfj.
      rewrite Hf in Hfj. auto.
  Qed.

  Lemma flush_pend bvs σp sp ρp κp rho x x' ci objs sc objv scs F σf s1 :
    pend_inv bvs σp sp ρp κp rho x x' ci objs sc objv scs ->
    flush G σp sp = inr ((F, σf), s1) ->
    exists rho', env_rel bvs σf s1 ρp κp rho' /\
      forall e v k, bstep rho' e v k -> bstep rho (F e) v k.
  Proof.
    intros (σ0 & s0 & ρ0 & κ0 & bt & cinf & ws & Henv & -> & -> & Hs0 & Hsp & Hz & Hx & Hc & Hgl & HF & Hsc) Hfl.
    pose proof (flush_shape _ _ _ _ _ Hfl) as Hσf.
    pose proof (mono_flush _ _ _ _ _ Hfl) as Hm.
    unfold flush in Hfl. cbn [l_pending with_pending rev app] in Hfl.
    tm_inv.
    match goal with E0 : get_ctor G (ci_name ci) _ = inr (?c0, _) |- _ =>
      unfold get_ctor, opt_to_tm in E0; rewrite Hcd, Hc in E0; cbn in E0; injection E0 as Ec0 Es0; subst c0 end.
    match goal with Eo : lookupN (l_vars _) x = Some ?v0 |- _ =>
      simpl in Eo; rewrite N.eqb_refl in Eo; injection Eo as Ev0; subst v0 end.
    match goal with Et : tmap _ (c_layout cinf) _ = inr (?fields, _) |- _ =>
      destruct (flush_fields _ _ _ _ _ _ _ (c_size cinf + c_usize cinf) _ _ _ Et Hgl HF Hsc) as (fvs & Hfv & Hvf)
    end.
    exists (M.set x' (Vconstr (c_tag cinf) fvs) rho). split.
    - destruct (env_rel_inv _ _ _ _ _ _ _ _ _ _ Henv) as (Hp0 & _ & _ & _ & _).
      match goal with |- env_rel _ ?σx _ _ _ _ =>
        replace σx with (with_known (with_var (with_enum σ0 x bt) x x') x (ci_name ci))
          by (try subst σf; destruct σ0; simpl in *; subst; destruct bt; reflexivity) end.
      apply env_rel_known.
      eapply env_rel_kfind; [eapply env_rel_set with (s := s0); [apply env_rel_enum; exact Henv | lia | lia |] |].
      + eapply V_ctor; [exact Hc | exact Hvf].
      + intros z. simpl. destruct (N.eqb z x) eqn:Ezx.
        * apply N.eqb_eq in Ezx. subst z. exact Hx.
        * apply N.eqb_neq in Ezx. apply Hz. exact Ezx.
    - intros e v k Hb. eapply BStep_constr; [exact Hfv | reflexivity | exact Hb].
  Qed.

  Lemma pend_scalar bvs σp sp ρp κp rho x x' ci objs sc objv scs y y' key ρ'' :
    pend_inv bvs σp sp ρp κp rho x x' ci objs sc objv scs ->
    lookupN (l_vars σp) y = Some y' ->
    kset_scalar ρp x y key = Ok ρ'' ->
    pend_inv bvs (add_scalar σp x key y') sp ρ'' κp rho x x' ci objs (app sc [(key, match kfind ρp y with Some w => w | None => KErased end)])
             objv (app scs [(key, y')]).
  Proof.
    intros (σ0 & s0 & ρ0 & κ0 & bt & cinf & ws & Henv & -> & -> & Hs0 & Hsp & Hz & Hx & Hc & Hgl & HF & Hsc) Hy Hk.
    unfold kset_scalar in Hk. rewrite Hx in Hk.
    destruct (kfind ρp y) as [wy |] eqn:Ey; [| discriminate].
    assert (Hwy : (exists m, wy = KNum m) \/ (exists ind m, wy = KEnum ind m))
      by (destruct wy; try discriminate; eauto).
    assert (Hρ : ρ'' = (x, KCtor ci objs (app sc [(key, wy)])) :: ρp)
      by (destruct Hwy as [[? ->] | [? [? ->]]]; inversion Hk; reflexivity).
    subst ρ''. clear Hk.
    assert (Hyx : y <> x) by (intros ->; rewrite Hx in Ey; inversion Ey; subst; destruct Hwy as [[? ?] | [? [? ?]]]; discriminate).
    simpl in Hy. apply N.eqb_neq in Hyx as Hyx'. rewrite Hyx' in Hy.
    destruct (env_rel_inv _ _ _ _ _ _ _ _ _ _ Henv) as (_ & _ & Hv & _ & _).
    assert (Hy0 : lookupN (l_vars σ0) y = Some y') by (destruct bt; exact Hy).
    destruct (Hv y y' Hy0) as [Hy' Hw]. rewrite <- (Hz y Hyx) in Hw.
    destruct (Hw wy Ey ltac:(destruct Hwy as [[? ->] | [? [? ->]]]; reflexivity)) as (w' & Hgw & HVw).
    exists σ0, s0, ρ0, κ0, bt, cinf, ws.
    split; [exact Henv |].
    split; [unfold add_scalar; simpl; rewrite N.eqb_refl; reflexivity |].
    split; [reflexivity |].
    split; [exact Hs0 |]. split; [exact Hsp |].
    split; [intros z Hzx; simpl; apply N.eqb_neq in Hzx; rewrite Hzx; apply Hz; apply N.eqb_neq; exact Hzx |].
    split; [simpl; rewrite N.eqb_refl; reflexivity |].
    split; [exact Hc |]. split; [exact Hgl |]. split; [exact HF |].
    apply Forall2_app; [exact Hsc |]. constructor; [| constructor]. split; [reflexivity |]. eauto.
  Qed.

  Lemma pending_sim n :
    (forall c, sim_code_at p fuel0 G B n c) ->
    forall k m bvs σp sp ρp κp rho x x' ci objs sc objv scs ek s' v,
      pend_inv bvs σp sp ρp κp rho x x' ci objs sc objv scs ->
      gval_refs_in G bvs k = true ->
      tr_code G σp k sp = inr (ek, s') ->
      ceval_code p (cd p) m ρp κp k = Ok v -> m <= n ->
      exists v' kk, bstep rho ek v' kk /\ V v v'.
  Proof.
    intros HSn k. induction k as [x0 bt0 v0 k IHk | j ps b IHb k IHk | j args | x0 alts | x0 | | z i y k IHk | z m0 off y t k IHk];
      intros m bvs σp sp ρp κp rho x x' ci objs sc objv scs ek s' v Hinv Hg Htr Hev Hle.
    all: try (destruct (tr_code_flush σp _ sp ek s' Htr I) as (F & s1 & e0 & Hfl & -> & Htr0);
              destruct (flush_pend _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Hinv Hfl) as (rho' & Henv' & Hctx);
              pose proof (proj1 (ceval_mono p (cd p) m n Hle) _ _ _ _ Hev) as Hev';
              match goal with |- exists _ _, bstep _ _ _ _ /\ _ =>
                destruct (HSn _ _ _ _ _ _ _ _ _ _ Hg Htr0 Henv' Hev') as (v' & kk & Hb & HV);
                exists v', kk; split; [apply Hctx; exact Hb | exact HV]
              end).
    - (* uset *)
      pose proof Hinv as Hinv0. destruct Hinv0 as (σ0 & s0 & ρ0 & κ0 & bt & cinf & ws & Henv & Hσ & Hκ & Hrest).
      simpl in Htr. destruct (is_pending σp z) eqn:Ep; [| discriminate].
      assert (Hzx : z = x).
      { unfold is_pending in Ep. rewrite Hσ in Ep. simpl in Ep.
        destruct (N.eqb z x) eqn:E; [apply N.eqb_eq; exact E | discriminate]. }
      subst z.
      unfold tbind at 1 in Htr. unfold get_var, opt_to_tm in Htr.
      destruct (lookupN (l_vars σp) y) as [y' |] eqn:Ey; [| discriminate]. cbv beta iota in Htr.
      destruct m as [| m]; [discriminate |]. simpl in Hev. unfold res_bind in Hev.
      destruct (kset_scalar ρp x y i) as [ρ'' | |] eqn:Ek; try discriminate.
      pose proof (pend_scalar _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Hinv Ey Ek) as Hinv2.
      simpl in Hg.
      exact (IHk _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Hinv2 Hg Htr Hev ltac:(lia)).
    - (* sset *)
      pose proof Hinv as Hinv0. destruct Hinv0 as (σ0 & s0 & ρ0 & κ0 & bt & cinf & ws & Henv & Hσ & Hκ & Hrest).
      simpl in Htr. destruct (is_pending σp z) eqn:Ep; [| discriminate].
      assert (Hzx : z = x).
      { unfold is_pending in Ep. rewrite Hσ in Ep. simpl in Ep.
        destruct (N.eqb z x) eqn:E; [apply N.eqb_eq; exact E | discriminate]. }
      subst z.
      unfold tbind at 1 in Htr. unfold get_var, opt_to_tm in Htr.
      destruct (lookupN (l_vars σp) y) as [y' |] eqn:Ey; [| discriminate]. cbv beta iota in Htr.
      destruct m as [| m]; [discriminate |]. simpl in Hev. unfold res_bind in Hev.
      destruct (kset_scalar ρp x y (m0 + off)) as [ρ'' | |] eqn:Ek; try discriminate.
      pose proof (pend_scalar _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Hinv Ey Ek) as Hinv2.
      simpl in Hg.
      exact (IHk _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Hinv2 Hg Htr Hev ltac:(lia)).
  Qed.

  Lemma sim_scalar n x bt ci args k :
    (ci_usize ci <> 0 \/ ci_ssize ci <> 0)%N ->
    (forall c, sim_code_at p fuel0 G B n c) ->
    sim_code_at p fuel0 G B (S n) (CLet x bt (VCtor ci args) k).
  Proof.
    intros Hsc HSn bvs σ s e s' ρ κ rho v Hg Htr Henv Hev.
    destruct (env_rel_inv _ _ _ _ _ _ _ _ _ _ Henv) as (Hp & _ & _ & _ & _).
    tr_code_unfold Htr Hp. tm_inv.
    (* the branch without scalars is excluded *)
    all: try (match goal with Em : (_ && _)%bool = true |- _ =>
                apply andb_prop in Em as [Eu Es]; apply N.eqb_eq in Eu, Es;
                exfalso; destruct Hsc; contradiction end).
    match goal with Ec : get_ctor G (ci_name ci) s = inr (?c0, ?s3) |- _ =>
      unfold get_ctor, opt_to_tm in Ec;
      destruct (lookup (cd_ctors (g_cd G)) (ci_name ci)) as [c1 |] eqn:Ec1; [| discriminate Ec];
      cbn in Ec; injection Ec as Ec0 Es3; subst c0 s3; rename c1 into cinf
    end.
    rewrite Hcd in Ec1.
    match goal with
    | Ea : tr_args σ args s = inr (?ys0, ?Ca0, ?sa0), Ek : tr_code _ _ k _ = inr (?ek0, _) |- _ =>
      rename ys0 into ys; rename Ca0 into Ca; rename sa0 into sa; rename Ea into Eargs; rename Ek into Ek0
    end.
    simpl in Hev. unfold res_bind at 1 in Hev.
    destruct n as [| n]; [discriminate |].
    destruct (ceval_let p (cd p) (S n) ρ κ bt (VCtor ci args)) as [w | |] eqn:Ew; try discriminate.
    cbn [ceval_let] in Ew. unfold res_bind in Ew.
    destruct (kargs ρ args) as [vs | |] eqn:Ekargs; try discriminate.
    destruct (N.eqb (N.of_nat (length vs)) (ci_size ci)); [| discriminate]. injection Ew as <-.
    destruct (tr_args_sim _ _ _ _ _ _ _ _ _ _ _ Eargs Henv Ekargs) as (rho_a & ws & Hle & Hag & Henva & Hgla & HF & Hst).
    simpl in Hg. rename Hg into Hgk.
    assert (Hinv : pend_inv bvs
                     (with_pending (with_known (with_var (with_enum σ x bt) x sa) x (ci_name ci))
                                   ((x, (ci_name ci, ys, [])) :: l_pending (with_known (with_var (with_enum σ x bt) x sa) x (ci_name ci))))
                     (Pos.succ sa) ((x, KCtor ci vs []) :: ρ) (known_after x (VCtor ci args) κ) rho_a
                     x sa ci vs [] ys []).
    { exists σ, sa, ρ, κ, bt, cinf, ws.
      split; [exact Henva |].
      split; [destruct bt; simpl; rewrite Hp; reflexivity |].
      split; [reflexivity |]. split; [lia |]. split; [lia |].
      split; [intros z Hz; simpl; apply N.eqb_neq in Hz; rewrite Hz; reflexivity |].
      split; [simpl; rewrite N.eqb_refl; reflexivity |].
      split; [exact Ec1 |]. split; [exact Hgla |]. split; [exact HF | constructor]. }
    destruct (pending_sim (S n) HSn k (S n) _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Hinv Hgk Ek0 Hev ltac:(lia))
      as (v' & kk & Hb & HV).
    exists v', kk. split; [apply Hst; exact Hb | exact HV].
  Qed.
End SimLemmas.

(** ** The induction on the fuel *)

Section Induction.
  Variables (p : program) (fuel0 : nat) (G : genv) (B : fundefs) (gb : positive).
  Hypothesis Hcd : g_cd G = cd p.
  Hypothesis Hglob : glob_facts p G B gb.
  Hypothesis Hdecl : decl_facts p G B gb.
  Hypothesis Hctors : names_nodup (map fst (cd_ctors (cd p))) = true.
  Hypothesis Hinds : inds_ok (cd p) = true.
  Hypothesis Hbuiltins : H_builtins p fuel0 G B.

  Lemma Sim_0 : Sim p fuel0 G B 0.
  Proof.
    repeat split.
    - intros c bvs σ s e s' ρ κ rho v _ _ _ Hev. discriminate.
    - intros v bvs σ s x bt C σ' s1 ρ κ rho w _ _ _ _ Hev. discriminate.
    - intros f fv ar w vs ws r _ _ _ Hev. discriminate.
    - intros u u' vs ws r _ _ Hev. discriminate.
  Qed.

  Lemma Sim_step n : Sim p fuel0 G B n -> Sim p fuel0 G B (S n).
  Proof.
    intros HS. pose proof HS as [Hc [Hl [Hcall Happ]]].
    assert (Hop : forall i y, sim_let_at p fuel0 G B (S n) (VOproj i y)) by (intros; apply sim_let_oproj; auto).
    assert (Hup : forall i y, sim_let_at p fuel0 G B (S n) (VUproj i y)) by (intros; apply sim_let_uproj; auto).
    assert (Hsp : forall m off y, sim_let_at p fuel0 G B (S n) (VSproj m off y)) by (intros; apply sim_let_sproj; auto).
    assert (Hpap : forall f args, sim_let_at p fuel0 G B (S n) (VPap f args))
      by (intros; eapply sim_let_pap; eauto).
    assert (Hap : forall y args, sim_let_at p fuel0 G B (S n) (VAp y args))
      by (intros; eapply sim_let_ap; eauto).
    assert (Happ' : sim_apply_at p G B (S n)) by (eapply sim_apply_step; eauto).
    assert (Hlet : forall v, sim_let_at p fuel0 G B (S n) v).
    { intros v. destruct v.
      - eapply sim_let_lit; eauto.
      - eapply sim_let_str; eauto.
      - eapply sim_let_lit; eauto 7.
      - eapply sim_let_lit; eauto 7.
      - eapply sim_let_lit; eauto 7.
      - eapply sim_let_lit; eauto 7.
      - eapply sim_let_lit; eauto 7.
      - apply sim_let_erased; auto.
      - destruct (N.eqb (ci_usize ci) 0) eqn:Eu; [destruct (N.eqb (ci_ssize ci) 0) eqn:Es |].
        + apply sim_let_ctor; auto; apply N.eqb_eq; auto.
        + (* scalar fields: the allocation is pending, excluded by [l_pending σ' = []] *)
          intros bvs σ s x bt C σ' s1 ρ κ rho w _ Htr Hp' _ _.
          unfold tr_let in Htr. cbv zeta in Htr. tm_inv; rewrite ?Eu, ?Es in *; simpl in *; try discriminate.
        + intros bvs σ s x bt C σ' s1 ρ κ rho w _ Htr Hp' _ _.
          unfold tr_let in Htr. cbv zeta in Htr. tm_inv; rewrite ?Eu, ?Es in *; simpl in *; try discriminate.
      - apply Hop.
      - apply Hup.
      - apply Hsp.
      - destruct (lookup (g_globals G) f) as [[fv ar w | x] |] eqn:Ef.
        + apply sim_let_fap; auto; [exact (proj2 Hbuiltins) | rewrite Ef; discriminate].
        + eapply sim_let_val; eauto.
        + apply sim_let_fap; auto; [exact (proj2 Hbuiltins) | rewrite Ef; discriminate].
      - apply Hpap.
      - apply Hap. }
    split; [| split; [exact Hlet | split]].
    - intros c. destruct c.
      + destruct v; try (apply sim_let_code; auto; intros ? ? Heq; discriminate Heq).
        destruct (N.eqb (ci_usize ci) 0) eqn:Eu; [destruct (N.eqb (ci_ssize ci) 0) eqn:Es |].
        * apply sim_let_code; auto. intros ? ? Heq; inversion Heq; subst. split; apply N.eqb_eq; auto.
        * apply sim_scalar; auto. right. apply N.eqb_neq; auto.
        * apply sim_scalar; auto. left. apply N.eqb_neq; auto.
      + apply sim_jp; auto.
      + apply sim_jmp; auto.
      + apply sim_cases; auto.
      + apply sim_ret; auto.
      + apply sim_unreach.
      + apply sim_uset.
      + apply sim_sset.
    - intros f. destruct (ip_decl (CEval.P p) f) eqn:Ed.
      + eapply sim_call_decl; eauto. congruence.
      + apply (proj1 Hbuiltins); auto.
    - exact Happ'.
  Qed.

  Lemma Sim_all n : Sim p fuel0 G B n.
  Proof. induction n; [apply Sim_0 | apply Sim_step; auto]. Qed.
End Induction.

(** ** The values and the entry *)

Section Top.
  Variables (p : program) (fuel : nat) (G : genv) (B : fundefs) (gb : positive).
  Hypothesis Hcd : g_cd G = cd p.
  Hypothesis Hglob : glob_facts p G B gb.
  Hypothesis Hdecl : decl_facts p G B gb.
  Hypothesis HS : forall n, Sim p fuel G B n.
  Notation env_rel := (env_rel (cd p) G B (value_of p fuel)).
  Notation bstep := (bstep_e (pr p) (cenv p)).

  Lemma main_sim vs bvs main :
    main_rel p G gb vs bvs main ->
    forall rho ws v,
      env_rel bvs lenv0 gb [] [] rho ->
      ceval_values p (cd p) fuel vs = Ok ws ->
      ceval_decl p (cd p) fuel (prog_entry p) = Ok v ->
      exists v' k, bstep rho main v' k /\ V (cd p) G B v v'.
  Proof.
    induction 1 as [bvs x Hx Hm | bvs fv w r Hf | bvs fv ar w Hf Hw | c vs bvs x nm rt body tmp ec s1 rest Hx Hd Hgr Hle Htr Hrest IH];
      intros rho ws v Henv Hvals Hentry.
    - (* the entry is a value *)
      destruct (env_rel_inv _ _ _ _ _ _ _ _ _ _ Henv) as (_ & _ & _ & _ & Hgl).
      destruct (Hgl _ _ Hx) as (_ & Hval). destruct (Hval Hm) as (w & w' & Hw & Hget & HV).
      unfold value_of in Hw. rewrite Hentry in Hw. inversion Hw; subst.
      exists w', 0. split; auto. constructor. exact Hget.
    - (* the entry is a function of no argument *)
      destruct (env_rel_inv _ _ _ _ _ _ _ _ _ _ Henv) as (_ & _ & _ & _ & Hgl).
      destruct (Hgl _ _ Hf) as (_ & _ & Hgf & _).
      unfold ceval_decl in Hentry.
      destruct (ip_decl (CEval.P p) (prog_entry p)) as [[nm ps rt body | ] |] eqn:Ed; try discriminate.
      destruct (Hdecl _ _ _ _ _ _ _ _ Ed Hf) as (Har & _).
      destruct ps; [| simpl in Har; discriminate Har].
      destruct (proj1 (proj2 (proj2 (HS (S fuel)))) (prog_entry p) fv 0 w [] [] v Hf (@List.Forall2_nil _ _ _) eq_refl)
        as (xs & b & rho'' & v' & k & Hfd & Hset & Hb & HV).
      { cbn [ccall]. rewrite Ed. simpl. exact Hentry. }
      exists v', (k + 0 + 1). split; auto.
      eapply BStep_letapp; [exact Hgf | reflexivity | exact Hfd | exact Hset | exact Hb |].
      constructor. rewrite M.gss. reflexivity.
    - (* the entry has parameters: its curried closure *)
      destruct (env_rel_inv _ _ _ _ _ _ _ _ _ _ Henv) as (_ & _ & _ & _ & Hgl).
      destruct (Hgl _ _ Hf) as (_ & _ & _ & Hgw).
      unfold ceval_decl in Hentry.
      destruct (ip_decl (CEval.P p) (prog_entry p)) as [[nm ps rt body | ] |] eqn:Ed; try discriminate.
      destruct (Hdecl _ _ _ _ _ _ _ _ Ed Hf) as (Har & _).
      destruct ps; [simpl in Har; discriminate Har |]. injection Hentry as <-.
      eexists _, 0. split; [constructor; exact Hgw |].
      eapply V_pap0; [exact Hf | lia | destruct Hw as [Hw | Hw]; [left; exact Hw | right; lia]].
    - (* a value, then the rest *)
      simpl in Hvals. res_inv Hvals.
      match goal with Ec : ceval_decl _ _ _ c = Ok ?wv |- _ => rename Ec into Ewc; rename wv into wc end.
      unfold ceval_decl in Ewc. rewrite Hd in Ewc.
      set (F := Fcons tmp (ft 0) [] ec Fnil).
      set (rho1 := def_funs F F rho rho).
      assert (Henv1 : env_rel bvs lenv0 (Pos.succ tmp) [] [] rho1).
      { eapply env_rel_agree; [exact Henv | lia |]. intros y Hy. unfold rho1, F. simpl. rewrite M.gso by lia. reflexivity. }
      destruct (proj1 (HS fuel) body bvs lenv0 (Pos.succ tmp) ec s1 [] [] rho1 _ Hgr Htr Henv1 Ewc)
        as (w' & k & Hb & HV).
      destruct (env_rel_inv _ _ _ _ _ _ _ _ _ _ Henv) as (_ & _ & _ & _ & Hgl).
      destruct (Hglob) as [Hnames Hgf]. destruct (Hgf _ _ Hx) as (Hxlt & Hxnf & Hxinj & _).
      assert (Henv2 : env_rel (c :: bvs) lenv0 gb [] [] (M.set x w' rho1)).
      { constructor; simpl; auto; try (intros; discriminate).
        intros f gi Hfg. specialize (Hgl f gi Hfg). destruct gi as [fv ar w0 | y].
        - destruct Hgl as (H1 & H2 & H3 & H4).
          destruct (Hgf _ _ Hfg) as (Hs1 & Hs2 & _).
          assert (fv <> x) by (intros ->; apply Hxnf; exact Hs1).
          assert (w0 <> x) by (intros ->; apply Hxnf; exact Hs2).
          repeat split; auto; rewrite M.gso by auto; unfold rho1, F; simpl; rewrite M.gso by lia; auto.
        - destruct Hgl as (Hylt & Hyv). split; auto. intros Hm.
          destruct (String.eqb f c) eqn:Efc.
          + apply bs_eqb_eq in Efc; subst f. rewrite Hx in Hfg. inversion Hfg; subst.
            exists wc, w'. split; [| split; [rewrite M.gss; reflexivity | exact HV]].
            unfold value_of, ceval_decl. rewrite Hd. exact Ewc.
          + simpl in Hm. rewrite Efc in Hm. simpl in Hm. destruct (Hyv Hm) as (w1 & w1' & ? & ? & ?).
            assert (y <> x) by (intros ->; rewrite (proj2 (bs_eqb_eq f c) (Hxinj _ Hfg)) in Efc; discriminate Efc).
            exists w1, w1'. split; [assumption |]. split; [| assumption].
            rewrite M.gso by auto. unfold rho1, F; simpl. rewrite M.gso by lia. assumption. }
      destruct (IH _ _ _ Henv2 eq_refl Hentry) as (v' & k' & Hr & HV').
      exists v', (k + k' + 1). split; auto.
      apply BStep_fun. eapply BStep_letapp;
        [ unfold F; simpl; rewrite M.gss; reflexivity
        | reflexivity
        | unfold F; simpl; destruct (M.elt_eq tmp tmp); [reflexivity | congruence]
        | reflexivity | exact Hb | exact Hr ].
  Qed.
End Top.

(** ** The main theorem *)

Theorem lambdapure_to_anf_correct (p : program) (G : genv) (B : fundefs) env e prs main fuel v :
  wf_prog p = true ->
  to_anf p = inr ((env, e), prs) ->
  e = Efun B main ->
  tr_facts p G B main ->
  H_builtins p fuel G B ->
  ceval_prog fuel p = Ok v ->
  exists v' k, bstep_e (pr p) (cenv p) (M.empty _) e v' k /\ V (cd p) G B v v'.
Proof.
  intros Hwf Hto -> (Hcd & gb & Hglob & Hdecl & Hmain) Hb Hrun.
  assert (Hinds : inds_ok (cd p) = true).
  { unfold wf_prog in Hwf. apply andb_prop in Hwf as [_ Hwf]. exact Hwf. }
  assert (Hctors : names_nodup (map fst (cd_ctors (cd p))) = true).
  { unfold wf_prog in Hwf. apply andb_prop in Hwf as [Hwf _]. apply andb_prop in Hwf as [Hwf _].
    apply andb_prop in Hwf as [_ Hwf]. exact Hwf. }
  unfold ceval_prog, ceval_program in Hrun. res_inv Hrun.
  assert (HS : forall n, Sim p fuel G B n) by (intros n; eapply Sim_all; eauto).
  match goal with Ev : ceval_values _ _ _ _ = Ok ?ws, Ee : ceval_decl _ _ _ _ = Ok _ |- _ =>
    destruct (main_sim p fuel G B gb Hglob Hdecl HS _ _ _ Hmain _ ws v
                ltac:(eapply env_rel_block; eauto) Ev Ee) as (v' & k & Hst & HV)
  end.
  exists v', k. split; auto. constructor. exact Hst.
Qed.
