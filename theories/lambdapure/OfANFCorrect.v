(** * Correctness of the print step [OfANF.of_anf]

    From λANF's big-step semantics [bstep_e] to the λpure interpreter
    [eval_decl] of [Eval.v]: the converse of [lambdapure_to_anf_correct]
    ([Correct.v]), at the layout that [of_anf] chooses.

    - [W] relates a λANF value to a λpure value: a constructor value to an
      object whose index is that of [ci_of] with related fields, or (no
      fields) to the scalar of that index; a primitive integer to [INum]; a
      function of the hoisted block to the closure [IPap (fun_name f) []].
    - [Renv] relates the environments: a variable [x] that is not a
      function of the block is [Npos x] with a related value; a function
      [f] of the block is [Vfun empty B0 f] in λANF and, when the term uses
      it as a value, [Npos f] is bound to its closure in λpure.
    - The simulation goes by induction on the [bstep_e] derivation, one
      lemma per construct. The fuel of λpure is existential; a result is
      stable from some fuel on ([evals]), so that no monotonicity lemma of
      the interpreter is needed.

    The restriction [no_triv]: the term has no constructor, projection or
    case of the four trivial structures ([is_dec]); the general theorem
    with the renaming of [of_exp] is in [OfANFTriv.v]. *)

From Stdlib Require Import List NArith ZArith Bool Lia.
From MetaRocq.Utils Require Import bytestring ReflectEq.
From CertiRocq.Common Require Import AstCommon Pipeline_utils.
From CertiRocq.LambdaANF Require Import term eval identifiers map_util List_util term_util toplevel.
From Peregrine.lambdapure Require Import Syntax Eval OfANF OfANFFacts.

Import ListNotations.
Local Open Scope list_scope.

(** ** Conditions on the term *)

(** A property of every constructor tag of the term: [Q c (Some n)] for a
    constructor application [Econstr x c ys] with [n = length ys], [Q c None]
    for the tag of a projection and of a [case] alternative. *)
Fixpoint ctags_ok (Q : ctor_tag -> option nat -> Prop) (e : exp) : Prop :=
  match e with
  | Econstr _ c ys k => Q c (Some (length ys)) /\ ctags_ok Q k
  | Ecase _ alts =>
    (fix go (l : list (ctor_tag * exp)) : Prop :=
       match l with
       | [] => True
       | (c, k) :: l => Q c None /\ ctags_ok Q k /\ go l
       end) alts
  | Eproj _ c _ _ k => Q c None /\ ctags_ok Q k
  | Eletapp _ _ _ _ k => ctags_ok Q k
  | Efun fds k => ctags_ok Q k
  | Eprim_val _ _ k => ctags_ok Q k
  | Eprim _ _ _ k => ctags_ok Q k
  | Eapp _ _ _ | Ehalt _ => True
  end.

Section Conditions.
Variable cenv : ctor_env.

(** The constructor of an [Econstr] has, in [cenv], the arity of its
    application; a tag outside [cenv] (the erased value) has no argument. *)
Definition ctor_wf (c : ctor_tag) (n : nat) : Prop :=
  match M.get c cenv with
  | Some i => ctor_arity i = N.of_nat n
  | None => n = 0
  end.

(** The condition of the restricted theorem, with [ctor_wf]. *)
Definition Qrestr (c : ctor_tag) (o : option nat) : Prop :=
  is_dec cenv c = false /\ match o with Some n => ctor_wf c n | None => True end.

End Conditions.

(** ** Values, environments, primitives *)

Section Rel.
Variable penv : prim_env.
Variable cenv : ctor_env.
Variable B0 : fundefs.

Local Notation funs0 := (TermChecks.funs0 B0).

(** The value relation, the reverse of [V] of [ToANF.v]/[Correct.v]. The
    index of an object is compared, not its whole [ctor_info]: the builtins
    of [Eval.v] build objects with their own names ([List.cons], ...). *)
Inductive W : val -> ival -> Prop :=
| W_constr t vs ci ws sc :
    ci_cidx ci = ci_cidx (ci_of cenv t) -> Forall2 W vs ws ->
    W (Vconstr t vs) (ICtor ci ws sc)
| W_enum t :
    W (Vconstr t []) (INum (ci_cidx (ci_of cenv t)))
| W_num p n :
    prim_value_N p = inr n -> W (Vprim p) (INum n)
| W_fun f :
    name_in_fundefs B0 f -> W (Vfun (M.empty _) B0 f) (IPap (fun_name f) []).

(** The primitives: each remapped primitive that λANF can apply is a builtin
    of [Eval.v] ([impurePrims]) whose result on related arguments is
    related to λANF's result. *)
Definition prims_agree (pr : prims) : Prop :=
  forall p info f',
    M.get p penv = Some info -> M.get p pr = Some f' ->
    exists ar g, impurePrims (prim_target info) = Some (ar, g) /\
      forall vs ws v, Forall2 W vs ws -> f' vs = Some v ->
        ar = length ws /\ exists w, g ws = Some w /\ W v w.

(** The environment relation; [S] is the set of functions of the block that
    are bound in the λpure environment (by the prologue of the body). The
    variable [0] of a tail call is outside the image of [Npos]. *)
Definition Renv (S : list var) (rho : eval.env) (ρ : ienv) : Prop :=
  (forall f, name_in_fundefs B0 f -> M.get f rho = Some (Vfun (M.empty _) B0 f)) /\
  (forall x v, ~ name_in_fundefs B0 x -> M.get x rho = Some v ->
     exists w, ienv_find ρ (lp x) = Some w /\ W v w) /\
  (forall f, List.In f S ->
     name_in_fundefs B0 f /\ ienv_find ρ (lp f) = Some (IPap (fun_name f) [])).

(** A result from some fuel on. *)
Definition evals (r : nat -> Eval.res ival) (w : ival) : Prop :=
  exists n, forall m, n <= m -> r m = Ok w.

(** The global invariant: each function of the block is the declaration
    [fun_name f] with the same parameters and the translated body, and the
    constant [clo_name f]; its parameters are distinct, not empty (closure
    conversion adds the environment), and neither they nor the binders of
    the body are names of the block. [Q] is the condition on the tags. *)
Definition fun_inv (P : iprog) (Q : ctor_tag -> option nat -> Prop) (f : var) (xs : list var) (e : exp) : Prop :=
  xs <> [] /\ NoDup xs /\
  (forall y, (List.In y xs \/ bound_var e y) -> ~ name_in_fundefs B0 y) /\
  ctags_ok Q e /\
  exists c, of_exp penv cenv funs0 (M.empty _) e = inr c /\
    ip_decl P (fun_name f) = Some (Decl (fun_name f) (map (fun x => (lp x, tobj)) xs) TTObj
                                      (prologue funs0 e c)) /\
    ip_decl P (clo_name f) = Some (Decl (clo_name f) [] TObj
                                      (CLet 0 (BTy TObj) (VPap (fun_name f) []) (CRet 0))).

Definition global_inv (P : iprog) (Q : ctor_tag -> option nat -> Prop) : Prop :=
  forall f t xs e, find_def f B0 = Some (t, xs, e) -> fun_inv P Q f xs e.

(** The builtins of [P] are those of [Eval.v], and a builtin hides a
    declaration of the same name ([iprog_of]). *)
Definition prims_of (P : iprog) : Prop :=
  forall s b, impurePrims s = Some b -> ip_decl P s = None /\ ip_prim P s = Some b.

End Rel.

(** ** The interpreter, from some fuel on *)

Section EvalFacts.
Variable P : iprog.

Lemma evals_CLet ρ x bt v k w w' :
  evals (fun m => eval_let P m ρ v) w ->
  evals (fun m => eval_code P m ((x, w) :: ρ) k) w' ->
  evals (fun m => eval_code P m ρ (CLet x bt v k)) w'.
Proof.
  intros [n1 H1] [n2 H2]. exists (S (Nat.max n1 n2)). intros [|m] Hm; [lia |].
  simpl. rewrite (H1 m) by lia. simpl. apply H2. lia.
Qed.

Lemma evals_CRet ρ x w :
  ienv_find ρ x = Some w -> evals (fun m => eval_code P m ρ (CRet x)) w.
Proof. intros H. exists 1. intros [|m] Hm; [lia |]. simpl. now rewrite H. Qed.

Lemma evals_CCases ρ x alts t k w :
  option_bind tag_of (ienv_find ρ x) = Some t ->
  alt_for_tag alts t = Some k ->
  evals (fun m => eval_code P m ρ k) w ->
  evals (fun m => eval_code P m ρ (CCases x alts)) w.
Proof.
  intros Ht Ha [n H]. exists (S n). intros [|m] Hm; [lia |].
  simpl. rewrite Ht, Ha. apply H. lia.
Qed.

Lemma evals_ctor ρ ci args ws :
  arg_vals ρ args = Ok ws -> N.of_nat (length ws) = ci_size ci ->
  evals (fun m => eval_let P m ρ (VCtor ci args)) (ICtor ci ws []).
Proof.
  intros Ha Hs. exists 1. intros [|m] Hm; [lia |].
  simpl. rewrite Ha. simpl. rewrite Hs, N.eqb_refl. reflexivity.
Qed.

Lemma evals_oproj ρ i x ci objs sc w :
  ienv_find ρ x = Some (ICtor ci objs sc) -> nth_opt objs i = Some w ->
  evals (fun m => eval_let P m ρ (VOproj i x)) w.
Proof.
  intros Hx Hi. exists 1. intros [|m] Hm; [lia |]. simpl. now rewrite Hx, Hi.
Qed.

Lemma evals_litnat ρ n :
  evals (fun m => eval_let P m ρ (VLitNat n)) (INum n).
Proof. exists 1. intros [|m] Hm; [lia |]. reflexivity. Qed.

Lemma evals_fap ρ f args ws w :
  arg_vals ρ args = Ok ws ->
  evals (fun m => call_decl P m f ws) w ->
  evals (fun m => eval_let P m ρ (VFap f args)) w.
Proof.
  intros Ha [n H]. exists (S n). intros [|m] Hm; [lia |].
  simpl. rewrite Ha. simpl. apply H. lia.
Qed.

Lemma evals_ap ρ x args wf ws w :
  arg_vals ρ args = Ok ws -> ienv_find ρ x = Some wf ->
  evals (fun m => apply_val P m wf ws) w ->
  evals (fun m => eval_let P m ρ (VAp x args)) w.
Proof.
  intros Ha Hx [n H]. exists (S n). intros [|m] Hm; [lia |].
  simpl. rewrite Ha. simpl. rewrite Hx. apply H. lia.
Qed.

Lemma evals_call_decl f nm ps rt body ws w :
  ip_decl P f = Some (Decl nm ps rt body) -> length ps = length ws ->
  evals (fun m => eval_code P m (bind_params [] (param_vars ps) ws) body) w ->
  evals (fun m => call_decl P m f ws) w.
Proof.
  intros Hd Hl [n H]. exists (S n). intros [|m] Hm; [lia |].
  simpl. rewrite Hd, Hl, Nat.eqb_refl. apply H. lia.
Qed.

Lemma evals_call_prim f ar g ws w :
  ip_decl P f = None -> ip_prim P f = Some (ar, g) -> ar = length ws -> g ws = Some w ->
  evals (fun m => call_decl P m f ws) w.
Proof.
  intros Hd Hp Ha Hg. exists 1. intros [|m] Hm; [lia |].
  simpl. rewrite Hd, Hp, Ha, Nat.eqb_refl, Hg. reflexivity.
Qed.

Lemma evals_apply_pap f ws w :
  arity P f = Some (length ws) -> ws <> [] ->
  evals (fun m => call_decl P m f ws) w ->
  evals (fun m => apply_val P m (IPap f []) ws) w.
Proof.
  intros Ha Hne [n H]. exists (S (S n)). intros [|m] Hm; [lia |].
  destruct ws as [|w0 ws']; [congruence |].
  cbn [apply_val app]. rewrite Ha, Nat.ltb_irrefl.
  rewrite firstn_all, skipn_all. rewrite (H m) by lia. cbn [res_bind].
  destruct m; [lia |]. reflexivity.
Qed.

End EvalFacts.

(** ** Lists and environments *)

Lemma arg_vals_cons ρ a args :
  arg_vals ρ (a :: args) = res_bind (arg_val ρ a) (fun v => res_bind (arg_vals ρ args) (fun vs => Ok (v :: vs))).
Proof. reflexivity. Qed.

Lemma arg_val_lp ρ y : arg_val ρ (lp_arg y) = of_option "unbound variable" (ienv_find ρ (lp y)).
Proof. reflexivity. Qed.

Lemma ienv_find_app l1 l2 x :
  ienv_find (l1 ++ l2) x =
  match ienv_find l1 x with Some v => Some v | None => ienv_find l2 x end.
Proof.
  induction l1 as [|[y v] l1 IH]; simpl; [reflexivity |].
  destruct (N.eqb x y); [reflexivity | exact IH].
Qed.

Lemma ienv_find_notin l x :
  ~ List.In x (map fst l) -> ienv_find l x = None.
Proof.
  induction l as [|[y v] l IH]; simpl; intros H; [reflexivity |].
  destruct (N.eqb_spec x y); [subst; tauto |]. apply IH. tauto.
Qed.

Lemma lp_inj x y : lp x = lp y -> x = y.
Proof. unfold lp. congruence. Qed.

Lemma rn_empty x : rn (M.empty _) x = x.
Proof. unfold rn. now rewrite M.gempty. Qed.

Lemma map_rn_empty ys : map (rn (M.empty _)) ys = ys.
Proof. induction ys; simpl; [reflexivity |]. now rewrite rn_empty, IHys. Qed.

Lemma map_lp_rn_empty ys : map (fun y => lp_arg (rn (M.empty _) y)) ys = map lp_arg ys.
Proof. apply map_ext. intros y. now rewrite rn_empty. Qed.

Lemma In_dedup x l : List.In x (dedup l) <-> List.In x l.
Proof.
  induction l as [|y l IH]; simpl; [tauto |].
  destruct (existsb (Pos.eqb y) (dedup l)) eqn:E.
  - apply existsb_exists in E as [z [Hz Hyz]]. apply Pos.eqb_eq in Hyz. subst z.
    rewrite IH in *. split; [tauto |]. intros [<- | H]; tauto.
  - simpl. rewrite IH. tauto.
Qed.

Lemma nthN_Forall2 {A B} (R : A -> B -> Prop) l1 l2 n a :
  Forall2 R l1 l2 -> nthN l1 n = Some a ->
  exists b, nth_opt l2 n = Some b /\ R a b.
Proof.
  unfold nth_opt. intros HF. revert n. induction HF as [|x y l1 l2 Hxy HF IH]; intros n Hn.
  - destruct n; discriminate.
  - destruct n as [|p].
    + simpl in Hn. inversion Hn; subst. exists y. split; [reflexivity | exact Hxy].
    + simpl in Hn. destruct (IH _ Hn) as [b [Hb Hab]]. exists b. split; [| exact Hab].
      rewrite <- Hb. replace (N.to_nat (N.pos p)) with (S (N.to_nat (N.pos p - 1))) by lia.
      reflexivity.
Qed.

Lemma funs_of_get B m f :
  M.get f (funs_of B m) <> None <-> name_in_fundefs B f \/ M.get f m <> None.
Proof.
  revert m. induction B as [g t xs e B IH|]; intros m; simpl.
  - rewrite IH. rewrite M.gsspec. destruct (Coqlib.peq f g) as [->|Hne].
    + split; [intros _; left; left; constructor | intros _; right; congruence].
    + split.
      * intros [H|H]; [left; now right | now right].
      * intros [H|H]; [| now right]. inversion H as [? H1|? H1]; subst.
        -- inversion H1; congruence.
        -- now left.
  - split; [intros H; now right | intros [H|H]; [inversion H | exact H]].
Qed.

(** ** The simulation *)

Section Sim.
Variable penv : prim_env.
Variable cenv : ctor_env.
Variable pr : prims.
Variable B0 : fundefs.
Variable P : iprog.
Variable Q : ctor_tag -> option nat -> Prop.

Hypothesis HQ : forall c o, Q c o -> Qrestr cenv c o.
Hypothesis Hglob : global_inv penv cenv B0 P Q.
Hypothesis Hprims : prims_of P.
Hypothesis Hagree : prims_agree penv cenv B0 pr.
Hypothesis Hord : ordinals_distinct cenv.
Hypothesis Hnb : nullary_below cenv.

Local Notation W := (W cenv B0).
Local Notation Renv := (Renv cenv B0).
Local Notation funs := (funs0 B0).
Local Notation of_exp := (of_exp penv cenv funs).
Local Notation fresh e := (forall y, bound_var e y -> ~ name_in_fundefs B0 y).

Lemma funs_dom f : M.get f funs <> None <-> name_in_fundefs B0 f.
Proof.
  unfold funs0. rewrite funs_of_get, M.gempty. split; [intros [H|H]; [exact H | congruence] | now left].
Qed.

Lemma In_fun_vals y ys :
  List.In y ys -> name_in_fundefs B0 y -> List.In y (fun_vals funs ys).
Proof.
  intros Hin Hd. unfold fun_vals. apply filter_In. split; [exact Hin |].
  unfold is_fun. apply funs_dom in Hd. destruct (M.get y funs); congruence.
Qed.

Lemma Renv_incl S S' rho ρ : Renv S rho ρ -> incl S' S -> Renv S' rho ρ.
Proof. intros (Ha & Hb & Hc) Hi. split; [exact Ha | split; [exact Hb |]]. intros f Hf. apply Hc, Hi, Hf. Qed.

Lemma Renv_set S rho ρ x v w :
  Renv S rho ρ -> ~ name_in_fundefs B0 x -> W v w ->
  Renv S (M.set x v rho) ((lp x, w) :: ρ).
Proof.
  intros (Ha & Hb & Hc) Hx Hvw. split; [| split].
  - intros f Hf. rewrite M.gso by (intros ->; contradiction). apply Ha, Hf.
  - intros y u Hy Hget. cbn [ienv_find]. rewrite M.gsspec in Hget. destruct (Coqlib.peq y x) as [->|Hne].
    + inversion Hget; subst. exists w. rewrite N.eqb_refl. split; [reflexivity | exact Hvw].
    + destruct (N.eqb_spec (lp y) (lp x)) as [E|_]; [apply lp_inj in E; contradiction |].
      apply Hb; assumption.
  - intros f Hf. destruct (Hc f Hf) as [Hd Hfind]. split; [exact Hd |]. cbn [ienv_find].
    destruct (N.eqb_spec (lp f) (lp x)) as [E|_]; [apply lp_inj in E; subst; contradiction |].
    exact Hfind.
Qed.

Lemma Renv_fun S rho ρ f :
  Renv S rho ρ -> name_in_fundefs B0 f ->
  Renv (f :: S) rho ((lp f, IPap (fun_name f) []) :: ρ).
Proof.
  intros (Ha & Hb & Hc) Hf. split; [exact Ha | split].
  - intros y u Hy Hget. cbn [ienv_find].
    destruct (N.eqb_spec (lp y) (lp f)) as [E|_]; [apply lp_inj in E; subst; contradiction |].
    apply Hb; assumption.
  - intros g [<- | Hg]; cbn [ienv_find].
    + rewrite N.eqb_refl. split; [exact Hf | reflexivity].
    + destruct (Hc g Hg) as [Hd Hfind]. split; [exact Hd |].
      destruct (N.eqb_spec (lp g) (lp f)) as [E|_]; [apply lp_inj in E; subst; reflexivity | exact Hfind].
Qed.

(** A variable of the term: its λpure value. *)
Lemma Renv_lookup S rho ρ y v :
  Renv S rho ρ -> M.get y rho = Some v ->
  (name_in_fundefs B0 y -> List.In y S) ->
  exists w, ienv_find ρ (lp y) = Some w /\ W v w.
Proof.
  intros (Ha & Hb & Hc) Hget HS.
  destruct (M.get y funs) eqn:E.
  - assert (Hd : name_in_fundefs B0 y) by (apply funs_dom; congruence).
    rewrite (Ha y Hd) in Hget. inversion Hget; subst.
    destruct (Hc y (HS Hd)) as [_ Hf]. exists (IPap (fun_name y) []).
    split; [exact Hf | constructor; exact Hd].
  - apply Hb; [| exact Hget]. intros Hd. apply funs_dom in Hd. congruence.
Qed.

Lemma Renv_lookup_list S rho ρ ys vs :
  Renv S rho ρ -> get_list ys rho = Some vs ->
  incl (fun_vals funs ys) S ->
  exists ws, arg_vals ρ (map lp_arg ys) = Ok ws /\ Forall2 W vs ws.
Proof.
  intros HR. revert vs. induction ys as [|y ys IH]; intros vs Hg Hi.
  - simpl in Hg. inversion Hg; subst. exists []. split; [reflexivity | constructor].
  - simpl in Hg. destruct (M.get y rho) as [v|] eqn:Ey; [| discriminate].
    destruct (get_list ys rho) as [vs'|] eqn:Eys; [| discriminate]. inversion Hg; subst.
    destruct (Renv_lookup S rho ρ y v HR Ey) as [w [Hw Hvw]].
    { intros Hd. apply Hi, In_fun_vals; [left; reflexivity | exact Hd]. }
    destruct (IH vs' eq_refl) as [ws [Hws HF]].
    { intros z Hz. apply Hi. unfold fun_vals in *. simpl.
      apply filter_In in Hz as [Hz1 Hz2]. destruct (is_fun funs y); [right |]; apply filter_In; auto. }
    exists (w :: ws). rewrite map_cons, arg_vals_cons, arg_val_lp, Hw. cbn [of_option res_bind].
    match goal with |- context [res_bind ?a _] => replace a with (Ok ws : Eval.res (list ival)) by (symmetry; exact Hws) end.
    split; [reflexivity | constructor; assumption].
Qed.

(** The parameters of a call. *)
Lemma bind_params_rel xs vs ws r r' :
  NoDup xs -> set_lists xs vs r = Some r' -> Forall2 W vs ws ->
  forall x v, List.In x xs -> M.get x r' = Some v ->
  exists w, ienv_find (bind_params [] (map lp xs) ws) (lp x) = Some w /\ W v w.
Proof.
  unfold bind_params. rewrite app_nil_r.
  intros Hnd. revert vs ws r'. induction xs as [|x0 xs IH]; intros vs ws r' Hs HF x v Hin Hget;
    [destruct Hin |].
  destruct vs as [|v0 vs]; [discriminate |]. simpl in Hs.
  destruct (set_lists xs vs r) as [r1|] eqn:E1; [| discriminate]. inversion Hs; subst r'.
  inversion HF as [|? w0 ? ws' Hvw0 HF']; subst.
  inversion Hnd as [|? ? Hx0 Hnd']; subst.
  cbn [map combine rev]. rewrite ienv_find_app.
  rewrite M.gsspec in Hget. destruct (Coqlib.peq x x0) as [->|Hne].
  - inversion Hget; subst. rewrite ienv_find_notin.
    + cbn [ienv_find]. rewrite N.eqb_refl. exists w0. split; [reflexivity | exact Hvw0].
    + intros Hm. apply in_map_iff in Hm as [[a b] [Ha Hab]]. simpl in Ha.
      apply in_rev in Hab. apply in_combine_l in Hab. apply in_map_iff in Hab as [z [Hz Hzin]].
      subst. apply lp_inj in Hz. subst. contradiction.
  - destruct Hin as [-> | Hin]; [congruence |].
    destruct (IH Hnd' vs ws' r1 E1 HF' x v Hin Hget) as [w [Hw Hvw]].
    exists w. rewrite Hw. split; [reflexivity | exact Hvw].
Qed.

(** The environment at the entry of a function of the block. *)
Lemma Renv_entry xs vs ws rho'' :
  NoDup xs -> (forall y, List.In y xs -> ~ name_in_fundefs B0 y) ->
  set_lists xs vs (def_funs B0 B0 (M.empty _) (M.empty _)) = Some rho'' ->
  Forall2 W vs ws ->
  Renv [] rho'' (bind_params [] (map lp xs) ws).
Proof.
  intros Hnd Hfresh Hs HF. split; [| split].
  - intros f Hf. erewrite <- set_lists_not_In; [| exact Hs |].
    + apply def_funs_eq, Hf.
    + intros Hin. exact (Hfresh f Hin Hf).
  - intros x v Hx Hget. destruct (In_dec Coqlib.peq x xs) as [Hin|Hnin].
    + eapply bind_params_rel; eassumption.
    + erewrite <- set_lists_not_In in Hget; [| exact Hs | exact Hnin].
      rewrite def_funs_neq in Hget by exact Hx. rewrite M.gempty in Hget. discriminate.
  - intros f [].
Qed.

(** The prologue binds the functions that the body uses as values. *)
Definition pro_code (L : list var) (c : code) : code :=
  fold_right (fun f k => CLet (lp f) (BTy TObj) (VFap (clo_name f) []) k) c L.

Lemma evals_clo f t xs e ρ :
  find_def f B0 = Some (t, xs, e) ->
  evals (fun m => eval_let P m ρ (VFap (clo_name f) [])) (IPap (fun_name f) []).
Proof.
  intros Hf. destruct (Hglob f t xs e Hf) as (Hne & _ & _ & _ & c & _ & Hd & Hc).
  apply (evals_fap P ρ (clo_name f) [] []); [reflexivity |].
  eapply evals_call_decl; [exact Hc | reflexivity |]. simpl.
  eapply evals_CLet; [| apply evals_CRet; simpl; reflexivity].
  exists 1. intros [|m] Hm; [lia |]. simpl. unfold arity. rewrite Hd. simpl.
  rewrite length_map. destruct xs; [congruence |]. reflexivity.
Qed.

Lemma prologue_sim L S rho ρ :
  Renv S rho ρ ->
  (forall f, List.In f L -> exists t xs e, find_def f B0 = Some (t, xs, e)) ->
  exists ρ', Renv (L ++ S) rho ρ' /\
    forall c w, evals (fun m => eval_code P m ρ' c) w -> evals (fun m => eval_code P m ρ (pro_code L c)) w.
Proof.
  revert S ρ. induction L as [|f L IH]; intros S ρ HR HL.
  - exists ρ. split; [exact HR | intros c w H; exact H].
  - destruct (HL f (or_introl eq_refl)) as (t & xs & e & Hf).
    assert (Hd : name_in_fundefs B0 f) by (eapply find_def_name_in_fundefs; eauto).
    destruct (IH (f :: S) ((lp f, IPap (fun_name f) []) :: ρ) (Renv_fun S rho ρ f HR Hd))
      as [ρ' [HR' Hev]].
    { intros g Hg. apply HL. now right. }
    exists ρ'. split.
    + eapply Renv_incl; [exact HR' |]. intros g Hg. simpl in Hg. apply in_or_app.
      destruct Hg as [<- | Hg]; [right; left; reflexivity |].
      apply in_app_or in Hg as [Hg|Hg]; [left; exact Hg | right; right; exact Hg].
    + intros c w H. simpl. eapply evals_CLet; [eapply evals_clo; exact Hf |]. apply Hev, H.
Qed.

Lemma used_funs e g : List.In g (used_as_values funs e) -> M.get g funs <> None.
Proof.
  assert (Hfv : forall ys, List.In g (fun_vals funs ys) -> M.get g funs <> None).
  { intros ys H. unfold fun_vals, is_fun in H. apply filter_In in H as [_ H].
    destruct (M.get g funs); congruence. }
  assert (Hhd : forall f n0, List.In g (match M.get f funs with
                  | Some n => if Nat.eqb n n0 then [] else [f] | None => [] end) ->
                M.get g funs <> None).
  { intros f n0 H. destruct (M.get f funs) eqn:E; [| destruct H].
    destruct (Nat.eqb n n0); [destruct H |]. destruct H as [<- | []]. congruence. }
  induction e using exp_ind'; cbn [used_as_values flat_map]; intros H;
    repeat match goal with
           | H : List.In _ (_ ++ _) |- _ => apply in_app_or in H as [H|H]
           end; eauto.
  - match goal with Hc : List.In g (used_as_values funs (Ecase _ _)) -> _ |- _ => apply Hc end.
    cbn [used_as_values]. apply in_or_app. right. exact H.
Qed.

Lemma name_find_def B f :
  name_in_fundefs B f -> exists t xs e, find_def f B = Some (t, xs, e).
Proof.
  induction B as [g t xs e B IH|]; simpl; intros H; [| inversion H].
  destruct (M.elt_eq f g) as [->|Hne]; [eauto |].
  inversion H as [? H1|? H1]; subst; [inversion H1; congruence | apply IH, H1].
Qed.

(** The body of a function of the block, from its entry. *)
Lemma body_sim f t xs e vs ws rho'' v c :
  find_def f B0 = Some (t, xs, e) ->
  set_lists xs vs (def_funs B0 B0 (M.empty _) (M.empty _)) = Some rho'' ->
  Forall2 W vs ws ->
  of_exp (M.empty _) e = inr c ->
  (forall S ρ, of_exp (M.empty _) e = inr c -> ctags_ok Q e -> fresh e ->
     incl (used_as_values funs e) S -> Renv S rho'' ρ ->
     exists w, W v w /\ evals (fun m => eval_code P m ρ c) w) ->
  exists w, W v w /\ evals (fun m => eval_code P m (bind_params [] (map lp xs) ws) (prologue funs e c)) w.
Proof.
  intros Hf Hs HF Hc IH.
  destruct (Hglob f t xs e Hf) as (Hne & Hnd & Hfr & Hq & _).
  assert (HR0 := Renv_entry xs vs ws rho'' Hnd (fun y Hy => Hfr y (ltac:(left; exact Hy))) Hs HF).
  destruct (prologue_sim (dedup (used_as_values funs e)) [] rho'' _ HR0) as [ρ' [HR' Hev]].
  { intros g Hg. apply In_dedup, used_funs, funs_dom, name_find_def in Hg. exact Hg. }
  destruct (IH (dedup (used_as_values funs e) ++ []) ρ' Hc Hq (fun (y : var) (Hy : bound_var e y) => Hfr y (ltac:(right; exact Hy))))
    as [w [Hvw Hevw]].
  { intros g Hg. rewrite app_nil_r. apply In_dedup. exact Hg. }
  { exact HR'. }
  exists w. split; [exact Hvw |]. unfold prologue. apply Hev. exact Hevw.
Qed.

(** The statement of the simulation for one derivation. *)
Definition simP (rho : eval.env) (e : exp) (v : val) : Prop :=
  forall S ρ c, of_exp (M.empty _) e = inr c -> ctags_ok Q e -> fresh e ->
    incl (used_as_values funs e) S -> Renv S rho ρ ->
    exists w, W v w /\ evals (fun m => eval_code P m ρ c) w.

(** A call of a function of the block with related arguments. *)
Lemma fun_call_sim f t xs e vs ws rho'' v :
  find_def f B0 = Some (t, xs, e) ->
  set_lists xs vs (def_funs B0 B0 (M.empty _) (M.empty _)) = Some rho'' ->
  Forall2 W vs ws -> simP rho'' e v ->
  exists w, W v w /\ evals (fun m => call_decl P m (fun_name f) ws) w /\
    arity P (fun_name f) = Some (length ws) /\ ws <> [].
Proof.
  intros Hf Hs HF IH.
  destruct (Hglob f t xs e Hf) as (Hne & _ & _ & _ & c & Hc & Hd & _).
  assert (Hl : length xs = length ws)
    by (transitivity (length vs); [eapply set_lists_length_eq; exact Hs | eapply Forall2_length; exact HF]).
  destruct (body_sim f t xs e vs ws rho'' v c Hf Hs HF Hc (fun S ρ Hc' => IH S ρ c Hc'))
    as [w [Hvw Hev]].
  exists w. split; [exact Hvw | split; [| split]].
  - eapply evals_call_decl; [exact Hd | rewrite length_map; exact Hl |].
    unfold param_vars. rewrite map_map. exact Hev.
  - unfold arity. rewrite Hd. simpl. now rewrite length_map.
  - destruct xs, ws; simpl in Hl; congruence.
Qed.

(** A call [call funs f ys], as [Eletapp] and [Eapp] translate it. *)
Lemma call_sim S rho ρ f ys vs rho' fl f' t xs e rho'' v :
  Renv S rho ρ ->
  M.get f rho = Some (Vfun rho' fl f') ->
  get_list ys rho = Some vs ->
  find_def f' fl = Some (t, xs, e) ->
  set_lists xs vs (def_funs fl fl rho' rho') = Some rho'' ->
  simP rho'' e v ->
  incl ((match M.get f funs with
         | Some n => if Nat.eqb n (length ys) then [] else [f]
         | None => [] end) ++ fun_vals funs ys) S ->
  exists w, W v w /\ evals (fun m => eval_let P m ρ (call funs f ys)) w.
Proof.
  intros HR Hget Hys Hf Hs IH Hi.
  destruct (Renv_lookup_list S rho ρ ys vs HR Hys) as [ws [Hws HF]].
  { intros z Hz. apply Hi, in_or_app. now right. }
  unfold call. destruct (M.get f funs) as [n|] eqn:E.
  - assert (Hd : name_in_fundefs B0 f) by (apply funs_dom; congruence).
    destruct HR as (Ha & Hb & Hc).
    rewrite (Ha f Hd) in Hget. inversion Hget; subst rho' fl f'.
    destruct (fun_call_sim f t xs e vs ws rho'' v Hf Hs HF IH) as (w & Hvw & Hev & Har & Hne).
    exists w. split; [exact Hvw |].
    match goal with |- context [if ?b then _ else _] => destruct b eqn:En end.
    + eapply evals_fap; [exact Hws | exact Hev].
    + destruct (Hc f) as [_ Hfind]; [apply Hi, in_or_app; left; match goal with |- context [if ?b then _ else _] => replace b with false by (symmetry; exact En) end; left; reflexivity |].
      eapply evals_ap; [exact Hws | exact Hfind |]. apply evals_apply_pap; assumption.
  - assert (Hd : ~ name_in_fundefs B0 f) by (intros Hd; apply funs_dom in Hd; congruence).
    destruct HR as (Ha & Hb & Hc).
    destruct (Hb f _ Hd Hget) as [wf [Hwf Hvw]].
    inversion Hvw as [| | |g Hg]; subst.
    destruct (fun_call_sim f' t xs e vs ws rho'' v Hf Hs HF IH) as (w & Hvw' & Hev & Har & Hne).
    exists w. split; [exact Hvw' |].
    eapply evals_ap; [exact Hws | exact Hwf |]. apply evals_apply_pap; assumption.
Qed.

(** [case]: the alternative of a tag. *)
Definition fc (t : N) : list (alt_head * code) -> option code :=
  fix find_ctor (l : list (alt_head * code)) :=
    match l with
    | [] => None
    | (AltCtor i, k) :: l => if N.eqb (ci_cidx i) t then Some k else find_ctor l
    | _ :: l => find_ctor l
    end.

Lemma alt_for_tag_fc alts t k : fc t alts = Some k -> alt_for_tag alts t = Some k.
Proof. intros H. unfold alt_for_tag. unfold fc in H. rewrite H. reflexivity. Qed.

Definition Ralt (a : ctor_tag * exp) (b : alt_head * code) : Prop :=
  fst b = AltCtor (ci_of cenv (fst a)) /\ of_exp (M.empty _) (snd a) = inr (snd b).

Lemma case_select alts alts' t e :
  Forall2 Ralt alts alts' -> caseConsistent cenv alts t -> findtag alts t = Some e ->
  exists k, fc (ci_cidx (ci_of cenv t)) alts' = Some k /\ of_exp (M.empty _) e = inr k.
Proof.
  intros HF. induction HF as [|[t1 e1] [h1 k1] alts alts' [Hh Hk] HF IH]; intros Hcc Hft;
    [discriminate |].
  simpl in Hh, Hk, Hft. subst h1. cbn [fc].
  destruct (M.elt_eq t1 t) as [->|Hne].
  - inversion Hft; subst. rewrite N.eqb_refl. eexists; split; [reflexivity | exact Hk].
  - inversion Hcc as [|info info' l' t0 t' e' Ht Ht1 Hind Hcc']; subst.
    destruct (N.eqb_spec (ci_cidx (ci_of cenv t1)) (ci_cidx (ci_of cenv t))) as [E|_].
    + exfalso. apply Hne. eapply ci_of_inj; eauto.
    + apply IH; assumption.
Qed.

Lemma of_exp_case x alts c :
  of_exp (M.empty _) (Ecase x alts) = inr c -> ctags_ok Q (Ecase x alts) ->
  exists alts', c = CCases (lp x) alts' /\ Forall2 Ralt alts alts'.
Proof.
  intros Hc Hq.
  assert (Hgen : forall alts', mapM (fun '(c, k) =>
                    match of_exp (M.empty _) k with
                    | inr k => inr (AltCtor (ci_of cenv c), k)
                    | inl err => inl err
                    end) alts = inr alts' -> Forall2 Ralt alts alts').
  { clear. induction alts as [|[t e] alts IH]; intros alts' H; simpl in H.
    - inversion H; constructor.
    - destruct (of_exp (M.empty _) e) as [|k] eqn:E; [discriminate |].
      destruct (mapM _ alts) as [|l] eqn:E2; [discriminate |]. inversion H; subst.
      constructor; [split; simpl; auto | apply IH; reflexivity]. }
  destruct alts as [| [t e] [| [t2 e2] l]].
  - simpl in Hc. inversion Hc; subst. rewrite rn_empty. eexists; split; [reflexivity | constructor].
  - simpl in Hq. destruct Hq as [Hqt _]. apply HQ in Hqt as [Hdec _].
    simpl in Hc. rewrite Hdec in Hc. destruct (of_exp (M.empty _) e) as [|k] eqn:E; [discriminate |].
    inversion Hc; subst. rewrite rn_empty. eexists; split; [reflexivity |].
    constructor; [split; simpl; auto | constructor].
  - cbn [OfANF.of_exp] in Hc. rewrite rn_empty in Hc.
    match type of Hc with
    | match ?m with _ => _ end = _ => destruct m as [|alts'] eqn:E; [discriminate |]
    end.
    inversion Hc; subst. exists alts'. split; [reflexivity |]. apply Hgen. first [exact E | reflexivity].
Qed.

Lemma ctags_ok_case Qt x alts c e :
  ctags_ok Qt (Ecase x alts) -> List.In (c, e) alts -> Qt c None /\ ctags_ok Qt e.
Proof.
  induction alts as [|[c' e'] alts IH]; simpl; intros H Hin; [destruct Hin |].
  destruct H as (H1 & H2 & H3). destruct Hin as [Heq | Hin].
  - inversion Heq; subst. auto.
  - apply IH; assumption.
Qed.

Lemma findtag_In_ {A} (cl : list (ctor_tag * A)) t a : findtag cl t = Some a -> List.In (t, a) cl.
Proof.
  induction cl as [|[c b] cl IH]; simpl; intros H; [discriminate |].
  destruct (M.elt_eq c t) as [->|_]; [inversion H; subst; now left | right; apply IH, H].
Qed.

Lemma W_tag t vs w : W (Vconstr t vs) w -> option_bind tag_of (Some w) = Some (ci_cidx (ci_of cenv t)).
Proof. intros H. inversion H; subst; simpl; congruence. Qed.

(** ** The simulation, one lemma per construct, by induction on [bstep_e] *)

Lemma incl_app_l {A} (l1 l2 S : list A) : incl (l1 ++ l2) S -> incl l1 S.
Proof. intros H z Hz. apply H, in_or_app. now left. Qed.
Lemma incl_app_r {A} (l1 l2 S : list A) : incl (l1 ++ l2) S -> incl l2 S.
Proof. intros H z Hz. apply H, in_or_app. now right. Qed.

Theorem sim rho e v k : bstep_e pr cenv rho e v k -> simP rho e v.
Proof.
  intros Hb. induction Hb; intros S ρ cd Hc Hq Hfr Hi HR; try subst rho'.
  - (* Econstr *)
    simpl in Hq. destruct Hq as [Hqt Hq]. apply HQ in Hqt as [Hdec Hwf].
    simpl in Hc. rewrite Hdec in Hc. destruct (of_exp (M.empty _) e) as [|k'] eqn:Ek; [discriminate |].
    inversion Hc; subst cd. simpl in Hi.
    destruct (Renv_lookup_list S rho ρ ys vs HR H (incl_app_l _ _ _ Hi)) as [ws [Hws HF]].
    assert (Hx : ~ name_in_fundefs B0 x) by (apply Hfr; constructor).
    assert (Hvw : W (Vconstr t vs) (ICtor (ci_of cenv t) ws [])) by (constructor; [reflexivity | exact HF]).
    destruct (IHHb S _ k' Ek Hq (fun y Hy => Hfr y (Bound_Econstr2 _ _ _ _ _ Hy)) (incl_app_r _ _ _ Hi)
                (Renv_set S rho ρ x _ _ HR Hx Hvw)) as [w [Hw Hev]].
    exists w. split; [exact Hw |].
    eapply evals_CLet; [| exact Hev].
    rewrite map_lp_rn_empty. apply evals_ctor; [exact Hws |].
    assert (Hl : length ws = length ys).
    { transitivity (length vs); [symmetry; eapply Forall2_length; exact HF |].
      symmetry. eapply get_list_length_eq. exact H. }
    unfold ctor_wf in Hwf. unfold ci_of. rewrite Hl.
    destruct (M.get t cenv); simpl; [now rewrite Hwf | now rewrite Hwf].
  - (* Eproj *)
    simpl in Hq. destruct Hq as [Hqt Hq]. apply HQ in Hqt as [Hdec _].
    simpl in Hc. rewrite Hdec in Hc. destruct (of_exp (M.empty _) e) as [|k'] eqn:Ek; [discriminate |].
    inversion Hc; subst cd. rewrite rn_empty. simpl in Hi.
    assert (Hy : ~ name_in_fundefs B0 y).
    { intros Hd. destruct HR as [Ha _]. rewrite (Ha y Hd) in H. discriminate. }
    destruct HR as (Ha & Hb' & Hc').
    destruct (Hb' y _ Hy H) as [wy [Hwy Hvwy]].
    inversion Hvwy as [t' vs' ci ws sc Hci HF | t' | |]; subst.
    + destruct (nthN_Forall2 _ _ _ _ _ HF H0) as [w0 [Hw0 Hvw0]].
      assert (Hx : ~ name_in_fundefs B0 x) by (apply Hfr; constructor).
      destruct (IHHb S _ k' Ek Hq (fun z Hz => Hfr z (Bound_Eproj2 _ _ _ _ _ _ Hz)) (incl_app_r _ _ _ Hi)
                  (Renv_set S rho ρ x _ _ (conj Ha (conj Hb' Hc')) Hx Hvw0)) as [w [Hw Hev]].
      exists w. split; [exact Hw |]. eapply evals_CLet; [| exact Hev].
      eapply evals_oproj; eassumption.
    + destruct n; discriminate.
  - (* Ecase *)
    destruct (of_exp_case y cl cd Hc Hq) as [alts' [-> HF]].
    destruct (case_select cl alts' t e HF H0 H1) as [k' [Hk' Ek]].
    assert (Hin := findtag_In_ cl t e H1).
    destruct (ctags_ok_case Q y cl t e Hq Hin) as [_ Hqe].
    assert (Hy : ~ name_in_fundefs B0 y).
    { intros Hd. destruct HR as [Ha _]. rewrite (Ha y Hd) in H. discriminate. }
    destruct HR as (Ha & Hb' & Hc').
    destruct (Hb' y _ Hy H) as [wy [Hwy Hvwy]].
    destruct (IHHb S ρ k' Ek Hqe (fun z Hz => Hfr z (Bound_Ecase _ _ _ _ _ Hz Hin))
                ltac:(intros z Hz; apply Hi; cbn [used_as_values]; apply in_or_app; right;
                       apply in_flat_map; exists (t, e); split; [exact Hin | exact Hz])
                (conj Ha (conj Hb' Hc'))) as [w [Hw Hev]].
    exists w. split; [exact Hw |].
    eapply evals_CCases; [rewrite Hwy; exact (W_tag _ _ _ Hvwy) | apply alt_for_tag_fc; exact Hk' | exact Hev].
  - (* Eapp *)
    simpl in Hc. inversion Hc; subst cd. rewrite map_rn_empty, rn_empty. simpl in Hi.
    destruct (call_sim S rho ρ f ys vs rho' fl f' t xs e rho'' v HR H H0 H1 H2
                (fun S' ρ' c' => IHHb S' ρ' c') Hi) as [w [Hw Hev]].
    exists w. split; [exact Hw |]. eapply evals_CLet; [exact Hev |]. apply evals_CRet. simpl. reflexivity.
  - (* Eletapp *)
    simpl in Hq. simpl in Hc. destruct (of_exp (M.empty _) e) as [|k'] eqn:Ek; [discriminate |].
    inversion Hc; subst cd. rewrite map_rn_empty, rn_empty. simpl in Hi.
    destruct (call_sim S rho ρ f ys vs rho' fl f' t xs e_body rho'' v HR H H0 H1 H2
                (fun S' ρ' c' => IHHb1 S' ρ' c')) as [w [Hw Hev]].
    { intros z Hz. apply Hi. apply in_app_or in Hz as [Hz|Hz]; apply in_or_app; [now left |].
      right. apply in_or_app. now left. }
    assert (Hx : ~ name_in_fundefs B0 x) by (apply Hfr; constructor).
    destruct (IHHb2 S _ k' Ek Hq (fun z Hz => Hfr z (Bound_Eletapp2 _ _ _ _ _ _ Hz))
                ltac:(intros z Hz; apply Hi; apply in_or_app; right; apply in_or_app; right; exact Hz)
                (Renv_set S rho ρ x _ _ HR Hx Hw)) as [w' [Hw' Hev']].
    exists w'. split; [exact Hw' |]. eapply evals_CLet; [exact Hev | exact Hev'].
  - (* Efun *)
    simpl in Hc. discriminate.
  - (* Eprim_val *)
    simpl in Hq. simpl in Hc.
    destruct (prim_value_N p) as [|n] eqn:Ep; [discriminate |].
    destruct (of_exp (M.empty _) e) as [|k'] eqn:Ek; [discriminate |].
    inversion Hc; subst cd.
    assert (Hx : ~ name_in_fundefs B0 x) by (apply Hfr; constructor).
    destruct (IHHb S _ k' Ek Hq (fun z Hz => Hfr z (Bound_Eprim_val2 _ _ _ _ Hz)) Hi
                (Renv_set S rho ρ x _ (INum n) HR Hx (W_num _ _ _ _ Ep))) as [w [Hw Hev]].
    exists w. split; [exact Hw |]. eapply evals_CLet; [apply evals_litnat | exact Hev].
  - (* Eprim *)
    simpl in Hq. simpl in Hc. unfold prim_name in Hc.
    destruct (M.get f penv) as [info|] eqn:Ep; [| discriminate].
    destruct (of_exp (M.empty _) e) as [|k'] eqn:Ek; [discriminate |].
    inversion Hc; subst cd. simpl in Hi.
    destruct (Renv_lookup_list S rho ρ ys vs HR H (incl_app_l _ _ _ Hi)) as [ws [Hws HF]].
    destruct (Hagree f info f' Ep H0) as (ar & g & Hg & Hfg).
    destruct (Hfg vs ws v HF H1) as [Har [w0 [Hw0 Hvw0]]].
    destruct (Hprims _ _ Hg) as [Hpd Hpp].
    assert (Hx : ~ name_in_fundefs B0 x) by (apply Hfr; constructor).
    destruct (IHHb S _ k' Ek Hq (fun z Hz => Hfr z (Bound_Eprim2 _ _ _ _ _ Hz)) (incl_app_r _ _ _ Hi)
                (Renv_set S rho ρ x _ _ HR Hx Hvw0)) as [w [Hw Hev]].
    exists w. split; [exact Hw |]. eapply evals_CLet; [| exact Hev].
    rewrite map_lp_rn_empty. eapply evals_fap; [exact Hws |].
    eapply evals_call_prim; eassumption.
  - (* Ehalt *)
    simpl in Hc. inversion Hc; subst cd. rewrite rn_empty. cbn [used_as_values] in Hi.
    destruct (Renv_lookup S rho ρ x v HR H) as [w [Hw Hvw]].
    { intros Hd. apply Hi, In_fun_vals; [left; reflexivity | exact Hd]. }
    exists w. split; [exact Hvw | apply evals_CRet; exact Hw].
Qed.

End Sim.

(** ** The theorem *)

(** The conditions on the hoisted term: the parameters of each function are
    distinct and not empty, and neither they nor any binder of a body or of
    the main expression is a name of the block; the tags satisfy [Q]. *)
Definition fds_ok (Q : ctor_tag -> option nat -> Prop) (B0 : fundefs) : Prop :=
  forall f t xs b, find_def f B0 = Some (t, xs, b) ->
    xs <> [] /\ NoDup xs /\
    (forall y, List.In y xs \/ bound_var b y -> ~ name_in_fundefs B0 y) /\ ctags_ok Q b.

Definition term_ok (Q : ctor_tag -> option nat -> Prop) (e : exp) : Prop :=
  fds_ok Q (top_fds e) /\
  (forall y, bound_var (top_main e) y -> ~ name_in_fundefs (top_fds e) y) /\
  ctags_ok Q (top_main e).

(** The declarations of [of_anf] have distinct names. *)
Definition names_distinct (p : program) : Prop := NoDup (map decl_name (prog_decls p)).

Lemma of_anf_inv penv cenv e p :
  of_anf penv cenv e = inr p ->
  exists ds b,
    decls_of penv cenv (funs0 (top_fds e)) (top_fds e) = inr ds /\
    body_of penv cenv (funs0 (top_fds e)) (top_main e) = inr b /\
    prog_decls p = helpers penv cenv ++ ds ++ [Decl "pg_main" [] TTObj b; main_apply].
Proof.
  unfold of_anf, funs0. intros H.
  destruct e; cbn -[decls_of body_of helpers funs_of] in *;
    match type of H with context [decls_of ?a1 ?a2 ?a3 ?a4] => destruct (decls_of a1 a2 a3 a4) as [|ds] eqn:E1 end; try discriminate;
    match type of H with context [body_of ?a1 ?a2 ?a3 ?a4] => destruct (body_of a1 a2 a3 a4) as [|bd] eqn:E2 end; try discriminate;
    inversion H; subst; eexists _, _; repeat split; eassumption.
Qed.

Lemma bstep_top pr cenv e v k :
  bstep_e pr cenv (M.empty _) e v k ->
  bstep_e pr cenv (def_funs (top_fds e) (top_fds e) (M.empty _) (M.empty _)) (top_main e) v k.
Proof. intros H. destruct e; simpl; try exact H. inversion H; subst. assumption. Qed.

Lemma decls_of_find penv cenv funs fds ds f t xs b :
  decls_of penv cenv funs fds = inr ds -> find_def f fds = Some (t, xs, b) ->
  exists c, of_exp penv cenv funs (M.empty _) b = inr c /\
    List.In (Decl (fun_name f) (map (fun x => (lp x, tobj)) xs) TTObj (prologue funs b c)) ds /\
    List.In (Decl (clo_name f) [] TObj (CLet 0 (BTy TObj) (VPap (fun_name f) []) (CRet 0))) ds.
Proof.
  revert ds. induction fds as [g t' ys e fds IH|]; intros ds Hd Hf; simpl in *; [| discriminate].
  unfold body_of in Hd.
  destruct (of_exp penv cenv funs (M.empty _) e) as [|ce] eqn:Ee; [discriminate |].
  destruct (decls_of penv cenv funs fds) as [|ds'] eqn:Eds; [discriminate |].
  inversion Hd; subst ds.
  destruct (M.elt_eq f g) as [->|Hne].
  - inversion Hf; subst. exists ce. split; [exact Ee |]. split; [left | right; left]; reflexivity.
  - destruct (IH ds' eq_refl Hf) as [c [Hc [H1 H2]]]. exists c.
    split; [exact Hc |]. split; right; right; assumption.
Qed.

Lemma bs_eqb_true (s1 s2 : string) : bytestring.String.eqb s1 s2 = true -> s1 = s2.
Proof.
  intros E. destruct (@ReflectEq.eqb_spec string _ s1 s2) as [H|H]; [exact H |].
  exfalso. apply H. unfold ReflectEq.eqb in *. cbn in *.
  revert s2 E H. induction s1 as [|a s1 IH]; intros [|b s2] E H; try discriminate; [reflexivity |].
  simpl in E. destruct (ByteCompare.eqb a b) eqn:Eab; [| discriminate].
  rewrite ByteCompareSpec.eqb_compare in Eab.
  destruct (ByteCompare.compare a b) eqn:Ec; try discriminate.
  apply ByteCompareSpec.compare_eq in Ec. subst. f_equal. now apply IH.
Qed.

Lemma bs_eqb_refl (s : string) : bytestring.String.eqb s s = true.
Proof.
  induction s as [|a s IH]; [reflexivity |]. simpl.
  rewrite ByteCompareSpec.eqb_compare, ByteCompareSpec.compare_eq_refl. exact IH.
Qed.

Lemma find_decl_In ds d :
  NoDup (map decl_name ds) -> List.In d ds -> find_decl ds (decl_name d) = Some d.
Proof.
  induction ds as [|d' ds IH]; simpl; intros Hnd Hin; [destruct Hin |].
  inversion Hnd as [|? ? Hn Hnd']; subst.
  destruct Hin as [-> | Hin].
  - now rewrite bs_eqb_refl.
  - destruct (bytestring.String.eqb (decl_name d') (decl_name d)) eqn:E.
    + exfalso. apply bs_eqb_true in E. apply Hn. rewrite E. apply in_map, Hin.
    + apply IH; assumption.
Qed.

Lemma impurePrims_PG s : impurePrims (String.String "P"%byte (String.String "G"%byte s)) = None.
Proof. reflexivity. Qed.

Lemma impurePrims_fun f : impurePrims (fun_name f) = None.
Proof. apply impurePrims_PG. Qed.

Lemma impurePrims_clo f : impurePrims (clo_name f) = None.
Proof. apply impurePrims_PG. Qed.

Lemma impurePrims_main : impurePrims "pg_main" = None.
Proof. reflexivity. Qed.

(** The theorem for a condition [Q] on the tags that implies the restriction
    [Qrestr]. *)
Theorem of_anf_correct_Q (Q : ctor_tag -> option nat -> Prop) pr penv cenv e p v k :
  (forall c o, Q c o -> Qrestr cenv c o) ->
  ordinals_distinct cenv -> nullary_below cenv ->
  term_ok Q e -> names_distinct p ->
  prims_agree penv cenv (top_fds e) pr ->
  of_anf penv cenv e = inr p ->
  bstep_e pr cenv (M.empty _) e v k ->
  exists fuel w, eval_decl (iprog_of p) fuel "pg_main" = Ok w /\ W cenv (top_fds e) v w.
Proof.
  intros HQ Hord Hnb [Hfds [Hfr Hq]] Hnd Hag Hof Hb.
  destruct (of_anf_inv penv cenv e p Hof) as (ds & b & Hds & Hbody & Hp).
  set (B0 := top_fds e) in *. set (P := iprog_of p).
  assert (Hprims : prims_of P).
  { intros s bb H. unfold P, iprog_of. simpl. rewrite H. split; reflexivity. }
  assert (Hip : forall d, List.In d (prog_decls p) -> impurePrims (decl_name d) = None ->
                ip_decl P (decl_name d) = Some d).
  { intros d Hd Hn. unfold P, iprog_of. simpl. rewrite Hn. apply find_decl_In; assumption. }
  assert (Hglob : global_inv penv cenv B0 P Q).
  { intros f t xs bd Hf. destruct (Hfds f t xs bd Hf) as (Hne & Hnd' & Hfr' & Hq').
    destruct (decls_of_find penv cenv _ _ _ f t xs bd Hds Hf) as [c [Hc [H1 H2]]].
    split; [exact Hne | split; [exact Hnd' | split; [exact Hfr' | split; [exact Hq' |]]]].
    exists c. split; [exact Hc | split].
    - apply (Hip (Decl (fun_name f) _ _ _)); [| apply impurePrims_fun].
      rewrite Hp. apply in_or_app. right. apply in_or_app. now left.
    - apply (Hip (Decl (clo_name f) _ _ _)); [| apply impurePrims_clo].
      rewrite Hp. apply in_or_app. right. apply in_or_app. now left. }
  unfold body_of in Hbody.
  destruct (of_exp penv cenv (funs0 B0) (M.empty _) (top_main e)) as [|c] eqn:Hc; [discriminate |].
  inversion Hbody; subst b.
  assert (Hmain : ip_decl P "pg_main" = Some (Decl "pg_main" [] TTObj (prologue (funs0 B0) (top_main e) c))).
  { apply (Hip (Decl "pg_main" _ _ _)); [| exact impurePrims_main].
    rewrite Hp. apply in_or_app. right. apply in_or_app. right. now left. }
  set (rho0 := def_funs B0 B0 (M.empty _) (M.empty _)).
  assert (HR0 : Renv cenv B0 [] rho0 []).
  { split; [| split].
    - intros f Hf. apply def_funs_eq, Hf.
    - intros x v' Hx Hget. unfold rho0 in Hget. rewrite def_funs_neq in Hget by exact Hx.
      rewrite M.gempty in Hget. discriminate.
    - intros f []. }
  edestruct (prologue_sim penv cenv B0 P Q Hglob (dedup (used_as_values (funs0 B0) (top_main e))) [] rho0 [] HR0)
    as [ρ' [HR' Hev]].
  { intros g Hg. apply In_dedup, used_funs, funs_dom, name_find_def in Hg. exact Hg. }
  edestruct (sim penv cenv pr B0 P Q HQ Hglob Hprims Hag Hord Hnb rho0 (top_main e) v k (bstep_top pr cenv e v k Hb)
               (dedup (used_as_values (funs0 B0) (top_main e)) ++ []) ρ' c Hc Hq Hfr) as [w [Hw Hevw]].
  { intros g Hg. rewrite app_nil_r. apply In_dedup, Hg. }
  { exact HR'. }
  destruct (Hev c w Hevw) as [n Hn].
  exists n, w. split; [| exact Hw].
  unfold eval_decl. rewrite Hmain. apply Hn. lia.
Qed.

(** The restricted theorem: no trivial structure in the term. *)
Theorem of_anf_correct_restr pr penv cenv e p v k :
  ordinals_distinct cenv -> nullary_below cenv ->
  term_ok (Qrestr cenv) e -> names_distinct p ->
  prims_agree penv cenv (top_fds e) pr ->
  of_anf penv cenv e = inr p ->
  bstep_e pr cenv (M.empty _) e v k ->
  exists fuel w, eval_decl (iprog_of p) fuel "pg_main" = Ok w /\ W cenv (top_fds e) v w.
Proof. apply of_anf_correct_Q. tauto. Qed.
