(** * Decidable preconditions of [of_anf_correct]

    The conditions of [of_anf_correct] that are properties of the
    constructor environment, of the term or of the output, and that
    CertiRocq's theorems do not state, are decided by boolean checks:
    [ordinals_distinct] and [nullary_below] (on [cenv]), [triv_ok] and the
    non-empty parameter lists (on the term), [names_distinct] (on the
    output). With [unique_bindings] of the term (CertiRocq's
    [anf_pipeline_correct] gives [well_scoped] of the pipeline's output) and
    [prims_agreeT] (a property of the remap table), [of_anf_correct_checked]
    has no other hypothesis. The checks themselves are in [TermChecks.v]. *)

From Stdlib Require Import List NArith Arith Bool Lia.
From MetaRocq.Utils Require Import bytestring.
From CertiRocq.Common Require Import AstCommon Pipeline_utils.
From CertiRocq.LambdaANF Require Import Ensembles_util term eval identifiers toplevel.
From Peregrine.lambdapure Require Import Syntax Eval OfANF OfANFFacts OfANFCorrect OfANFTriv OfANFPipeline.

Import ListNotations.
Local Open Scope list_scope.

(** ** The constructor environment *)

Lemma ordinals_distinct_b_sound cenv : ordinals_distinct_b cenv = true -> ordinals_distinct cenv.
Proof.
  unfold ordinals_distinct_b. intros H c1 c2 i1 i2 H1 H2 Hind Hnull Hord.
  apply M.elements_correct in H1, H2.
  rewrite forallb_forall in H. specialize (H _ H1). rewrite forallb_forall in H. specialize (H _ H2).
  simpl in H. rewrite Hind, Pos.eqb_refl, Hnull, Hord, N.eqb_refl in H.
  destruct (N.eqb (ctor_arity i2) 0); simpl in H; apply Pos.eqb_eq, H.
Qed.

Lemma nullary_below_b_sound cenv : nullary_below_b cenv = true -> nullary_below cenv.
Proof.
  unfold nullary_below_b. intros H c i Hc Ha.
  apply M.elements_correct in Hc. rewrite forallb_forall in H. specialize (H _ Hc).
  simpl in H. rewrite Ha in H. simpl in H. apply N.ltb_lt, H.
Qed.

(** ** The term *)

Lemma ctor_wf_b_sound cenv c n : ctor_wf_b cenv c n = true -> ctor_wf cenv c n.
Proof.
  unfold ctor_wf_b, ctor_wf. destruct (M.get c cenv); [apply N.eqb_eq | apply PeanoNat.Nat.eqb_eq].
Qed.

Lemma triv_ok_b_sound cenv e : triv_ok_b cenv e = true -> triv_ok cenv e.
Proof.
  induction e using exp_ind'; simpl; intros H; try (apply IHe; exact H); try exact I.
  - apply andb_true_iff in H as [H1 H2]. split; [apply ctor_wf_b_sound, H1 | apply IHe, H2].
  - destruct l as [| [c2 e2] l2].
    + exact (IHe H).
    + apply andb_true_iff in H as [H H3]. apply andb_true_iff in H as [H1 H2].
      split; [apply negb_true_iff, H1 | split; [apply IHe, H2 |]].
      destruct l2 as [| a l3].
      * simpl in H3. apply andb_true_iff in H3 as [H3 _]. apply andb_true_iff in H3 as [H4 H5].
        simpl. split; [apply negb_true_iff, H4 | split; [exact (IHe0 H5) | exact I]].
      * exact (IHe0 H3).
  - apply andb_true_iff in H as [H1 H2]. split; [| apply IHe, H2].
    intros Hd. rewrite Hd in H1. simpl in H1. apply N.eqb_eq, H1.
Qed.

Lemma pn_b_sound B0 g : pn_b B0 g = true -> params_nonempty B0 g.
Proof.
  unfold pn_b, params_nonempty. intros H t xs e Hf. rewrite Hf in H.
  intros ->. discriminate.
Qed.

Lemma pn_list_sound B0 l : forallb (pn_b B0) l = true -> forall g, List.In g l -> params_nonempty B0 g.
Proof. intros H g Hg. rewrite forallb_forall in H. apply pn_b_sound, H, Hg. Qed.

Lemma fds_check_sound cenv B0 B f t xs b :
  fds_check cenv B0 B = true -> find_def f B = Some (t, xs, b) ->
  (forall g, List.In g (used_as_values (funs0 B0) b) -> params_nonempty B0 g) /\ triv_ok cenv b.
Proof.
  induction B as [g t' ys e B IH|]; simpl; intros H Hf; [| discriminate].
  apply andb_true_iff in H as [H H3]. apply andb_true_iff in H as [H1 H2].
  destruct (M.elt_eq f g) as [->|Hne].
  - inversion Hf; subst. split; [apply pn_list_sound, H1 | apply triv_ok_b_sound, H2].
  - apply IH; assumption.
Qed.

(** ** The output *)

Fixpoint nodupb (l : list string) : bool :=
  match l with
  | [] => true
  | s :: l => negb (existsb (String.eqb s) l) && nodupb l
  end.

Lemma nodupb_NoDup l : nodupb l = true -> NoDup l.
Proof.
  induction l as [|s l IH]; simpl; intros H; [constructor |].
  apply andb_true_iff in H as [H1 H2]. constructor; [| apply IH, H2].
  intros Hin. apply negb_true_iff in H1. rewrite <- not_true_iff_false in H1. apply H1.
  apply existsb_exists. exists s. split; [exact Hin | apply bs_eqb_refl].
Qed.

(** ** The theorem with the checks *)

Definition of_anf_check (cenv : ctor_env) (e : exp) (p : program) : bool :=
  ordinals_distinct_b cenv && nullary_below_b cenv &&
  fds_check cenv (top_fds e) (top_fds e) && triv_ok_b cenv (top_main e) &&
  forallb (pn_b (top_fds e)) (used_as_values (funs0 (top_fds e)) (top_main e)) &&
  nodupb (map decl_name (prog_decls p)).

Lemma term_okT_nofun cenv e :
  top_fds e = Fnil -> top_main e = e -> unique_bindings e -> triv_ok cenv e ->
  (forall g, List.In g (used_as_values (funs0 (top_fds e)) (top_main e)) -> params_nonempty (top_fds e) g) ->
  term_okT cenv e.
Proof.
  intros Hf Hm Hub Ht Hp. unfold term_okT, fds_okT. rewrite Hf, Hm in *.
  split; [intros f t xs b Hd; simpl in Hd; discriminate |].
  split; [intros y _ Hn; simpl in Hn; inversion Hn | split; [exact Hub | split; [exact Ht | exact Hp]]].
Qed.

Lemma term_okT_of_check cenv e :
  unique_bindings e -> fds_check cenv (top_fds e) (top_fds e) = true -> triv_ok_b cenv (top_main e) = true ->
  forallb (pn_b (top_fds e)) (used_as_values (funs0 (top_fds e)) (top_main e)) = true ->
  term_okT cenv e.
Proof.
  intros Hub Hf Hm Hpm. assert (Hm' := triv_ok_b_sound cenv _ Hm). clear Hm.
  assert (Hpm' := pn_list_sound _ _ Hpm). clear Hpm.
  destruct e;
    try (apply term_okT_nofun; [reflexivity | reflexivity | exact Hub | exact Hm' | exact Hpm']).
  apply term_okT_of_ub; [exact Hub | | exact Hm' | exact Hpm'].
  intros f0 t xs b Hd. eapply fds_check_sound; eassumption.
Qed.

Theorem of_anf_correct_checked pr penv cenv e p v k :
  unique_bindings e ->
  of_anf_check cenv e p = true ->
  prims_agreeT penv cenv (top_fds e) pr ->
  of_anf penv cenv e = inr p ->
  bstep_e pr cenv (M.empty _) e v k ->
  exists fuel w, eval_decl (iprog_of p) fuel "pg_main" = Ok w /\ WT cenv (top_fds e) v w.
Proof.
  intros Hub Hc Hag Hof Hb. unfold of_anf_check in Hc.
  repeat match type of Hc with _ && _ = true => apply andb_true_iff in Hc as [Hc ?] end.
  eapply of_anf_correct; try eassumption.
  - apply ordinals_distinct_b_sound; assumption.
  - apply nullary_below_b_sound; assumption.
  - apply term_okT_of_check; assumption.
  - apply nodupb_NoDup; assumption.
Qed.
