(** * Composition with CertiRocq's λANF pipeline theorem

    [anf_pipeline_bstep_e_correct] ([LambdaANF/toplevel_theorems.v],
    peregrine-project/certirocq#13) is the whole-program theorem of the λANF
    pipeline for [bstep_e] with a primitive environment [pr] that satisfies
    [prims_first_order pr]: a primitive succeeds only on first-order
    arguments and returns a first-order value. [H_pipeline_prims pr cenv] is
    its statement without that condition; it holds for every first-order
    primitive environment ([pipeline_prims]), in particular for the empty
    one ([pipeline_no_prims]) and for the primitive environment of the
    translation ([lp_prims_first_order]), so that the end-to-end corollary
    [lambdapure_to_anf_pipeline] has no hypothesis on the pipeline. *)

From Stdlib Require Import List NArith.
From CertiRocq.Common Require Import compM.
From CertiRocq.LambdaANF Require Import term eval toplevel toplevel_theorems rel_comp identifiers state.
From Peregrine.lambdapure Require Import Syntax Eval ToANF CEval CEvalErase Correct Bridge.

Import ListNotations.

Definition H_pipeline_prims (pr : prims) (cenv : ctor_env) : Prop :=
  forall var opts e c e' c',
    closed_exp e -> well_scoped e -> (max_var e 1 < next_var c)%positive ->
    anf_pipeline var opts e c = (compM.Ret e', c') ->
    forall v n, bstep_e pr cenv (M.empty _) e v n ->
    exists v' n', bstep_e pr cenv (M.empty _) e' v' n' /\ value_ref_cc v v'.

(** The hypothesis holds for every first-order primitive environment. *)
Lemma pipeline_prims (pr : prims) (cenv : ctor_env) (Hfo : prims_first_order pr) :
  H_pipeline_prims pr cenv.
Proof.
  intros var opts e c e' c' Hcl Hws Hmax Hp v n Hb.
  exact (anf_pipeline_bstep_e_correct pr Hfo cenv var opts e c e' c' Hcl Hws Hmax Hp v n Hb).
Qed.

(** The hypothesis holds without primitives. *)
Lemma pipeline_no_prims cenv : H_pipeline_prims (M.empty _) cenv.
Proof. exact (pipeline_prims (M.empty _) cenv prims_first_order_empty). Qed.

(** ** The primitive environment of the translation is first-order

    Every operation of [lp_prims] is [prim_bin g], which succeeds only on two
    [Vprim] integers and returns [vint _] or [vbool _] (a constructor without
    arguments), or [fun _ => None]. *)

Lemma as_int_fo_val v i : as_int v = Some i -> fo_val v.
Proof. destruct v; simpl; try discriminate. intros _. constructor. Qed.

Lemma prim_bin_first_order (g : PrimInt63.int -> PrimInt63.int -> val) vs v :
  (forall a b, fo_val (g a b)) ->
  prim_bin g vs = Some v -> Forall fo_val vs /\ fo_val v.
Proof.
  intros Hg H. destruct vs as [| a [| b [| ? ?]]]; simpl in H; try discriminate.
  destruct (as_int a) eqn:Ha; destruct (as_int b) eqn:Hb; try discriminate.
  inversion H; subst. split; [| apply Hg].
  repeat constructor; eapply as_int_fo_val; eassumption.
Qed.

Lemma prim_impl_first_order fT tT s vs v :
  prim_impl fT tT s vs = Some v -> Forall fo_val vs /\ fo_val v.
Proof.
  assert (Hi : forall i, fo_val (vint i)) by (intros; constructor).
  assert (Hb : forall b, fo_val (vbool fT tT b)) by (intros; constructor; constructor).
  unfold prim_impl.
  repeat match goal with |- context [if ?c then _ else _] => destruct c end;
    try discriminate; apply prim_bin_first_order; auto.
Qed.

Lemma lp_prims_first_order fT tT : prims_first_order (lp_prims fT tT).
Proof.
  unfold lp_prims.
  assert (Hfold : forall l m, prims_first_order m ->
    prims_first_order
      (fold_left (fun m '(s, k) => M.set (prim_id k) (prim_impl fT tT s) m) l m)).
  { induction l as [| [s k] l IH]; simpl; intros m Hm; auto.
    apply IH. intros f f' vs v Hget Hf'.
    destruct (Pos.eq_dec f (prim_id k)) as [-> | Hne].
    - rewrite M.gss in Hget. inversion Hget; subst.
      eapply prim_impl_first_order; eassumption.
    - rewrite M.gso in Hget by exact Hne. eapply Hm; eassumption. }
  apply Hfold, prims_first_order_empty.
Qed.

Lemma pr_first_order (p : program) : prims_first_order (pr p).
Proof. unfold pr, prims_of. destruct (cd_bool_tags (cd p)). apply lp_prims_first_order. Qed.

(** The main theorem with the run of [Eval.v]: the checked run is a run of
    the interpreter, with result [erase v], and the translated term
    evaluates to a value related to [v]. *)
Theorem lambdapure_to_anf_run (p : program) (G : genv) (B : fundefs) env e prs main fuel v :
  wf_prog p = true ->
  to_anf p = inr ((env, e), prs) ->
  e = Efun B main ->
  tr_facts p G B main ->
  H_builtins p fuel G B ->
  ceval_prog fuel p = Ok v ->
  eval_decl (iprog_of p) fuel (prog_entry p) = Ok (erase v) /\
  exists v' k, bstep_e (pr p) (cenv p) (M.empty _) e v' k /\ V (cd p) G B v v'.
Proof.
  intros. split; [apply ceval_prog_erase; auto |].
  eapply lambdapure_to_anf_correct; eauto.
Qed.

(** The end-to-end statement: λpure, the translation, the λANF pipeline. *)
Corollary lambdapure_to_anf_pipeline (p : program) (G : genv) (B : fundefs)
    env e prs main fuel v var opts c e' c' :
  wf_prog p = true ->
  to_anf p = inr ((env, e), prs) ->
  e = Efun B main ->
  tr_facts p G B main ->
  H_builtins p fuel G B ->
  closed_exp e -> well_scoped e -> (max_var e 1 < next_var c)%positive ->
  anf_pipeline var opts e c = (compM.Ret e', c') ->
  ceval_prog fuel p = Ok v ->
  exists v' v'' n, bstep_e (pr p) (cenv p) (M.empty _) e' v'' n /\
                   V (cd p) G B v v' /\ value_ref_cc v' v''.
Proof.
  intros Hwf Hto He Htf Hb Hclo Hws Hmax Hpipe Hrun.
  destruct (lambdapure_to_anf_correct p G B env e prs main fuel v Hwf Hto He Htf Hb Hrun)
    as (v' & k & Hst & HV).
  destruct (pipeline_prims (pr p) (cenv p) (pr_first_order p) _ _ _ _ _ _ Hclo Hws Hmax Hpipe _ _ Hst)
    as (v'' & n & Hst' & Hr).
  exists v', v'', n. auto.
Qed.
