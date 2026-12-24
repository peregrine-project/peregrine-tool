(** * The λANF pipeline followed by the print step

    The [lean-ir] backend runs CertiRocq's [anf_pipeline] (shrink,
    uncurrying, inlining, lambda lifting, closure conversion, hoisting, …)
    on the λANF of the λ□ program and then [of_anf]. CertiRocq's
    [anf_pipeline_bstep_e_correct] relates a run of the input to a run of
    the output ([value_ref_cc]); [anf_pipeline_correct] gives [well_scoped]
    of the output, hence its [unique_bindings]; [of_anf_correct_checked2]
    relates the run of the output to the λpure interpreter. The composition
    goes from λANF before the pipeline to λpure. *)

From Stdlib Require Import List NArith.
From MetaRocq.Utils Require Import bytestring.
From CertiRocq.Common Require Import AstCommon Pipeline_utils compM.
From CertiRocq.LambdaANF Require Import term eval identifiers term_util toplevel toplevel_theorems rel_comp.
From Peregrine.lambdapure Require Import Syntax Eval OfANF OfANFFacts OfANFCorrect OfANFTriv OfANFCheck OfANFCenv OfANFNames.

Local Open Scope bs_scope.

Theorem anf_to_lambdapure_correct (pr : prims) (Hfo : prims_first_order pr) penv cenv var opts
        e c e' c' p v n :
  closed_exp e -> well_scoped e -> (max_var e 1 < next_var c)%positive ->
  anf_pipeline var opts e c = (compM.Ret e', c') ->
  of_anf penv cenv e' = inr p ->
  of_anf_check2 cenv e' = true ->
  prims_agreeT penv cenv (top_fds e') pr ->
  bstep_e pr cenv (M.empty _) e v n ->
  exists v' fuel w, value_ref_cc v v' /\
    eval_decl (iprog_of p) fuel "pg_main" = Ok w /\ WT cenv (top_fds e') v' w.
Proof.
  intros Hcl Hws Hmax Hp Hof Hck Hag Hb.
  destruct (anf_pipeline_bstep_e_correct pr Hfo cenv var opts e c e' c' Hcl Hws Hmax Hp v n Hb)
    as (v' & n' & Hb' & Hr).
  destruct (anf_pipeline_correct cenv (HPE := empty_prim_env) opts var e c Hws Hmax)
    as (e'' & c'' & Hp' & [Hub _] & _).
  rewrite Hp in Hp'. inversion Hp'; subst e''.
  destruct (of_anf_correct_checked2 pr penv cenv e' p v' n' Hub Hck Hag Hof Hb') as (fuel & w & Hev & Hw).
  exists v', fuel, w. auto.
Qed.

(** For a first-order result (constructors and primitive values), the
    pipeline preserves the value ([value_ref_cc] is the identity on them),
    so the λpure result is related to λANF's result before the pipeline. *)
Lemma fo_value_ref_cc v : fo_val v -> forall v', value_ref_cc v v' -> v' = v.
Proof.
  induction 1 as [t vs Hfo IH | n | p] using fo_val_ind_strong; intros v' Hr.
  - destruct v' as [c2 vs2 | | |]; simpl in Hr; try contradiction.
    destruct Hr as [-> Hr]. f_equal. revert vs2 Hr.
    induction IH as [|v0 vs0 Hv0 IH' IHl]; intros vs2 Hr; inversion Hr as [|? v2 ? vs2' H1 H2]; subst;
      [reflexivity |].
    inversion Hfo as [|? ? Hfo0 Hfo']; subst.
    f_equal; [apply Hv0; apply value_ref_cc_eq; exact H1 | apply IHl; assumption].
  - destruct v'; simpl in Hr; try contradiction. subst. reflexivity.
  - destruct v'; simpl in Hr; try contradiction. subst. reflexivity.
Qed.

Corollary anf_to_lambdapure_fo (pr : prims) (Hfo : prims_first_order pr) penv cenv var opts
          e c e' c' p v n :
  closed_exp e -> well_scoped e -> (max_var e 1 < next_var c)%positive ->
  anf_pipeline var opts e c = (compM.Ret e', c') ->
  of_anf penv cenv e' = inr p ->
  of_anf_check2 cenv e' = true ->
  prims_agreeT penv cenv (top_fds e') pr ->
  bstep_e pr cenv (M.empty _) e v n ->
  fo_val v ->
  exists fuel w, eval_decl (iprog_of p) fuel "pg_main" = Ok w /\ WT cenv (top_fds e') v w.
Proof.
  intros Hcl Hws Hmax Hp Hof Hck Hag Hb Hv.
  destruct (anf_to_lambdapure_correct pr Hfo penv cenv var opts e c e' c' p v n Hcl Hws Hmax Hp Hof Hck Hag Hb)
    as (v' & fuel & w & Hr & Hev & Hw).
  rewrite (fo_value_ref_cc v Hv v' Hr) in Hw. eauto.
Qed.

(** ** From λ□

    CertiRocq's [metarocq_to_anf_correct] relates an evaluation of a λ□
    program (MetaRocq's pipeline postcondition, no axioms, no primitives) to
    a run of its λANF ([refines_top], [value_ref]). Composed with the
    above: a λ□ evaluation gives a λpure result related through the λANF
    values before and after the pipeline. The constructor environment of
    [of_anf] is any extension of the one of the conversion. The λ□ side has no primitives, so
    [prims_agreeT] holds for the empty primitive environment. The
    conditions [closed_exp], [well_scoped] and the fresh-variable bound on
    the λANF of the conversion are hypotheses, as in
    [anf_pipeline_bstep_e_correct]. *)

From MetaRocq.Erasure Require EProgram.
From CertiRocq.Compiler Require Import correctness.
From CertiRocq.LambdaBox_to_LambdaANF Require Import common anf_correct anf_toplevel fuel_sem.
Import ListNotations.

Lemma prims_agreeT_empty penv cenv B0 : prims_agreeT penv cenv B0 (M.empty _).
Proof. intros p info f' _ H. rewrite M.gempty in H. discriminate. Qed.

(** [bstep_e] uses the constructor environment only in [caseConsistent];
    a run stays a run in a larger environment (the one after closure
    conversion, which adds the tags of the closure records). *)
Definition cenv_incl (cenv cenv' : ctor_env) : Prop :=
  forall c i, M.get c cenv = Some i -> M.get c cenv' = Some i.

Lemma caseConsistent_incl cenv cenv' cl t :
  cenv_incl cenv cenv' -> caseConsistent cenv cl t -> caseConsistent cenv' cl t.
Proof. intros Hi H. induction H; econstructor; eauto. Qed.

Lemma bstep_e_incl pr cenv cenv' rho e v n :
  cenv_incl cenv cenv' -> bstep_e pr cenv rho e v n -> bstep_e pr cenv' rho e v n.
Proof.
  intros Hi H. induction H; econstructor; eauto. eapply caseConsistent_incl; eassumption.
Qed.

Theorem lambdabox_to_lambdapure_correct (func_tag kon_tag default_tag default_itag next_id : positive) econf
        (P : EProgram.eprogram) e_tgt comp_d' var opts c e' c' penv p :
  Transform.Transform.post (metarocq_pipeline.certirocq_post_metarocq_pipeline nil econf) P ->
  EProgram.wf_eprogram (certirocq_flags env_flags) P ->
  let ie := anf_convert_env.inductive_env_east (fst P) in
  let tgm := snd (convert_env default_tag default_itag ie) in
  forall cenv, cenv_incl (top_cenv default_tag default_itag ie) cenv ->
  anf_convert func_tag default_tag default_itag next_id ie tgm (List.rev (fst P)) (snd P) =
    (compM.Ret e_tgt, comp_d') ->
  closed_exp e_tgt -> well_scoped e_tgt -> (max_var e_tgt 1 < next_var c)%positive ->
  anf_pipeline var opts e_tgt c = (compM.Ret e', c') ->
  of_anf penv cenv e' = inr p ->
  of_anf_check2 cenv e' = true ->
  forall v_src f_src t_src,
    @eval_env_fuel nat LambdaBox_resource_fuel LambdaBox_resource_trace (fst P) [] (snd P)
      (Val v_src) f_src t_src ->
    exists v_tgt v' fuel w,
      value_ref tgm v_src v_tgt /\ value_ref_cc v_tgt v' /\
      eval_decl (iprog_of p) fuel "pg_main" = Ok w /\ WT cenv (top_fds e') v' w.
Proof.
  intros Hpost Hwf ie tgm cenv Hinc Hcv Hcl Hws Hmax Hp Hof Hck v_src f_src t_src Hev.
  destruct (metarocq_to_anf_correct func_tag kon_tag default_tag default_itag next_id econf P Hpost Hwf
              e_tgt comp_d' Hcv) as [M HM].
  unfold refines_top, refines in HM.
  destruct (HM v_src f_src t_src Hev) as (v_tgt & c_tgt & Hf & _ & Hvr).
  apply bstep_fuel_bstep_e in Hf as [n Hb]. apply (bstep_e_incl _ _ cenv) in Hb; [| exact Hinc].
  destruct (anf_to_lambdapure_correct (M.empty _) prims_first_order_empty penv cenv var opts
              e_tgt c e' c' p v_tgt n Hcl Hws Hmax Hp Hof Hck (prims_agreeT_empty _ _ _) Hb)
    as (v' & fuel & w & Hr & Hev' & Hw).
  exists v_tgt, v', fuel, w. auto.
Qed.

(** The constructor environment of the conversion satisfies the two
    conditions of [ci_of_inj] ([OfANFCenv.v]). *)
Corollary top_cenv_ok default_tag default_itag ie :
  ordinals_distinct (top_cenv default_tag default_itag ie) /\
  nullary_below (top_cenv default_tag default_itag ie).
Proof.
  unfold top_cenv. pose proof (convert_env_cenv_ok default_tag default_itag ie) as H.
  destruct (convert_env default_tag default_itag ie) as [[[[? ?] ?] ?] ?]. exact H.
Qed.
