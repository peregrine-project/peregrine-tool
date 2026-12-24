(** * [bstep_e] and [bstep_fuel]

    CertiRocq's λANF pipeline theorem ([anf_pipeline_whole_program_correct],
    [LambdaANF/toplevel_theorems.v]) is stated with [bstep_fuel], whose rule
    [BStept_prim] reads the primitive environment of an instance [PrimEnv];
    outside a section that declares one, the instance is the empty
    environment. The Wasm theorem and the simulation of [Correct.v] use
    [bstep_e] ([BStep_prim]). With the empty instance the two semantics agree
    on derivations without primitives:
    * [bstep_e_empty_bstep_fuel]: a [bstep_e] derivation with the empty
      primitive environment is a [bstep_fuel] derivation (for every fuel and
      trace resource);
    * [bstep_fuel_bstep_e]: a terminating [bstep_fuel] derivation is a
      [bstep_e] derivation, for every primitive environment. *)

From Stdlib Require Import List NArith.
From CertiRocq.LambdaANF Require Import term eval algebra term_util.

Import ListNotations.

Lemma findtag_find_tag_nth (cl : list (ctor_tag * exp)) t e :
  findtag cl t = Some e -> exists n, find_tag_nth cl t e n.
Proof.
  induction cl as [| [c e'] cl IH]; simpl; [discriminate |].
  destruct (M.elt_eq c t) as [-> | Hne]; intros H.
  - inversion H; subst. exists 1. constructor.
  - destruct (IH H) as [n Hn]. exists (n + 1). constructor; auto.
Qed.

Lemma find_tag_nth_findtag (cl : list (ctor_tag * exp)) t e n :
  find_tag_nth cl t e n -> findtag cl t = Some e.
Proof.
  induction 1; simpl.
  - destruct (M.elt_eq c c); congruence.
  - destruct (M.elt_eq c c'); congruence.
Qed.

Section Bridge.
  Context {fuel : Type} {Hf : @fuel_resource fuel} {trace : Type} {Ht : @trace_resource trace}.
  Variable (cenv : ctor_env).

  Lemma bstep_e_empty_bstep_fuel rho e v n :
    bstep_e (M.empty _) cenv rho e v n ->
    exists (c : fuel) (t : trace), bstep_fuel cenv rho e c (Res v) t.
  Proof.
    induction 1;
      repeat match goal with
             | H : exists _ _, _ |- _ => destruct H as (? & ? & ?)
             end;
      (* prim: the default instance of [bstep_fuel] is the empty
         environment, so [BStept_prim] applies *)
      try (do 2 eexists; econstructor; econstructor; eauto; fail).
    (* case *)
    match goal with H : findtag _ _ = Some _ |- _ => destruct (findtag_find_tag_nth _ _ _ H) as [m Hm] end.
    do 2 eexists; econstructor; econstructor; eauto.
  Qed.

  Local Arguments bstep_fuel_ind' : clear implicits.

  Lemma bstep_fuel_bstep_e (pr : prims) rho e (c : fuel) v (t : trace) :
    bstep_fuel cenv rho e c (Res v) t -> exists n, bstep_e pr cenv rho e v n.
  Proof.
    intros H. remember (Res v) as r eqn:Er. revert v Er.
    induction H using bstep_fuel_ind' with
      (P := fun rho e c r t => forall v, r = Res v -> exists n, bstep_e pr cenv rho e v n);
      intros; subst;
      repeat match goal with
             | H : forall v, Res ?w = Res v -> _ |- _ => specialize (H w eq_refl); destruct H
             | H : forall v, ?r = Res v -> _ |- _ => specialize (H _ eq_refl); destruct H
             end;
      try discriminate;
      try (eexists; econstructor; eauto; fail);
      (* prim: impossible with the default (empty) primitive environment *)
      try (match goal with H : M.get _ (@prim_funs _) = Some _ |- _ =>
             cbn in H; rewrite M.gempty in H; discriminate end).
    - eexists; econstructor; eauto. eapply find_tag_nth_findtag; eauto.
    - match goal with H : Res _ = Res _ |- _ => inversion H; subst end.
      eexists; econstructor; eauto.
    - eauto.
  Qed.
End Bridge.
