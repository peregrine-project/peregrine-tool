(** * Facts about the print step [OfANF.v]

    [ci_of] gives the constructors of one inductive distinct Lean indices,
    under two conditions on the constructor environment, both decidable: the
    constructors of an inductive have distinct ordinals among the nullary and
    among the other ones ([ordinals_distinct], as [convert_cnstrs] numbers
    them), and every nullary ordinal is below the number of nullary
    constructors of its inductive ([nullary_below]). This is the injectivity
    that the simulation of [Ecase]/[Econstr] needs. *)

From Stdlib Require Import List NArith Lia.
From CertiRocq.LambdaANF Require Import term.
From Peregrine.lambdapure Require Import Syntax OfANF.
From Peregrine.lambdapure Require Export TermChecks.

Import ListNotations.

Section Facts.

Variable cenv : ctor_env.

Local Notation ncount := (TermChecks.ncount cenv).

Definition ordinals_distinct : Prop :=
  forall c1 c2 i1 i2,
    M.get c1 cenv = Some i1 -> M.get c2 cenv = Some i2 ->
    ctor_ind_tag i1 = ctor_ind_tag i2 ->
    N.eqb (ctor_arity i1) 0 = N.eqb (ctor_arity i2) 0 ->
    ctor_ordinal i1 = ctor_ordinal i2 -> c1 = c2.

Definition nullary_below : Prop :=
  forall c i, M.get c cenv = Some i -> ctor_arity i = 0%N ->
    (ctor_ordinal i < ncount (ctor_ind_tag i))%N.

Lemma ci_of_cidx c i :
  M.get c cenv = Some i ->
  ci_cidx (ci_of cenv c) =
    if N.eqb (ctor_arity i) 0 then ctor_ordinal i
    else (ncount (ctor_ind_tag i) + ctor_ordinal i)%N.
Proof.
  intros H. unfold ci_of, TermChecks.ncount. rewrite H. simpl.
  destruct (N.eqb (ctor_arity i) 0); reflexivity.
Qed.

Theorem ci_of_inj c1 c2 i1 i2 :
  ordinals_distinct -> nullary_below ->
  M.get c1 cenv = Some i1 -> M.get c2 cenv = Some i2 ->
  ctor_ind_tag i1 = ctor_ind_tag i2 ->
  ci_cidx (ci_of cenv c1) = ci_cidx (ci_of cenv c2) -> c1 = c2.
Proof.
  intros Hd Hb H1 H2 Hind Heq.
  rewrite (ci_of_cidx c1 i1 H1), (ci_of_cidx c2 i2 H2) in Heq.
  destruct (N.eqb (ctor_arity i1) 0) eqn:E1, (N.eqb (ctor_arity i2) 0) eqn:E2.
  - eapply Hd; eauto; now rewrite ?E1, ?E2.
  - apply N.eqb_eq in E1. specialize (Hb c1 i1 H1 E1). rewrite Hind in Hb. lia.
  - apply N.eqb_eq in E2. specialize (Hb c2 i2 H2 E2). rewrite <- Hind in Hb. lia.
  - eapply Hd; eauto; try now rewrite ?E1, ?E2.
    rewrite Hind in Heq. lia.
Qed.

(** The size of the constructor is its arity, so a [ctor] and the [cases]
    alternative of the same tag agree on the number of fields. *)
Lemma ci_of_size c i :
  M.get c cenv = Some i -> ci_size (ci_of cenv c) = ctor_arity i.
Proof. intros H. unfold ci_of. now rewrite H. Qed.

End Facts.
