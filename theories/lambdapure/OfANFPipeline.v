(** * The preconditions of [of_anf_correct] on the pipeline's output

    CertiRocq's [anf_pipeline_correct] ([correct_cc]) states that the output
    of the λANF pipeline is [well_scoped]: [unique_bindings] and its bound
    variables disjoint from its free ones. The conditions [fds_ok]/[term_ok]
    of [OfANFCorrect.v] on the binders (distinct parameters, binders that
    are not names of the block) follow from [unique_bindings] of the
    hoisted term [Efun B0 main]. *)

From Stdlib Require Import List.
From CertiRocq.LambdaANF Require Import Ensembles_util term identifiers.
From Peregrine.lambdapure Require Import OfANF TermChecks OfANFCorrect OfANFTriv.

Import ListNotations.

Lemma ub_fundefs_fresh B f t xs b :
  unique_bindings_fundefs B -> find_def f B = Some (t, xs, b) ->
  NoDup xs /\ (forall y, List.In y xs \/ bound_var b y -> ~ name_in_fundefs B y).
Proof.
  intros Hub. revert f t xs b.
  induction Hub as [g t' ys e B Hge HgB Hey HBy HeB Hgy Hnd Hube HubB IH|];
    intros f t xs b Hf; simpl in Hf; [| discriminate].
  destruct (M.elt_eq f g) as [->|Hne].
  - inversion Hf; subst. split; [exact Hnd |].
    intros y Hy Hn. simpl in Hn. inversion Hn as [? Hn1|? Hn1]; subst.
    + inversion Hn1; subst. destruct Hy as [Hy|Hy]; [exact (Hgy Hy) | exact (Hge Hy)].
    + apply name_in_fundefs_bound_var_fundefs in Hn1.
      destruct Hy as [Hy|Hy].
      * eapply HBy. constructor; [exact Hn1 | exact Hy].
      * eapply HeB. constructor; [exact Hy | exact Hn1].
  - destruct (IH f t xs b Hf) as [Hnd' Hfr]. split; [exact Hnd' |].
    intros y Hy Hn. simpl in Hn. inversion Hn as [? Hn1|? Hn1]; subst.
    + inversion Hn1; subst.
      apply HgB. apply (fun_in_fundefs_bound_var_fundefs B f t xs b (find_def_correct _ _ _ _ _ Hf)).
      right. destruct Hy as [Hy|Hy]; [left; exact Hy | right; exact Hy].
    + exact (Hfr y Hy Hn1).
Qed.

(** The binder conditions of the hoisted term follow from [unique_bindings]. *)
Theorem ub_term_fresh B0 main :
  unique_bindings (Efun B0 main) ->
  (forall f t xs b, find_def f B0 = Some (t, xs, b) ->
     NoDup xs /\ (forall y, List.In y xs \/ bound_var b y -> ~ name_in_fundefs B0 y)) /\
  (forall y, bound_var main y -> ~ name_in_fundefs B0 y).
Proof.
  intros Hub. inversion Hub as [| | | | |? ? Hm HB Hdis| | | |]; subst. split.
  - intros f t xs b Hf. eapply ub_fundefs_fresh; eassumption.
  - intros y Hy Hn. apply name_in_fundefs_bound_var_fundefs in Hn.
    eapply Hdis. constructor; eassumption.
Qed.

(** The conditions of the general theorem: [unique_bindings] of each body
    and parameters not bound again in it. *)
Lemma ub_fundefs_body B f t xs b :
  unique_bindings_fundefs B -> find_def f B = Some (t, xs, b) ->
  unique_bindings b /\ (forall y, List.In y xs -> ~ bound_var b y).
Proof.
  intros Hub. revert f t xs b.
  induction Hub as [g t' ys e B Hge HgB Hey HBy HeB Hgy Hnd Hube HubB IH|];
    intros f t xs b Hf; simpl in Hf; [| discriminate].
  destruct (M.elt_eq f g) as [->|Hne].
  - inversion Hf; subst. split; [exact Hube |].
    intros y Hy Hb. eapply Hey. constructor; [exact Hb | exact Hy].
  - exact (IH f t xs b Hf).
Qed.

(** [term_okT] of a hoisted term from [unique_bindings], the non-empty
    parameter lists and [triv_ok]. *)
Theorem term_okT_of_ub cenv B0 main :
  unique_bindings (Efun B0 main) ->
  (forall f t xs b, find_def f B0 = Some (t, xs, b) ->
     (forall g, List.In g (used_as_values (funs0 B0) b) -> params_nonempty B0 g) /\ triv_ok cenv b) ->
  triv_ok cenv main ->
  (forall g, List.In g (used_as_values (funs0 B0) main) -> params_nonempty B0 g) ->
  term_okT cenv (Efun B0 main).
Proof.
  intros Hub Hfun Hm Hpm.
  destruct (ub_term_fresh B0 main Hub) as [Hfds Hmain].
  inversion Hub as [| | | | |? ? Hum HB Hdis| | | |]; subst.
  split; [| split; [exact Hmain | split; [exact Hum | split; [exact Hm | exact Hpm]]]].
  intros f t xs b Hf. destruct (Hfun f t xs b Hf) as [Hne Htr].
  destruct (Hfds f t xs b Hf) as [Hnd Hfr]. destruct (ub_fundefs_body B0 f t xs b HB Hf) as [Hubb Hxb].
  repeat split; assumption.
Qed.
