(** * Decidable conditions for CertiRocq's pipeline theorem

    [anf_ok e] checks that the λANF term [e] has no free variable
    ([exp_fv] of CertiRocq) and that its bound variables are pairwise
    distinct. It implies the hypotheses [closed_exp e] and [well_scoped e]
    of [anf_pipeline_bstep_e_correct] ([anf_ok_closed], [anf_ok_well_scoped]). *)

From Stdlib Require Import List PArith Bool Ensembles.
From CertiRocq.LambdaANF Require Import term identifiers set_util Ensembles_util toplevel_theorems.
From Peregrine.lambdapure Require Export TermChecks.

Import ListNotations.

Lemma NoDup_app_iff {A} (l1 l2 : list A) :
  NoDup (l1 ++ l2) <-> NoDup l1 /\ NoDup l2 /\ (forall a, List.In a l1 -> ~ List.In a l2) /\ (forall a, List.In a l2 -> ~ List.In a l1).
Proof.
  split.
  - intros H. split; [eapply NoDup_app_remove_r; exact H |]. split; [eapply NoDup_app_remove_l; exact H |].
    assert (Hd : forall a, List.In a l1 -> ~ List.In a l2).
    { induction l1 as [| x l1 IH]; simpl; [tauto |].
      inversion H as [| ? ? Hn Hnd]; subst. intros a [<- | Ha] Hb.
      - apply Hn. apply in_or_app. right. exact Hb.
      - exact (IH Hnd a Ha Hb). }
    split; [exact Hd |]. intros a Hb Ha. exact (Hd a Ha Hb).
  - intros (H1 & H2 & H3 & _). apply NoDup_app; assumption.
Qed.

Lemma nodup_seen_NoDup l : forall seen, nodup_seen seen l = true ->
  NoDup l /\ forall x, List.In x l -> M.get x seen = None.
Proof.
  induction l as [| x l IH]; simpl; intros seen H; [split; [constructor | intros _ []] |].
  destruct (M.get x seen) eqn:E; [discriminate |]. destruct (IH _ H) as [Hnd Hs]. split.
  - constructor; [| exact Hnd]. intros Hin. apply Hs in Hin. rewrite M.gss in Hin. discriminate.
  - intros y [<- | Hy]; [exact E |]. apply Hs in Hy. rewrite M.gsspec in Hy.
    destruct (Coqlib.peq y x); [discriminate | exact Hy].
Qed.

Lemma nodup_vars_NoDup l : nodup_vars l = true -> NoDup l.
Proof. intros H. exact (proj1 (nodup_seen_NoDup l _ H)). Qed.

Definition anf_ok (e : exp) : bool :=
  match PS.elements (exp_fv e) with [] => true | _ => false end && nodup_vars (bv_list e).

(** [bv_list] contains the bound variables. *)
Scheme bv_ind := Induction for bound_var Sort Prop
  with bvf_ind := Induction for bound_var_fundefs Sort Prop.

Lemma bv_sound : forall e x, bound_var e x -> List.In x (bv_list e).
Proof.
  apply (bv_ind (fun e x _ => List.In x (bv_list e)) (fun B x _ => List.In x (bv_fundefs B)));
    intros; simpl; auto using in_or_app.
  - (* Ecase *)
    induction B as [| [c' e'] B IHB]; [destruct i |].
    apply in_or_app. destruct i as [E | Hin].
    + injection E as -> ->. left. exact H.
    + right. exact (IHB Hin).
  - destruct i as [y Hy | y Hy].
    + inversion Hy; subst. left. reflexivity.
    + right. apply in_or_app. left. exact Hy.
  - right. apply in_or_app. right. apply in_or_app. right. exact H.
  - right. apply in_or_app. right. apply in_or_app. left. exact H.
Qed.

Lemma bvf_sound : forall B x, bound_var_fundefs B x -> List.In x (bv_fundefs B).
Proof.
  apply (bvf_ind (fun e x _ => List.In x (bv_list e)) (fun B x _ => List.In x (bv_fundefs B)));
    intros; simpl; auto using in_or_app.
  - induction B as [| [c' e'] B IHB]; [destruct i |].
    apply in_or_app. destruct i as [E | Hin].
    + injection E as -> ->. left. exact H.
    + right. exact (IHB Hin).
  - destruct i as [y Hy | y Hy].
    + inversion Hy; subst. left. reflexivity.
    + right. apply in_or_app. left. exact Hy.
  - right. apply in_or_app. right. apply in_or_app. right. exact H.
  - right. apply in_or_app. right. apply in_or_app. left. exact H.
Qed.

Lemma disjoint_lists (A B : Ensemble var) l1 l2 :
  (forall x, A x -> List.In x l1) -> (forall x, B x -> List.In x l2) -> NoDup (l1 ++ l2) -> Disjoint var A B.
Proof.
  intros HA HB Hnd. constructor. intros x Hx. inversion Hx as [y Ha Hb]; subst.
  apply HA in Ha. apply HB in Hb. rewrite NoDup_app_iff in Hnd. destruct Hnd as (_ & _ & Hdis & _).
  exact (Hdis x Ha Hb).
Qed.

Lemma NoDup_app_l {A} (l1 l2 : list A) : NoDup (l1 ++ l2) -> NoDup l1.
Proof. intros H. rewrite NoDup_app_iff in H. tauto. Qed.

Lemma NoDup_app_r {A} (l1 l2 : list A) : NoDup (l1 ++ l2) -> NoDup l2.
Proof. intros H. rewrite NoDup_app_iff in H. tauto. Qed.

Lemma ub_sound : forall e, NoDup (bv_list e) -> unique_bindings e
with ubf_sound : forall B, NoDup (bv_fundefs B) -> unique_bindings_fundefs B.
Proof.
  - intros e. destruct e as [x t ys e | x P | x t n y e | x f ft ys e | B e | f ft ys | x p e | x p ys e | x];
      simpl; intros Hnd.
    + inversion Hnd; subst. constructor; [intros Hb; apply bv_sound in Hb; auto | apply ub_sound; auto].
    + induction P as [| [c e] P IHP]; [constructor |].
      constructor.
      * apply IHP. eapply NoDup_app_r. exact Hnd.
      * apply ub_sound. eapply NoDup_app_l. exact Hnd.
      * eapply disjoint_lists; [intros z Hz; apply bv_sound; exact Hz | | exact Hnd].
        intros z Hz. apply bv_sound in Hz. exact Hz.
    + inversion Hnd; subst. constructor; [intros Hb; apply bv_sound in Hb; auto | apply ub_sound; auto].
    + inversion Hnd; subst. constructor; [intros Hb; apply bv_sound in Hb; auto | apply ub_sound; auto].
    + constructor.
      * apply ub_sound. eapply NoDup_app_r. exact Hnd.
      * apply ubf_sound. eapply NoDup_app_l. exact Hnd.
      * apply Disjoint_sym. eapply disjoint_lists; [intros z Hz; apply bvf_sound; exact Hz | | exact Hnd].
        intros z Hz. apply bv_sound. exact Hz.
    + constructor.
    + inversion Hnd; subst. constructor; [intros Hb; apply bv_sound in Hb; auto | apply ub_sound; auto].
    + inversion Hnd; subst. constructor; [intros Hb; apply bv_sound in Hb; auto | apply ub_sound; auto].
    + constructor.
  - intros B. destruct B as [f t xs e B |]; simpl; intros Hnd; [| constructor].
    inversion Hnd as [| ? ? Hf Hnd1]; subst.
    pose proof (NoDup_app_l _ _ Hnd1) as Hxs.
    pose proof (NoDup_app_r _ _ Hnd1) as Hnd2.
    pose proof (NoDup_app_l _ _ Hnd2) as He.
    pose proof (NoDup_app_r _ _ Hnd2) as HB.
    constructor.
    + intros Hb. apply bv_sound in Hb. apply Hf. apply in_or_app. right. apply in_or_app. left. exact Hb.
    + intros Hb. apply bvf_sound in Hb. apply Hf. apply in_or_app. right. apply in_or_app. right. exact Hb.
    + apply Disjoint_sym. eapply disjoint_lists; [intros z Hz; exact Hz | intros z Hz; apply bv_sound; exact Hz |].
      rewrite NoDup_app_iff in Hnd1 |- *. destruct Hnd1 as (H1 & H2 & H3 & H4).
      split; [exact H1 |]. split; [exact He |]. split.
      * intros a Ha Hb. apply (H3 a Ha). apply in_or_app. left. exact Hb.
      * intros a Ha Hb. apply (H4 a); [apply in_or_app; left; exact Ha | exact Hb].
    + apply Disjoint_sym. eapply disjoint_lists; [intros z Hz; exact Hz | intros z Hz; apply bvf_sound; exact Hz |].
      rewrite NoDup_app_iff in Hnd1 |- *. destruct Hnd1 as (H1 & H2 & H3 & H4).
      split; [exact H1 |]. split; [exact HB |]. split.
      * intros a Ha Hb. apply (H3 a Ha). apply in_or_app. right. exact Hb.
      * intros a Ha Hb. apply (H4 a); [apply in_or_app; right; exact Ha | exact Hb].
    + eapply disjoint_lists; [intros z Hz; apply bv_sound; exact Hz | intros z Hz; apply bvf_sound; exact Hz | exact Hnd2].
    + intros Hin. apply Hf. apply in_or_app. left. exact Hin.
    + exact Hxs.
    + apply ub_sound. exact He.
    + apply ubf_sound. exact HB.
Qed.

Lemma anf_ok_closed e : anf_ok e = true -> closed_exp e.
Proof.
  unfold anf_ok. intros H. apply andb_prop in H as [H _].
  split; intros x Hx; [| inversion Hx].
  apply (proj1 (exp_fv_correct e)) in Hx. unfold FromSet, FromList, Ensembles.In in Hx.
  destruct (PS.elements (exp_fv e)); [destruct Hx | discriminate H].
Qed.

Lemma anf_ok_well_scoped e : anf_ok e = true -> well_scoped e.
Proof.
  intros H. pose proof (anf_ok_closed e H) as Hc. unfold anf_ok in H. apply andb_prop in H as [_ H].
  split.
  - apply ub_sound. apply nodup_vars_NoDup. exact H.
  - constructor. intros x Hx. inversion Hx as [y _ Hf]; subst. apply (proj1 Hc) in Hf. inversion Hf.
Qed.
