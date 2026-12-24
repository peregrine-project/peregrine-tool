(** * [ordinals_distinct] and [nullary_below] for the constructor environment of the conversion

    [convert_env] (CertiRocq's λ□ → λANF, [LambdaBox_to_LambdaANF/common.v])
    numbers the nullary and the other constructors of each inductive
    separately from 0 ([convert_cnstrs]), with fresh constructor tags
    ([fromN]) and a fresh inductive tag per inductive. Its constructor
    environment satisfies the two conditions of [ci_of_inj]
    ([convert_env_cenv_ok]). Closure conversion later adds the tags of its
    records and of the closure record ([add_closure_tag]); a constructor of
    a fresh inductive with ordinal 0 preserves the conditions
    ([add_fresh_ind_ok]), but the freshness of those tags is a property of
    the compiler state that CertiRocq's theorems do not state. *)

From Stdlib Require Import List NArith PArith Bool Lia.
From CertiRocq.LambdaANF Require Import term.
From CertiRocq.LambdaBox_to_LambdaANF Require Import common.
From Peregrine.lambdapure Require Import OfANF OfANFFacts.

Import ListNotations.
Local Open Scope list_scope.

(** ** [ncount] counts the nullary constructors of an inductive *)

Definition getN (k : positive) (m : M.t N) : N := match M.get k m with Some n => n | None => 0%N end.

Definition nullP (k : ind_tag) (a : ctor_tag * ctor_ty_info) : bool :=
  Pos.eqb (ctor_ind_tag (snd a)) k && N.eqb (ctor_arity (snd a)) 0.

Lemma nullary_counts_fold k (l : list (ctor_tag * ctor_ty_info)) m :
  getN k (fold_left (fun m '(_, i) =>
    if N.eqb (ctor_arity i) 0 then
      M.set (ctor_ind_tag i) (N.succ (match M.get (ctor_ind_tag i) m with Some n => n | None => 0 end)) m
    else m) l m) = (getN k m + N.of_nat (length (List.filter (nullP k) l)))%N.
Proof.
  revert m. induction l as [|[c i] l IH]; intros m; cbn [fold_left List.filter length]; [lia |].
  rewrite IH. change (nullP k (c, i)) with (Pos.eqb (ctor_ind_tag i) k && N.eqb (ctor_arity i) 0).
  destruct (N.eqb (ctor_arity i) 0) eqn:Ea.
  - rewrite andb_true_r. unfold getN at 1. rewrite M.gsspec.
    destruct (Coqlib.peq k (ctor_ind_tag i)) as [->|Hne].
    + rewrite Pos.eqb_refl. cbn [length]. unfold getN. destruct (M.get (ctor_ind_tag i) m); lia.
    + destruct (Pos.eqb_spec (ctor_ind_tag i) k); [congruence |]. unfold getN. lia.
  - rewrite andb_false_r. reflexivity.
Qed.

Lemma ncount_spec cenv k : ncount cenv k = N.of_nat (length (List.filter (nullP k) (M.elements cenv))).
Proof.
  pose proof (nullary_counts_fold k (M.elements cenv) (M.empty N)) as H.
  unfold getN in H. rewrite M.gempty, N.add_0_l in H. exact H.
Qed.

(** A sufficient condition: below the ordinal of each nullary constructor
    there are as many nullary constructors of its inductive. *)
Definition NBw (ce : ctor_env) : Prop :=
  forall c i, M.get c ce = Some i -> ctor_arity i = 0%N ->
    exists L, NoDup L /\ (ctor_ordinal i < N.of_nat (length L))%N /\
      forall c', List.In c' L -> exists i', M.get c' ce = Some i' /\
        ctor_ind_tag i' = ctor_ind_tag i /\ ctor_arity i' = 0%N.

Lemma NBw_nullary_below ce : NBw ce -> nullary_below ce.
Proof.
  intros H c i Hc Ha. destruct (H c i Hc Ha) as (L & Hnd & Hlt & HL).
  rewrite ncount_spec.
  enough (Hle : (length L <= length (map fst (List.filter (nullP (ctor_ind_tag i)) (M.elements ce))))%nat)
    by (rewrite length_map in Hle; lia).
  apply NoDup_incl_length; [exact Hnd |].
  intros c' Hc'. destruct (HL c' Hc') as (i' & Hg & Hind & Ha').
  apply in_map_iff. exists (c', i'). split; [reflexivity |].
  apply List.filter_In. split; [apply M.elements_correct, Hg |].
  unfold nullP. simpl. rewrite Hind, Pos.eqb_refl, Ha'. reflexivity.
Qed.

(** ** One inductive: [convert_cnstrs] *)

Lemma convert_cnstrs_inv tyname cct itC ind nCon u b niT ce dcm ce' dcm' :
  convert_cnstrs tyname cct itC ind nCon u b niT ce dcm = (ce', dcm') ->
  NoDup cct -> (forall c, List.In c cct -> M.get c ce = None) ->
  ordinals_distinct ce -> NBw ce ->
  (forall c i, M.get c ce = Some i -> ctor_ind_tag i = niT ->
     (ctor_arity i = 0%N -> (ctor_ordinal i < u)%N) /\ (ctor_arity i <> 0%N -> (ctor_ordinal i < b)%N)) ->
  (exists U, NoDup U /\ length U = N.to_nat u /\
     forall c, List.In c U -> exists i, M.get c ce = Some i /\ ctor_ind_tag i = niT /\ ctor_arity i = 0%N) ->
  ordinals_distinct ce' /\ NBw ce' /\
  (forall c i, M.get c ce' = Some i -> M.get c ce = Some i \/ (List.In c cct /\ ctor_ind_tag i = niT)).
Proof.
  revert itC nCon u b ce dcm.
  induction cct as [|cn cct IH]; intros itC nCon u b ce dcm Hcv Hnd Hfr Hod Hnb Hk1 Hk2.
  - simpl in Hcv. destruct itC; inversion Hcv; subst; auto.
  - destruct itC as [|[cname ccn] itC]; [simpl in Hcv; inversion Hcv; subst; auto |].
    simpl in Hcv.
    set (nul := Nat.eqb ccn 0) in Hcv.
    set (info := {| ctor_name := BasicAst.nNamed cname; ctor_ind_name := BasicAst.nNamed tyname;
                    ctor_ind_tag := niT; ctor_arity := N.of_nat ccn;
                    ctor_ordinal := if nul then u else b |}) in Hcv.
    inversion Hnd as [|? ? Hcn Hnd']; subst.
    assert (Hcn0 : M.get cn ce = None) by (apply Hfr; left; reflexivity).
    assert (Hnul : nul = true <-> ctor_arity info = 0%N).
    { unfold nul, info. simpl. rewrite PeanoNat.Nat.eqb_eq. lia. }
    assert (Hset : forall c, c <> cn -> M.get c (M.set cn info ce) = M.get c ce)
      by (intros c Hc; apply M.gso, Hc).
    edestruct (IH itC (nCon + 1)%N (if nul then u + 1 else u)%N (if nul then b else b + 1)%N
                 (M.set cn info ce)) as (Hod' & Hnb' & Hk');
      [exact Hcv | exact Hnd' | | | | | |].
    + intros c Hc. rewrite Hset by (intros ->; contradiction). apply Hfr. now right.
    + intros c1 c2 i1 i2 H1 H2 Hind Hz Ho.
      rewrite M.gsspec in H1, H2.
      destruct (Coqlib.peq c1 cn) as [->|Hn1], (Coqlib.peq c2 cn) as [->|Hn2]; [reflexivity | | | eapply Hod; eauto].
      * inversion H1; subst i1. exfalso. destruct (Hk1 c2 i2 H2 (eq_sym Hind)) as [Ha Hb].
        unfold info in *; simpl in *. destruct nul eqn:En.
        -- assert (ctor_arity i2 = 0%N) by (destruct (N.eqb_spec (ctor_arity i2) 0); [assumption |];
             apply PeanoNat.Nat.eqb_eq in En; subst ccn; simpl in Hz; congruence).
           specialize (Ha H). lia.
        -- assert (ctor_arity i2 <> 0%N).
           { intros Hz2. rewrite Hz2 in Hz. simpl in Hz. apply N.eqb_eq in Hz.
             apply PeanoNat.Nat.eqb_neq in En. lia. }
           specialize (Hb H). lia.
      * inversion H2; subst i2. exfalso. destruct (Hk1 c1 i1 H1 Hind) as [Ha Hb].
        unfold info in *; simpl in *. destruct nul eqn:En.
        -- assert (ctor_arity i1 = 0%N) by (destruct (N.eqb_spec (ctor_arity i1) 0); [assumption |];
             apply PeanoNat.Nat.eqb_eq in En; subst ccn; simpl in Hz; congruence).
           specialize (Ha H). lia.
        -- assert (ctor_arity i1 <> 0%N).
           { intros Hz1. rewrite Hz1 in Hz. simpl in Hz. symmetry in Hz. apply N.eqb_eq in Hz.
             apply PeanoNat.Nat.eqb_neq in En. lia. }
           specialize (Hb H). lia.
    + intros c i Hc Ha. rewrite M.gsspec in Hc. destruct (Coqlib.peq c cn) as [->|Hn].
      * inversion Hc; subst i. destruct Hk2 as (U & HU & HlU & HinU).
        exists (cn :: U). split; [| split].
        -- constructor; [| exact HU]. intros Hin. destruct (HinU cn Hin) as (i' & Hg & _). congruence.
        -- assert (nul = true) by (apply Hnul, Ha). unfold info. simpl. rewrite H. simpl length. lia.
        -- intros c' [<- | Hc']; [exists info; rewrite M.gss; auto |].
           destruct (HinU c' Hc') as (i' & Hg & Hind & Ha').
           exists i'. rewrite Hset by (intros ->; congruence). auto.
      * destruct (Hnb c i Hc Ha) as (L & HL & Hlt & HinL). exists L. split; [exact HL | split; [exact Hlt |]].
        intros c' Hc'. destruct (HinL c' Hc') as (i' & Hg & Hind & Ha').
        exists i'. rewrite Hset by (intros ->; congruence). auto.
    + intros c i Hc Hind. rewrite M.gsspec in Hc. destruct (Coqlib.peq c cn) as [->|Hn].
      * inversion Hc; subst i. unfold info. simpl. destruct nul eqn:En; split; intros Ha; try lia.
        -- exfalso. apply Ha. apply PeanoNat.Nat.eqb_eq in En. unfold info; cbn. rewrite En. reflexivity.
        -- exfalso. apply PeanoNat.Nat.eqb_neq in En. lia.
      * destruct (Hk1 c i Hc Hind) as [Ha Hb]. destruct nul; split; intros Hz; [specialize (Ha Hz) | | | specialize (Hb Hz)]; lia.
    + destruct Hk2 as (U & HU & HlU & HinU). destruct nul eqn:En.
      * exists (cn :: U). split; [| split].
        -- constructor; [| exact HU]. intros Hin. destruct (HinU cn Hin) as (i' & Hg & _). congruence.
        -- simpl length. lia.
        -- intros c' [<- | Hc']; [exists info; rewrite M.gss; unfold info; simpl; split; [reflexivity | split; [reflexivity |]] |].
           ++ apply PeanoNat.Nat.eqb_eq in En. subst. reflexivity.
           ++ destruct (HinU c' Hc') as (i' & Hg & Hind & Ha').
              exists i'. rewrite Hset by (intros ->; congruence). auto.
      * exists U. split; [exact HU | split; [exact HlU |]].
        intros c' Hc'. destruct (HinU c' Hc') as (i' & Hg & Hind & Ha').
        exists i'. rewrite Hset by (intros ->; congruence). auto.
    + split; [exact Hod' | split; [exact Hnb' |]].
      intros c i Hc. destruct (Hk' c i Hc) as [Hg | [Hin Hind]].
      * rewrite M.gsspec in Hg. destruct (Coqlib.peq c cn) as [->|Hn].
        -- inversion Hg; subst i. right. split; [left; reflexivity | reflexivity].
        -- left. exact Hg.
      * right. split; [right; exact Hin | exact Hind].
Qed.

(** ** All inductives: [convert_typack], [convert_env'], [convert_env] *)

Lemma fromN_spec n m :
  NoDup (fst (fromN n m)) /\
  (forall c, List.In c (fst (fromN n m)) -> (n <= c)%positive /\ (c < snd (fromN n m))%positive) /\
  (n <= snd (fromN n m))%positive.
Proof.
  revert n. induction m as [|m IH]; intros n; simpl.
  - split; [constructor | split; [intros c [] | lia]].
  - specialize (IH (n + 1)%positive). destruct (fromN (n + 1) m) as [l nm]. simpl in *.
    destruct IH as (Hnd & Hin & Hle). split; [| split].
    + constructor; [| exact Hnd]. intros Hn. destruct (Hin n Hn). lia.
    + intros c [<- | Hc]; [lia |]. destruct (Hin c Hc). lia.
    + lia.
Qed.

Definition Inv (ce : ctor_env) (ncT : ctor_tag) (niT : ind_tag) : Prop :=
  ordinals_distinct ce /\ NBw ce /\
  forall c i, M.get c ce = Some i -> (c < ncT)%positive /\ (ctor_ind_tag i < niT)%positive.

Lemma convert_typack_inv typ id n ie ce ncT niT dcm :
  Inv ce ncT niT ->
  match convert_typack typ id n (ie, ce, ncT, niT, dcm) with
  | (_, ce', ncT', niT', _) => Inv ce' ncT' niT'
  end.
Proof.
  revert n ie ce ncT niT dcm.
  induction typ as [|[itN itC] typ IH]; intros n ie ce ncT niT dcm HI; [exact HI |].
  cbn [convert_typack].
  pose proof (fromN_spec ncT (length itC)) as Hf.
  destruct (fromN ncT (length itC)) as [cct ncT1] eqn:Ef. simpl in Hf. destruct Hf as (Hnd & Hin & Hle).
  destruct (convert_cnstrs itN cct itC (Kernames.mkInd id n) 0 0 0 niT ce dcm) as [ce1 dcm1] eqn:Ec.
  apply IH.
  destruct HI as (Hod & Hnb & Hb).
  destruct (convert_cnstrs_inv itN cct itC (Kernames.mkInd id n) 0 0 0 niT ce dcm ce1 dcm1 Ec Hnd)
    as (Hod1 & Hnb1 & Hk); try assumption.
  - intros c Hc. destruct (M.get c ce) as [i|] eqn:E; [| reflexivity].
    exfalso. destruct (Hb c i E). destruct (Hin c Hc). lia.
  - intros c i Hc Hind. exfalso. destruct (Hb c i Hc). lia.
  - exists []. split; [constructor | split; [reflexivity | intros c []]].
  - split; [exact Hod1 | split; [exact Hnb1 |]].
    intros c i Hc. destruct (Hk c i Hc) as [Hg | [Hc' Hind]].
    + destruct (Hb c i Hg). lia.
    + destruct (Hin c Hc'). lia.
Qed.

Lemma convert_env'_inv g ie ce ncT niT dcm :
  Inv ce ncT niT ->
  match convert_env' g (ie, ce, ncT, niT, dcm) with
  | (_, ce', ncT', niT', _) => Inv ce' ncT' niT'
  end.
Proof.
  revert ie ce ncT niT dcm.
  induction g as [|[id ty] g IH]; intros ie ce ncT niT dcm HI; [exact HI |].
  cbn [convert_env'].
  pose proof (convert_typack_inv ty id 0 ie ce ncT niT dcm HI) as H.
  destruct (convert_typack ty id 0 (ie, ce, ncT, niT, dcm)) as [[[[ie1 ce1] ncT1] niT1] dcm1].
  apply IH, H.
Qed.

Theorem convert_env_cenv_ok default_tag default_itag (ie : common.ienv) :
  match convert_env default_tag default_itag ie with
  | (_, ce, _, _, _) => ordinals_distinct ce /\ nullary_below ce
  end.
Proof.
  unfold convert_env.
  match goal with |- context [convert_env' ie (?ie0, ?ce0, ?n0, ?i0, ?d0)] =>
    pose proof (convert_env'_inv ie ie0 ce0 n0 i0 d0) as H;
    destruct (convert_env' ie (ie0, ce0, n0, i0, d0)) as [[[[ie1 ce1] ncT1] niT1] dcm1]
  end.
  destruct H as (Hod & Hnb & _); [| split; [exact Hod | apply NBw_nullary_below, Hnb]].
  split; [| split].
  - intros c1 c2 i1 i2 H1 H2 _ _ _. rewrite M.gsspec, M.gempty in H1, H2.
    destruct (Coqlib.peq c1 default_tag), (Coqlib.peq c2 default_tag); congruence.
  - intros c i Hc Ha. rewrite M.gsspec, M.gempty in Hc.
    destruct (Coqlib.peq c default_tag) as [->|]; [| discriminate]. inversion Hc; subst i.
    exists [default_tag]. split; [repeat constructor; intros [] | split; [simpl; lia |]].
    intros c' [<- | []]. eexists. rewrite M.gss. split; [reflexivity | split; reflexivity].
  - intros c i Hc. rewrite M.gsspec, M.gempty in Hc.
    destruct (Coqlib.peq c default_tag) as [->|]; [| discriminate]. inversion Hc; subst i. simpl. lia.
Qed.

(** ** A constructor of a fresh inductive with ordinal 0 *)

Lemma add_fresh_ind_ok ce c info :
  ordinals_distinct ce -> NBw ce -> M.get c ce = None ->
  (forall c' i', M.get c' ce = Some i' -> ctor_ind_tag i' <> ctor_ind_tag info) ->
  ctor_ordinal info = 0%N ->
  ordinals_distinct (M.set c info ce) /\ NBw (M.set c info ce).
Proof.
  intros Hod Hnb Hc Hfresh Hord. split.
  - intros c1 c2 i1 i2 H1 H2 Hind Hz Ho. rewrite M.gsspec in H1, H2.
    destruct (Coqlib.peq c1 c) as [->|], (Coqlib.peq c2 c) as [->|];
      [reflexivity | | | exact (Hod c1 c2 i1 i2 H1 H2 Hind Hz Ho)].
    + inversion H1; subst. exfalso. apply (Hfresh c2 i2 H2). congruence.
    + inversion H2; subst. exfalso. apply (Hfresh c1 i1 H1). congruence.
  - intros c1 i1 H1 Ha. rewrite M.gsspec in H1. destruct (Coqlib.peq c1 c) as [->|Hn].
    + inversion H1; subst i1. exists [c]. split; [repeat constructor; intros [] | split; [rewrite Hord; simpl; lia |]].
      intros c' [<- | []]. exists info. rewrite M.gss. auto.
    + destruct (Hnb c1 i1 H1 Ha) as (L & HL & Hlt & HinL). exists L. split; [exact HL | split; [exact Hlt |]].
      intros c' Hc'. destruct (HinL c' Hc') as (i' & Hg & Hind & Ha').
      exists i'. rewrite M.gso by (intros ->; congruence). auto.
Qed.

Corollary add_closure_tag_ok ce clo clo_itag :
  ordinals_distinct ce -> NBw ce -> M.get clo ce = None ->
  (forall c' i', M.get c' ce = Some i' -> ctor_ind_tag i' <> clo_itag) ->
  ordinals_distinct (add_closure_tag clo clo_itag ce) /\ nullary_below (add_closure_tag clo clo_itag ce).
Proof.
  intros Hod Hnb Hc Hfr. unfold add_closure_tag.
  edestruct (add_fresh_ind_ok ce clo {| ctor_name := BasicAst.nAnon; ctor_ind_name := BasicAst.nAnon;
      ctor_ind_tag := clo_itag; ctor_arity := 2%N; ctor_ordinal := 0%N |} Hod Hnb Hc) as [H1 H2];
    [exact Hfr | reflexivity |].
  split; [exact H1 | apply NBw_nullary_below, H2].
Qed.
