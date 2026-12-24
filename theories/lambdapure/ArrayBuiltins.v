(** * Array builtins

    [builtin_spec] for [Array.mkEmpty], [Array.emptyWithCapacity],
    [Array.toList], [Array.push] and [Array.size]. An array is the object
    [Array.mk l] of a list [l] of [List.nil]/[List.cons] objects, in the
    interpreter ([arrI]) and in λANF ([array_builtin] of [ToANF.v]); [push]
    and [size] call the recursive list functions [lf_snoc] and [lf_len] of
    the block. The layouts of [List.nil], [List.cons] and [Array.mk] in the
    constructor environment of the program are a decidable condition
    ([lists_okb]). *)

From Stdlib Require Import List NArith ZArith Bool Lia Uint63.
From MetaRocq.Utils Require Import bytestring.
From CertiRocq.LambdaANF Require Import term eval term_util identifiers List_util.
From Peregrine.lambdapure Require Import Syntax Eval ToANF CEval Correct Builtins.

Import ListNotations.
Local Open Scope bs_scope.
Local Open Scope list_scope.

(** ** Values *)

Fixpoint listK (ks : list kval) : kval :=
  match ks with
  | [] => KCtor nilInfo [] []
  | k :: ks => KCtor consInfo [k; listK ks] []
  end.

Definition plain_sc (sc : list (N * kval)) : bool :=
  forallb (fun '(_, w) => match w with KNum n => small n | _ => false end) sc.

Lemma rekind_erase : forall k, plain_data k = true -> rekind (erase k) = Some k.
Proof.
  fix IH 1. intros k H. destruct k as [| n | ind n | s | ci objs sc | f args | env kn ps body];
    cbn [plain_data] in H; try discriminate H.
  - reflexivity.
  - cbn [erase rekind]. unfold small in H. rewrite H. reflexivity.
  - cbn [erase rekind]. rewrite H. reflexivity.
  - apply andb_prop in H as [Ho Hs]. cbn [erase rekind].
    assert (Hgo : (fix go (l : list ival) : option (list kval) :=
                     match l with
                     | [] => Some []
                     | v :: l => match rekind v, go l with Some w, Some ws => Some (w :: ws) | _, _ => None end
                     end) (map erase objs) = Some objs).
    { revert Ho. clear - IH. induction objs as [| o objs IHo]; intros Ho; [reflexivity |].
      apply andb_prop in Ho as [H1 H2]. cbn [map]. rewrite (IH o H1), (IHo H2). reflexivity. }
    rewrite Hgo.
    assert (Hsc : forallb (fun '(_, n) => N.ltb n (2 ^ 63))
                    (map (fun '(k, w) => (k, match w with KNum n | KEnum _ n => n | _ => 0%N end)) sc) = true /\
                  map (fun '(k, n) => (k, KNum n))
                    (map (fun '(k, w) => (k, match w with KNum n | KEnum _ n => n | _ => 0%N end)) sc) = sc).
    { clear - Hs. induction sc as [| [k w] sc IHs]; [split; reflexivity |].
      cbn [forallb] in Hs. apply andb_prop in Hs as [Hw Hs]. destruct (IHs Hs) as [H1 H2].
      destruct w; try discriminate Hw. cbn [map forallb]. unfold small in Hw. rewrite Hw, H1, H2.
      split; reflexivity. }
    destruct Hsc as [-> ->]. reflexivity.
Qed.

Lemma rekind_listI ks : Forall (fun k => plain_data k = true) ks ->
  rekind (listI (map erase ks)) = Some (listK ks).
Proof.
  induction ks as [| k ks IH]; intros HF; [reflexivity |].
  inversion HF as [| ? ? Hk HF']; subst. cbn [map listI rekind].
  rewrite (rekind_erase k Hk), (IH HF'). reflexivity.
Qed.

(** A plain value that the interpreter reads as a list. *)
Inductive is_list : kval -> list kval -> Prop :=
| IL_nil : forall ci sc, ci_name ci = "List.nil" -> is_list (KCtor ci [] sc) []
| IL_cons : forall ci sc h t ks, ci_name ci = "List.cons" -> is_list t ks -> is_list (KCtor ci [h; t] sc) (h :: ks).

Lemma listOfI_inv : forall lk l, plain_data lk = true -> listOfI (erase lk) = Some l ->
  exists ks, l = map erase ks /\ is_list lk ks /\ Forall (fun k => plain_data k = true) ks.
Proof.
  fix IH 1. intros lk l Hp H.
  destruct lk as [| n | ind n | s | ci objs sc | f args | env kn ps body]; try discriminate H.
  destruct objs as [| h [| t [|]]]; cbn [erase map listOfI] in H; try discriminate H.
  - destruct (ci_name ci =? "List.nil") eqn:E; [| discriminate H]. injection H as <-.
    exists []. split; [reflexivity |]. split; [constructor; apply bs_eqb_eq; exact E | constructor].
  - destruct (ci_name ci =? "List.cons") eqn:E; [| discriminate H].
    destruct (listOfI (erase t)) as [l' |] eqn:Et; [| discriminate H]. injection H as <-.
    cbn [plain_data] in Hp. apply andb_prop in Hp as [Ho _]. apply andb_prop in Ho as [Hh Ho].
    apply andb_prop in Ho as [Ht _].
    destruct (IH t l' Ht Et) as (ks & -> & Hl & HF).
    exists (h :: ks). split; [reflexivity |]. split; [constructor; [apply bs_eqb_eq; exact E | exact Hl] |].
    constructor; assumption.
Qed.

Lemma V_ctor_inv cd G B ci objs sc v : V cd G B (KCtor ci objs sc) v ->
  exists c vs, lookup (cd_ctors cd) (ci_name ci) = Some c /\ v = Vconstr (c_tag c) vs /\
               Vfields cd G B objs sc (c_size c + c_usize c) (c_layout c) vs.
Proof. intros H. inversion H; subst. eauto. Qed.

Lemma find_def_name_in f B d : find_def f B = Some d -> name_in_fundefs B f.
Proof.
  induction B as [g t xs e B IH |]; simpl; [| discriminate].
  destruct (M.elt_eq f g) as [-> | _]; intros H; [left; reflexivity | right; auto].
Qed.

Ltac getset := repeat (rewrite M.gss || rewrite M.gso by (try congruence; try lia)).

Lemma kprim_inv f ar g vs r :
  bool_builtin f = false -> kprim f = Some (ar, g) -> g vs = Some r ->
  exists gi ri, impurePrims f = Some (ar, gi) /\ forallb plain_data vs = true /\
                gi (map erase vs) = Some ri /\ rekind ri = Some r.
Proof.
  intros Hbb Hk Hg. unfold kprim in Hk.
  destruct (impurePrims f) as [[ar' gi] |] eqn:Hi; [| discriminate Hk].
  assert (Har : ar' = ar) by (exact (f_equal (fun o : option (nat * (list kval -> option kval)) =>
                                         match o with Some q => fst q | None => 0 end) Hk)).
  subst ar'.
  pose proof (f_equal (fun o : option (nat * (list kval -> option kval)) =>
                         match o with Some q => snd q | None => fun _ => None end) Hk) as Hg2.
  cbv beta iota delta [snd] in Hg2. subst g. cbv beta in Hg.
  destruct (kguard _ _ _); [| discriminate Hg].
  destruct (forallb plain_data vs) eqn:Hp; [| discriminate Hg].
  destruct (gi (map erase vs)) as [ri |] eqn:Hr; [| discriminate Hg].
  exists gi, ri. split; [reflexivity |]. split; [first [assumption | reflexivity] |]. split; [first [assumption | reflexivity] |].
  rewrite Hbb in Hg. destruct ri; exact Hg.
Qed.

Lemma arrOfI_inv a l : plain_data a = true -> arrOfI (erase a) = Some l ->
  exists ci lk sc, a = KCtor ci [lk] sc /\ ci_name ci = "Array.mk" /\ plain_data lk = true /\
                   listOfI (erase lk) = Some l.
Proof.
  intros Hp H. destruct a as [| n | ind n | s | ci objs sc | f args | env kn ps body]; try discriminate H.
  destruct objs as [| lk [|]]; cbn [erase map arrOfI] in H; try discriminate H.
  destruct (ci_name ci =? "Array.mk") eqn:E; [| discriminate H].
  cbn [plain_data] in Hp. apply andb_prop in Hp as [Ho _]. apply andb_prop in Ho as [Hl _].
  exists ci, lk, sc. split; [reflexivity |]. split; [apply bs_eqb_eq; exact E |]. auto.
Qed.

Lemma Forall2_3 {A C} (R : A -> C -> Prop) a b c a' b' c' :
  Forall2 R [a; b; c] [a'; b'; c'] -> R a a' /\ R b b' /\ R c c'.
Proof. intros H. inversion H as [| ? ? ? ? Q1 Q2]. inversion Q2 as [| ? ? ? ? Q3 Q4]. inversion Q4. auto. Qed.

Fixpoint lset {A} (l : list A) (n : nat) (a : A) : list A :=
  match l, n with
  | [], _ => []
  | _ :: l, O => a :: l
  | x :: l, S n => x :: lset l n a
  end.

Lemma nlist_set_lset {A} (l : list A) i a : nlist_set l i a = lset l (N.to_nat i) a.
Proof.
  unfold nlist_set. generalize (N.to_nat i) as n. clear i.
  induction l as [| x l IH]; intros n; [destruct n; reflexivity |].
  destruct n as [| n]; [reflexivity |].
  change (Nat.ltb (S n) (length (x :: l))) with (Nat.ltb n (length l)).
  specialize (IH n). destruct (Nat.ltb n (length l)) eqn:E; simpl; rewrite <- IH; reflexivity.
Qed.

Lemma lset_map {A B} (g : A -> B) l n a : lset (map g l) n (g a) = map g (lset l n a).
Proof. revert n. induction l as [| x l IH]; intros [| n]; simpl; congruence. Qed.

Lemma lset_Forall {A} (P : A -> Prop) l n a : Forall P l -> P a -> Forall P (lset l n a).
Proof.
  revert n. induction l as [| x l IH]; intros [| n] HF Ha; simpl; auto;
    inversion HF; subst; constructor; auto.
Qed.

Lemma removelast_map {A B} (g : A -> B) l : removelast (map g l) = map g (removelast l).
Proof. induction l as [| x [| y l] IH]; simpl in *; auto. rewrite IH. reflexivity. Qed.

Lemma Forall_removelast {A} (P : A -> Prop) l : Forall P l -> Forall P (removelast l).
Proof. induction l as [| x [| y l] IH]; intros HF; simpl; auto; inversion HF; subst; constructor; auto. Qed.

Lemma Forall2_6 {A C} (R : A -> C -> Prop) a b c d e f a' b' c' d' e' f' :
  Forall2 R [a; b; c; d; e; f] [a'; b'; c'; d'; e'; f'] ->
  R a a' /\ R b b' /\ R c c' /\ R d d' /\ R e e' /\ R f f'.
Proof.
  intros H. apply Forall2_cons_iff in H as [H1 H].
  apply Forall2_cons_iff in H as [H2 H]. apply Forall2_cons_iff in H as [H3 H].
  apply Forall2_cons_iff in H as [H4 H]. apply Forall2_cons_iff in H as [H5 H].
  apply Forall2_cons_iff in H as [H6 H]. repeat split; assumption.
Qed.

Lemma Forall2_4 {A C} (R : A -> C -> Prop) a b c d a' b' c' d' :
  Forall2 R [a; b; c; d] [a'; b'; c'; d'] -> R a a' /\ R b b' /\ R c c' /\ R d d'.
Proof.
  intros H. inversion H as [| ? ? ? ? Q1 Q2]. inversion Q2 as [| ? ? ? ? Q3 Q4].
  inversion Q4 as [| ? ? ? ? Q5 Q6]. inversion Q6. auto.
Qed.

Lemma forallb_plain_4 a b c d : forallb plain_data [a; b; c; d] = true ->
  plain_data a = true /\ plain_data b = true /\ plain_data c = true /\ plain_data d = true.
Proof. simpl. intros H. repeat (apply andb_prop in H as [? H]). auto. Qed.

Lemma plain_num k n : plain_data k = true -> erase k = INum n -> k = KNum n /\ small n = true.
Proof. destruct k; simpl; intros H E; try discriminate; try discriminate E. injection E as ->. auto. Qed.

Lemma forallb_plain_3 a b c : forallb plain_data [a; b; c] = true ->
  plain_data a = true /\ plain_data b = true /\ plain_data c = true.
Proof. simpl. intros H. repeat (apply andb_prop in H as [? H]). auto. Qed.

Lemma forallb_plain_2 a b : forallb plain_data [a; b] = true -> plain_data a = true /\ plain_data b = true.
Proof. simpl. intros H. repeat (apply andb_prop in H as [? H]). auto. Qed.

(** ** Lists in λANF *)

Section Lists.
  Variables (p : program) (G : genv) (B : fundefs).
  Variables (cnil ccons carr : cinfo) (tn tc ta : ctor_tag) (i1 i2 : ctor_ty_info).
  Hypothesis Hnil : lookup (cd_ctors (cd p)) "List.nil" = Some cnil.
  Hypothesis Hcons : lookup (cd_ctors (cd p)) "List.cons" = Some ccons.
  Hypothesis Harr : lookup (cd_ctors (cd p)) "Array.mk" = Some carr.
  Hypothesis Hlnil : c_layout cnil = [].
  Hypothesis Hlcons : exists t0 t1, c_layout ccons = [FObject 0 t0; FObject 1 t1].
  Hypothesis Hlarr : exists t0, c_layout carr = [FObject 0 t0].
  Hypothesis Htn : c_tag cnil = tn.
  Hypothesis Htc : c_tag ccons = tc.
  Hypothesis Hta : c_tag carr = ta.
  Hypothesis Hne : tn <> tc.
  Hypothesis Hi1 : M.get tn (cenv p) = Some i1.
  Hypothesis Hi2 : M.get tc (cenv p) = Some i2.
  Hypothesis Hind : ctor_ind_tag i1 = ctor_ind_tag i2.

  Notation V := (V (cd p) G B).

  Inductive Vlist : list kval -> val -> Prop :=
  | VL_nil : Vlist [] (Vconstr tn [])
  | VL_cons : forall k ks v vs, V k v -> Vlist ks vs -> Vlist (k :: ks) (Vconstr tc [v; vs]).

  Lemma is_list_V : forall lk ks v, is_list lk ks -> V lk v -> Vlist ks v.
  Proof.
    intros lk ks v Hl. revert v. induction Hl as [ci sc Hn | ci sc h t ks Hn Hl IH]; intros v HV.
    - apply V_ctor_inv in HV as (c & vs & Hc & -> & Hf). rewrite Hn, Hnil in Hc. injection Hc as <-.
      rewrite Hlnil in Hf. inversion Hf; subst. rewrite Htn. constructor.
    - apply V_ctor_inv in HV as (c & vs & Hc & -> & Hf). rewrite Hn, Hcons in Hc. injection Hc as <-.
      destruct Hlcons as (t0 & t1 & Hlay). rewrite Hlay in Hf.
      inversion Hf as [| ? ? ? ? ? o v1 lay vs1 Ho Hv1 Hf1 | |]; subst.
      inversion Hf1 as [| ? ? ? ? ? o' v2 lay' vs2 Ho' Hv2 Hf2 | |]; subst.
      inversion Hf2; subst. cbn in Ho, Ho'. injection Ho as <-. injection Ho' as <-.
      rewrite Htc. constructor; [exact Hv1 | apply IH; exact Hv2].
  Qed.

  Lemma Vlist_V : forall ks v, Vlist ks v -> V (listK ks) v.
  Proof.
    induction 1 as [| k ks v vs Hk Hl IH].
    - rewrite <- Htn. eapply V_ctor; [exact Hnil |]. rewrite Hlnil. constructor.
    - rewrite <- Htc. eapply V_ctor; [exact Hcons |]. destruct Hlcons as (t0 & t1 & ->).
      econstructor; [reflexivity | exact Hk |]. econstructor; [reflexivity | exact IH | constructor].
  Qed.

  Lemma Vlist_app ks k v1 v2 : Vlist ks v1 -> Vlist [k] v2 -> True.
  Proof. auto. Qed.

  Lemma Hcc e1 e2 t : t = tn \/ t = tc -> caseConsistent (cenv p) [(tn, e1); (tc, e2)] t.
  Proof.
    intros [-> | ->].
    - econstructor; [exact Hi1 | exact Hi1 | reflexivity |].
      econstructor; [exact Hi1 | exact Hi2 | congruence | constructor].
    - econstructor; [exact Hi2 | exact Hi1 | congruence |].
      econstructor; [exact Hi2 | exact Hi2 | reflexivity | constructor].
  Qed.

  Ltac ftag := cbn [findtag]; repeat (destruct (M.elt_eq _ _); try congruence); reflexivity.


  (** The array of a value related to a λANF value. *)
  Lemma array_V a av l : plain_data a = true -> arrOfI (erase a) = Some l -> V a av ->
    exists ks lv, av = Vconstr ta [lv] /\ Vlist ks lv /\ l = map erase ks /\
                  Forall (fun k => plain_data k = true) ks.
  Proof.
    intros Hp Ha HV. destruct (arrOfI_inv _ _ Hp Ha) as (ci & lk & sc & -> & Hn & Hpl & Hl).
    destruct (listOfI_inv _ _ Hpl Hl) as (ks & -> & Hil & HF).
    apply V_ctor_inv in HV as (c & vs & Hc & -> & Hf). rewrite Hn, Harr in Hc. injection Hc as <-.
    destruct Hlarr as (t0 & Hlay). rewrite Hlay in Hf.
    inversion Hf as [| ? ? ? ? ? o v1 lay vs1 Ho Hv1 Hf1 | |]; subst.
    inversion Hf1; subst. cbn in Ho. injection Ho as <-.
    exists ks, v1. try rewrite Hta. split; [reflexivity |]. split; [eapply is_list_V; eauto |]. auto.
  Qed.

  Lemma V_array ks lv : Vlist ks lv -> V (KCtor arrInfo [listK ks] []) (Vconstr ta [lv]).
  Proof.
    intros Hl. rewrite <- Hta. eapply V_ctor; [exact Harr |]. destruct Hlarr as (t0 & ->).
    econstructor; [reflexivity | apply Vlist_V; exact Hl | constructor].
  Qed.

  Lemma spec_mkEmpty f fv w' p1 p2 n0 r0 :
    (f = "Array.mkEmpty" \/ f = "Array.emptyWithCapacity") ->
    lookup (g_globals G) f = Some (GFun fv 2 w') ->
    find_def fv B = Some (ft 2, [p1; p2], Econstr n0 tn [] (Econstr r0 ta [n0] (Ehalt r0))) ->
    n0 <> r0 ->
    builtin_spec p G B f.
  Proof.
    intros Hf Hglob Hfd Hnr fv' ar w'' vs ws r g Hg Hk HF Hl Hgv.
    rewrite Hglob in Hg. injection Hg as <- <- <-.
    destruct vs as [| a [| b [|]]]; try (simpl in Hl; discriminate Hl).
    destruct ws as [| wa [| wb [|]]]; try (apply Forall2_length' in HF; discriminate HF).
    assert (Hbb : bool_builtin f = false) by (destruct Hf as [-> | ->]; reflexivity).
    destruct (kprim_inv _ _ _ _ _ Hbb Hk Hgv) as (gi & ri & Hi & Hp & Hgi & Hr).
    assert (Hi' : impurePrims f = Some (2, fun _ => Some (arrI []))) by (destruct Hf as [-> | ->]; reflexivity).
    rewrite Hi' in Hi. injection Hi as <-. injection Hgi as <-. cbn in Hr. injection Hr as <-.
    eexists [p1; p2], _, _, (Vconstr ta [Vconstr tn []]), _.
    split; [exact Hfd |]. split; [reflexivity |]. split.
    - eapply BStep_constr; [reflexivity | reflexivity |].
      eapply BStep_constr; [cbn [get_list]; getset; reflexivity | reflexivity |].
      apply BStep_halt. getset. reflexivity.
    - change (KCtor arrInfo [KCtor nilInfo [] []] []) with (KCtor arrInfo [listK []] []).
      apply V_array. constructor.
  Qed.

  Lemma spec_toList fv w' p1 p2 l0 :
    lookup (g_globals G) "Array.toList" = Some (GFun fv 2 w') ->
    find_def fv B = Some (ft 2, [p1; p2], Eproj l0 ta 0 p2 (Ehalt l0)) -> p1 <> p2 ->
    builtin_spec p G B "Array.toList".
  Proof.
    intros Hglob Hfd H12 fv' ar w'' vs ws r g Hg Hk HF Hl Hgv.
    rewrite Hglob in Hg. injection Hg as <- <- <-.
    destruct vs as [| a [| b [|]]]; try (simpl in Hl; discriminate Hl).
    destruct ws as [| wa [| wb [|]]]; try (apply Forall2_length' in HF; discriminate HF).
    apply Forall2_2 in HF as [Ha Hb].
    destruct (kprim_inv "Array.toList" _ _ _ _ eq_refl Hk Hgv) as (gi & ri & Hi & Hp & Hgi & Hr).
    cbn in Hi. injection Hi as <-. cbn [map] in Hgi.
    destruct (arrOfI (erase b)) as [l |] eqn:Hab; [| discriminate Hgi]. cbn in Hgi. injection Hgi as <-.
    apply forallb_plain_2 in Hp as [_ Hpb].
    destruct (array_V _ _ _ Hpb Hab Hb) as (ks & lv & -> & Hvl & -> & HFp).
    rewrite (rekind_listI _ HFp) in Hr. injection Hr as <-.
    eexists [p1; p2], _, _, lv, _.
    split; [exact Hfd |]. split; [reflexivity |]. split.
    - eapply BStep_proj; [getset; reflexivity | reflexivity |]. apply BStep_halt. getset. reflexivity.
    - apply Vlist_V. exact Hvl.
  Qed.



  (** [snoc l x] ([lf_snoc] of [list_fundefs]). *)
  Section Snoc.
  Variables (fsnoc l x n r h t t' r2 : var).
  Definition snoc_body : exp :=
    Ecase l [(tn, Econstr n tn [] (Econstr r tc [x; n] (Ehalt r)));
             (tc, Eproj h tc 0 l (Eproj t tc 1 l
                    (Eletapp t' fsnoc (ft 2) [t; x] (Econstr r2 tc [h; t'] (Ehalt r2)))))].
  Hypothesis Hsnoc : find_def fsnoc B = Some (ft 2, [l; x], snoc_body).
  Hypothesis Hord : (fsnoc < l /\ l < x /\ x < n /\ n < r /\ r < h /\ h < t /\ t < t' /\ t' < r2)%positive.

  Lemma snoc_eval : forall ks lv k kv,
    Vlist ks lv -> V k kv ->
    exists v c, bstep_e (pr p) (cenv p)
                  (M.set l lv (M.set x kv (def_funs B B (M.empty _) (M.empty _))))
                  snoc_body v c /\ Vlist (ks ++ [k]) v.
  Proof.
    destruct Hord as (O1 & O2 & O3 & O4 & O5 & O6 & O7 & O8).
    induction ks as [| k0 ks IH]; intros lv k kv Hl Hk; inversion Hl as [| k0' ks' hv tv Hh Ht]; subst.
    - eexists _, _. split; [| constructor; [exact Hk | constructor]].
      eapply BStep_case; [getset; reflexivity | apply Hcc; auto | ftag |].
      eapply BStep_constr; [reflexivity | reflexivity |].
      eapply BStep_constr; [cbn [get_list]; getset; reflexivity | reflexivity |].
      apply BStep_halt. getset. reflexivity.
    - destruct (IH tv k kv Ht Hk) as (v & c & Hb & Hv).
      eexists _, _. split; [| simpl; constructor; [exact Hh | exact Hv]].
      eapply BStep_case; [getset; reflexivity | apply Hcc; auto | ftag |].
      eapply BStep_proj; [getset; reflexivity | reflexivity |].
      eapply BStep_proj; [getset; reflexivity | reflexivity |].
      eapply BStep_letapp.
      + getset. apply def_funs_eq. eapply find_def_name_in. exact Hsnoc.
      + cbn [get_list]. getset. reflexivity.
      + exact Hsnoc.
      + reflexivity.
      + exact Hb.
      + eapply BStep_constr; [cbn [get_list]; getset; reflexivity | reflexivity |].
        apply BStep_halt. getset. reflexivity.
  Qed.
  End Snoc.

  (** [length l] ([lf_len] of [list_fundefs]). *)
  Section Len.
  Variables (flen l z t m o m' : var).
  Definition len_body : exp :=
    Ecase l [(tn, Eprim_val z (prim_int 0) (Ehalt z));
             (tc, Eproj t tc 1 l (Eletapp m flen (ft 1) [t]
                    (Eprim_val o (prim_int 1) (Eprim m' (pop "add") [m; o] (Ehalt m')))))].
  Hypothesis Hlen : find_def flen B = Some (ft 1, [l], len_body).
  Hypothesis Hord : (flen < l /\ l < z /\ z < t /\ t < m /\ m < o /\ o < m')%positive.

  Lemma len_eval : forall ks lv,
    Vlist ks lv -> (N.of_nat (length ks) < 2 ^ 63)%N ->
    exists c, bstep_e (pr p) (cenv p) (M.set l lv (def_funs B B (M.empty _) (M.empty _)))
                      len_body (num_val (N.of_nat (length ks))) c.
  Proof.
    destruct Hord as (O1 & O2 & O3 & O4 & O5 & O6).
    induction ks as [| k0 ks IH]; intros lv Hl Hs; inversion Hl as [| k0' ks' hv tv Hh Ht]; subst.
    - eexists. eapply BStep_case; [getset; reflexivity | apply Hcc; auto | ftag |].
      eapply BStep_prim_val; [reflexivity |]. apply BStep_halt. getset. reflexivity.
    - simpl length in Hs. destruct (IH tv Ht ltac:(lia)) as (c & Hb).
      eexists. eapply BStep_case; [getset; reflexivity | apply Hcc; auto | ftag |].
      eapply BStep_proj; [getset; reflexivity | reflexivity |].
      eapply BStep_letapp.
      + getset. apply def_funs_eq. eapply find_def_name_in. exact Hlen.
      + cbn [get_list]. getset. reflexivity.
      + exact Hlen.
      + reflexivity.
      + exact Hb.
      + eapply BStep_prim_val; [reflexivity |].
        eapply BStep_prim with (v := num_val (N.of_nat (length (k0 :: ks))));
          [cbn [get_list]; getset; reflexivity | apply (pr_get p "add" (fun _ _ => eq_refl)) | | reflexivity |].
        * cbn [prim_impl]. unfold num_val, prim_int. cbn.
          assert (E : (of_Z (Z.of_N (N.of_nat (length ks))) + 1)%uint63 = of_pos (Pos.of_succ_nat (length ks))).
          { replace 1%uint63 with (of_Z (Z.of_N 1)) by reflexivity. rewrite of_Z_add by lia.
            change (of_pos (Pos.of_succ_nat (length ks))) with (of_Z (Zpos (Pos.of_succ_nat (length ks)))).
            f_equal. rewrite Zpos_P_of_succ_nat. lia. }
          unfold vint. rewrite E. reflexivity.
        * apply BStep_halt. getset. reflexivity.
  Qed.
  End Len.


  (** [nth l i d] ([lf_nth] of [list_fundefs]). *)
  Section Nth.
  Variables (fT tT : ctor_tag) (j1 j2 : ctor_ty_info).
  Hypothesis Hbool : bool_ok p fT tT.
  Hypothesis Hft : fT <> tT.
  Hypothesis Hj1 : M.get fT (cenv p) = Some j1.
  Hypothesis Hj2 : M.get tT (cenv p) = Some j2.
  Hypothesis Hjind : ctor_ind_tag j1 = ctor_ind_tag j2.
  Variables (fnth l i d h t z c o i' r : var).
  Definition nth_body : exp :=
    Ecase l [(tn, Ehalt d);
             (tc, Eproj h tc 0 l (Eproj t tc 1 l
                    (Eprim_val z (prim_int 0) (Eprim c (pop "eqb") [i; z]
                      (Ecase c [(tT, Ehalt h);
                                (fT, Eprim_val o (prim_int 1) (Eprim i' (pop "sub") [i; o]
                                       (Eletapp r fnth (ft 3) [t; i'; d] (Ehalt r))))])))))].
  Hypothesis Hnth : find_def fnth B = Some (ft 3, [l; i; d], nth_body).
  Hypothesis Hord : (fnth < l /\ l < i /\ i < d /\ d < h /\ h < t /\ t < z /\ z < c /\ c < o /\ o < i' /\ i' < r)%positive.

  Lemma Hccb e1 e2 tg : tg = fT \/ tg = tT -> caseConsistent (cenv p) [(tT, e1); (fT, e2)] tg.
  Proof.
    intros [-> | ->].
    - econstructor; [exact Hj1 | exact Hj2 | congruence |].
      econstructor; [exact Hj1 | exact Hj1 | reflexivity | constructor].
    - econstructor; [exact Hj2 | exact Hj2 | reflexivity |].
      econstructor; [exact Hj2 | exact Hj1 | congruence | constructor].
  Qed.

  Lemma nth_eval : forall ks lv nn dv,
    Vlist ks lv -> (nn < 2 ^ 63)%N ->
    exists v k, bstep_e (pr p) (cenv p)
                  (M.set l lv (M.set i (num_val nn) (M.set d dv (def_funs B B (M.empty _) (M.empty _)))))
                  nth_body v k /\
                match nth_error ks (N.to_nat nn) with Some kv => V kv v | None => v = dv end.
  Proof.
    destruct Hord as (O1 & O2 & O3 & O4 & O5 & O6 & O7 & O8 & O9 & O10).
    pose proof (bool_ok_tags p _ _ Hbool) as Htags.
    induction ks as [| k0 ks IH]; intros lv nn dv Hl Hs; inversion Hl as [| k0' ks' hv tv Hh Ht]; subst.
    - eexists _, _. split.
      + eapply BStep_case; [getset; reflexivity | apply Hcc; auto | ftag |]. apply BStep_halt. getset. reflexivity.
      + destruct (N.to_nat nn); reflexivity.
    - destruct (N.eq_dec nn 0) as [-> | Hnz].
      + eexists _, _. split.
        * eapply BStep_case; [getset; reflexivity | apply Hcc; auto | ftag |].
          eapply BStep_proj; [getset; reflexivity | reflexivity |].
          eapply BStep_proj; [getset; reflexivity | reflexivity |].
          eapply BStep_prim_val; [reflexivity |].
          eapply BStep_prim; [cbn [get_list]; getset; reflexivity | apply (pr_get p "eqb" (fun _ _ => eq_refl)) | | reflexivity |].
          { rewrite Htags. cbn [fst snd prim_impl]. unfold num_val, prim_int. cbn.
            reflexivity. }
          eapply BStep_case; [getset; reflexivity | apply Hccb; auto | ftag |].
          apply BStep_halt. getset. reflexivity.
        * exact Hh.
      + destruct (IH tv (nn - 1)%N dv Ht ltac:(lia)) as (v & k & Hb & Hv).
        eexists _, _. split.
        * eapply BStep_case; [getset; reflexivity | apply Hcc; auto | ftag |].
          eapply BStep_proj; [getset; reflexivity | reflexivity |].
          eapply BStep_proj; [getset; reflexivity | reflexivity |].
          eapply BStep_prim_val; [reflexivity |].
          eapply BStep_prim; [cbn [get_list]; getset; reflexivity | apply (pr_get p "eqb" (fun _ _ => eq_refl)) | | reflexivity |].
          { rewrite Htags. cbn [fst snd prim_impl]. unfold num_val, prim_int. cbn.
            replace (of_Z (Z.of_N nn) =? 0)%uint63 with false; [reflexivity |]. symmetry. change 0%uint63 with (of_Z (Z.of_N 0)). rewrite of_Z_eqb by lia. apply N.eqb_neq. exact Hnz. }
          
          eapply BStep_case; [getset; reflexivity | apply Hccb; auto | ftag |].
          eapply BStep_prim_val; [reflexivity |].
          eapply BStep_prim with (v := num_val (nn - 1));
            [cbn [get_list]; getset; reflexivity | apply (pr_get p "sub" (fun _ _ => eq_refl)) | | reflexivity |].
          { cbn [prim_impl]. unfold num_val, prim_int. cbn.
            replace 1%uint63 with (of_Z (Z.of_N 1)) by reflexivity. rewrite of_Z_sub by lia. reflexivity. }
          eapply BStep_letapp.
          -- getset. apply def_funs_eq. eapply find_def_name_in. exact Hnth.
          -- cbn [get_list]. getset. reflexivity.
          -- exact Hnth.
          -- reflexivity.
          -- exact Hb.
          -- apply BStep_halt. getset. reflexivity.
        * apply N.eqb_neq in Hnz.
          replace (N.to_nat nn) with (S (N.to_nat (nn - 1))) by lia. exact Hv.
  Qed.
  End Nth.


  Lemma spec_get f fv w' p1 p2 p3 p4 l0 b0 r0 fT tT j1 j2 fnth l i d h t z c o i' r :
    (f = "Array.getInternal" \/ f = "Array.uget") ->
    bool_ok p fT tT -> fT <> tT -> M.get fT (cenv p) = Some j1 -> M.get tT (cenv p) = Some j2 ->
    ctor_ind_tag j1 = ctor_ind_tag j2 ->
    lookup (g_globals G) f = Some (GFun fv 4 w') ->
    find_def fv B = Some (ft 4, [p1; p2; p3; p4],
      Eproj l0 ta 0 p2 (Econstr b0 box_tag [] (Eletapp r0 fnth (ft 3) [l0; p3; b0] (Ehalt r0)))) ->
    find_def fnth B = Some (ft 3, [l; i; d], nth_body fT tT fnth l i d h t z c o i' r) ->
    (fnth < l /\ l < i /\ i < d /\ d < h /\ h < t /\ t < z /\ z < c /\ c < o /\ o < i' /\ i' < r)%positive ->
    (fnth < p1 /\ p1 < p2 /\ p2 < p3 /\ p3 < p4 /\ p4 < l0 /\ l0 < b0 /\ b0 < r0)%positive ->
    builtin_spec p G B f.
  Proof.
    intros Hf Hbool Hft Hj1 Hj2 Hjind Hglob Hfd Hnt Hord (O1 & O2 & O3 & O4 & O5 & O6 & O7)
           fv' ar w'' vs ws res g Hg Hk HF Hl Hgv.
    rewrite Hglob in Hg. injection Hg as <- <- <-.
    destruct vs as [| a [| b [| cc [| dd [|]]]]]; try (simpl in Hl; discriminate Hl).
    destruct ws as [| wa [| wb [| wc [| wd [|]]]]]; try (apply Forall2_length' in HF; discriminate HF).
    apply Forall2_4 in HF as (Ha & Hb & Hc & Hd).
    assert (Hbb : bool_builtin f = false) by (destruct Hf as [-> | ->]; reflexivity).
    destruct (kprim_inv _ _ _ _ _ Hbb Hk Hgv) as (gi & ri & Hi & Hp & Hgi & Hr).
    assert (Hi' : impurePrims f = Some (4, fun vs => match vs with
                       | [_; a; INum i; _] => match arrOfI a with Some l => nth_opt l i | None => None end
                       | _ => None end)) by (destruct Hf as [-> | ->]; reflexivity).
    rewrite Hi' in Hi. injection Hi as <-. cbn [map] in Hgi.
    apply forallb_plain_4 in Hp as (_ & Hpb & Hpc & _).
    destruct (erase cc) as [| nn | | | | ] eqn:Ec; try discriminate Hgi.
    destruct (plain_num _ _ Hpc Ec) as [-> Hsn].
    destruct (arrOfI (erase b)) as [ls |] eqn:Hab; [| discriminate Hgi].
    destruct (array_V _ _ _ Hpb Hab Hb) as (ks & lv & -> & Hvl & -> & HFp).
    apply V_KNum_inv in Hc as [-> _]. unfold small in Hsn. apply N.ltb_lt in Hsn.
    unfold nth_opt in Hgi. rewrite nth_error_map in Hgi.
    destruct (nth_error ks (N.to_nat nn)) as [kv |] eqn:Hn; [| discriminate Hgi]. cbn in Hgi. injection Hgi as <-.
    assert (Hpk : plain_data kv = true).
    { rewrite Forall_forall in HFp. apply HFp. eapply nth_error_In. exact Hn. }
    rewrite (rekind_erase _ Hpk) in Hr. injection Hr as <-.
    destruct (nth_eval fT tT j1 j2 Hbool Hft Hj1 Hj2 Hjind fnth l i d h t z c o i' r Hnt Hord ks lv nn
                (Vconstr box_tag []) Hvl Hsn) as (v & k & Hbv & Hv).
    rewrite Hn in Hv.
    eexists [p1; p2; p3; p4], _, _, v, _.
    split; [exact Hfd |]. split; [reflexivity |]. split; [| exact Hv].
    eapply BStep_proj; [getset; reflexivity | reflexivity |].
    eapply BStep_constr; [reflexivity | reflexivity |].
    eapply BStep_letapp.
    - getset. apply def_funs_eq. eapply find_def_name_in. exact Hnt.
    - cbn [get_list]. getset. reflexivity.
    - exact Hnt.
    - reflexivity.
    - exact Hbv.
    - apply BStep_halt. getset. reflexivity.
  Qed.

  Lemma spec_getd fv w' p1 p2 p3 p4 l0 r0 fT tT j1 j2 fnth l i d h t z c o i' r :
    bool_ok p fT tT -> fT <> tT -> M.get fT (cenv p) = Some j1 -> M.get tT (cenv p) = Some j2 ->
    ctor_ind_tag j1 = ctor_ind_tag j2 ->
    lookup (g_globals G) "Array.get!Internal" = Some (GFun fv 4 w') ->
    find_def fv B = Some (ft 4, [p1; p2; p3; p4],
      Eproj l0 ta 0 p3 (Eletapp r0 fnth (ft 3) [l0; p4; p2] (Ehalt r0))) ->
    find_def fnth B = Some (ft 3, [l; i; d], nth_body fT tT fnth l i d h t z c o i' r) ->
    (fnth < l /\ l < i /\ i < d /\ d < h /\ h < t /\ t < z /\ z < c /\ c < o /\ o < i' /\ i' < r)%positive ->
    (fnth < p1 /\ p1 < p2 /\ p2 < p3 /\ p3 < p4 /\ p4 < l0 /\ l0 < r0)%positive ->
    builtin_spec p G B "Array.get!Internal".
  Proof.
    intros Hbool Hft Hj1 Hj2 Hjind Hglob Hfd Hnt Hord (O1 & O2 & O3 & O4 & O5 & O6)
           fv' ar w'' vs ws res g Hg Hk HF Hl Hgv.
    rewrite Hglob in Hg. injection Hg as <- <- <-.
    destruct vs as [| a [| b [| cc [| dd [|]]]]]; try (simpl in Hl; discriminate Hl).
    destruct ws as [| wa [| wb [| wc [| wd [|]]]]]; try (apply Forall2_length' in HF; discriminate HF).
    apply Forall2_4 in HF as (Ha & Hb & Hc & Hd).
    destruct (kprim_inv "Array.get!Internal" _ _ _ _ eq_refl Hk Hgv) as (gi & ri & Hi & Hp & Hgi & Hr).
    cbn in Hi. injection Hi as <-. cbn [map] in Hgi.
    apply forallb_plain_4 in Hp as (_ & Hpb & Hpc & Hpd).
    destruct (erase dd) as [| nn | | | | ] eqn:Ed; try discriminate Hgi.
    destruct (plain_num _ _ Hpd Ed) as [-> Hsn].
    destruct (arrOfI (erase cc)) as [ls |] eqn:Hab; [| discriminate Hgi].
    destruct (array_V _ _ _ Hpc Hab Hc) as (ks & lv & -> & Hvl & -> & HFp).
    apply V_KNum_inv in Hd as [-> _]. unfold small in Hsn. apply N.ltb_lt in Hsn.
    cbn in Hgi. injection Hgi as <-.
    destruct (nth_eval fT tT j1 j2 Hbool Hft Hj1 Hj2 Hjind fnth l i d h t z c o i' r Hnt Hord ks lv nn
                wb Hvl Hsn) as (v & k & Hbv & Hv).
    eexists [p1; p2; p3; p4], _, _, v, _.
    split; [exact Hfd |]. split; [reflexivity |]. split.
    - eapply BStep_proj; [getset; reflexivity | reflexivity |].
      eapply BStep_letapp.
      + getset. apply def_funs_eq. eapply find_def_name_in. exact Hnt.
      + cbn [get_list]. getset. reflexivity.
      + exact Hnt.
      + reflexivity.
      + exact Hbv.
      + apply BStep_halt. getset. reflexivity.
    - unfold nth_opt in Hr. rewrite nth_error_map in Hr.
      destruct (nth_error ks (N.to_nat nn)) as [kv |] eqn:Hn.
      + assert (Hpk : plain_data kv = true).
        { rewrite Forall_forall in HFp. apply HFp. eapply nth_error_In. exact Hn. }
        cbn in Hr. rewrite (rekind_erase _ Hpk) in Hr. injection Hr as <-. exact Hv.
      + cbn in Hr. rewrite (rekind_erase _ Hpb) in Hr. injection Hr as <-. subst v. exact Hb.
  Qed.


  (** [set l i v] ([lf_set] of [list_fundefs]). *)
  Section SetL.
  Variables (fT tT : ctor_tag) (j1 j2 : ctor_ty_info).
  Hypothesis Hbool : bool_ok p fT tT.
  Hypothesis Hft : fT <> tT.
  Hypothesis Hj1 : M.get fT (cenv p) = Some j1.
  Hypothesis Hj2 : M.get tT (cenv p) = Some j2.
  Hypothesis Hjind : ctor_ind_tag j1 = ctor_ind_tag j2.
  Variables (fset l i v h t z c r o i' t' r' : var).
  Definition set_body : exp :=
    Ecase l [(tn, Ehalt l);
             (tc, Eproj h tc 0 l (Eproj t tc 1 l
                    (Eprim_val z (prim_int 0) (Eprim c (pop "eqb") [i; z]
                      (Ecase c [(tT, Econstr r tc [v; t] (Ehalt r));
                                (fT, Eprim_val o (prim_int 1) (Eprim i' (pop "sub") [i; o]
                                       (Eletapp t' fset (ft 3) [t; i'; v]
                                          (Econstr r' tc [h; t'] (Ehalt r')))))])))))].
  Hypothesis Hset : find_def fset B = Some (ft 3, [l; i; v], set_body).
  Hypothesis Hord : (fset < l /\ l < i /\ i < v /\ v < h /\ h < t /\ t < z /\ z < c /\ c < r /\ r < o /\
                     o < i' /\ i' < t' /\ t' < r')%positive.

  Lemma Hccb' e1 e2 tg : tg = fT \/ tg = tT -> caseConsistent (cenv p) [(tT, e1); (fT, e2)] tg.
  Proof.
    intros [-> | ->].
    - econstructor; [exact Hj1 | exact Hj2 | congruence |].
      econstructor; [exact Hj1 | exact Hj1 | reflexivity | constructor].
    - econstructor; [exact Hj2 | exact Hj2 | reflexivity |].
      econstructor; [exact Hj2 | exact Hj1 | congruence | constructor].
  Qed.

  Lemma set_eval : forall ks lv nn kv vv,
    Vlist ks lv -> (nn < 2 ^ 63)%N -> V kv vv ->
    exists w k, bstep_e (pr p) (cenv p)
                  (M.set l lv (M.set i (num_val nn) (M.set v vv (def_funs B B (M.empty _) (M.empty _)))))
                  set_body w k /\ Vlist (lset ks (N.to_nat nn) kv) w.
  Proof.
    destruct Hord as (O1 & O2 & O3 & O4 & O5 & O6 & O7 & O8 & O9 & O10 & O11 & O12).
    pose proof (bool_ok_tags p _ _ Hbool) as Htags.
    induction ks as [| k0 ks IH]; intros lv nn kv vv Hl Hs Hkv; inversion Hl as [| k0' ks' hv tv Hh Ht]; subst.
    - eexists _, _. split.
      + eapply BStep_case; [getset; reflexivity | apply Hcc; auto | ftag |]. apply BStep_halt. getset. reflexivity.
      + destruct (N.to_nat nn); constructor.
    - destruct (N.eq_dec nn 0) as [-> | Hnz].
      + eexists _, _. split.
        * eapply BStep_case; [getset; reflexivity | apply Hcc; auto | ftag |].
          eapply BStep_proj; [getset; reflexivity | reflexivity |].
          eapply BStep_proj; [getset; reflexivity | reflexivity |].
          eapply BStep_prim_val; [reflexivity |].
          eapply BStep_prim; [cbn [get_list]; getset; reflexivity | apply (pr_get p "eqb" (fun _ _ => eq_refl)) | | reflexivity |].
          { rewrite Htags. cbn [fst snd prim_impl]. unfold num_val, prim_int. cbn. reflexivity. }
          eapply BStep_case; [getset; reflexivity | apply Hccb'; auto | ftag |].
          eapply BStep_constr; [cbn [get_list]; getset; reflexivity | reflexivity |].
          apply BStep_halt. getset. reflexivity.
        * simpl. constructor; [exact Hkv | exact Ht].
      + destruct (IH tv (nn - 1)%N kv vv Ht ltac:(lia) Hkv) as (w & k & Hb & Hw).
        eexists _, _. split.
        * eapply BStep_case; [getset; reflexivity | apply Hcc; auto | ftag |].
          eapply BStep_proj; [getset; reflexivity | reflexivity |].
          eapply BStep_proj; [getset; reflexivity | reflexivity |].
          eapply BStep_prim_val; [reflexivity |].
          eapply BStep_prim; [cbn [get_list]; getset; reflexivity | apply (pr_get p "eqb" (fun _ _ => eq_refl)) | | reflexivity |].
          { rewrite Htags. cbn [fst snd prim_impl]. unfold num_val, prim_int. cbn.
            replace (of_Z (Z.of_N nn) =? 0)%uint63 with false; [reflexivity |]. symmetry.
            change 0%uint63 with (of_Z (Z.of_N 0)). rewrite of_Z_eqb by lia. apply N.eqb_neq. exact Hnz. }
          eapply BStep_case; [getset; reflexivity | apply Hccb'; auto | ftag |].
          eapply BStep_prim_val; [reflexivity |].
          eapply BStep_prim with (v := num_val (nn - 1));
            [cbn [get_list]; getset; reflexivity | apply (pr_get p "sub" (fun _ _ => eq_refl)) | | reflexivity |].
          { cbn [prim_impl]. unfold num_val, prim_int. cbn.
            replace 1%uint63 with (of_Z (Z.of_N 1)) by reflexivity. rewrite of_Z_sub by lia. reflexivity. }
          eapply BStep_letapp.
          -- getset. apply def_funs_eq. eapply find_def_name_in. exact Hset.
          -- cbn [get_list]. getset. reflexivity.
          -- exact Hset.
          -- reflexivity.
          -- exact Hb.
          -- eapply BStep_constr; [cbn [get_list]; getset; reflexivity | reflexivity |].
             apply BStep_halt. getset. reflexivity.
        * replace (N.to_nat nn) with (S (N.to_nat (nn - 1))) by lia. simpl. constructor; [exact Hh | exact Hw].
  Qed.
  End SetL.


  Lemma rekind_arrI ks : Forall (fun k => plain_data k = true) ks ->
    rekind (arrI (map erase ks)) = Some (KCtor arrInfo [listK ks] []).
  Proof. intros HF. unfold arrI. cbn [rekind]. rewrite (rekind_listI _ HF). reflexivity. Qed.

  (** [Array.mk l]: the object [Array.mk] with the list [l]. *)
  Lemma spec_mk fv w' p1 p2 r0 :
    lookup (g_globals G) "Array.mk" = Some (GFun fv 2 w') ->
    find_def fv B = Some (ft 2, [p1; p2], Econstr r0 ta [p2] (Ehalt r0)) -> p1 <> p2 ->
    builtin_spec p G B "Array.mk".
  Proof.
    intros Hglob Hfd H12 fv' ar w'' vs ws r g Hg Hk HF Hl Hgv.
    rewrite Hglob in Hg. injection Hg as <- <- <-.
    destruct vs as [| a [| b [|]]]; try (simpl in Hl; discriminate Hl).
    destruct ws as [| wa [| wb [|]]]; try (apply Forall2_length' in HF; discriminate HF).
    apply Forall2_2 in HF as [Ha Hb].
    destruct (kprim_inv "Array.mk" _ _ _ _ eq_refl Hk Hgv) as (gi & ri & Hi & Hp & Hgi & Hr).
    cbn in Hi. injection Hi as <-. cbn [map] in Hgi.
    destruct (listOfI (erase b)) as [l |] eqn:Hlb; [| discriminate Hgi]. cbn in Hgi. injection Hgi as <-.
    apply forallb_plain_2 in Hp as [_ Hpb].
    destruct (listOfI_inv _ _ Hpb Hlb) as (ks & -> & Hil & HFp).
    rewrite (rekind_arrI _ HFp) in Hr. injection Hr as <-.
    eexists [p1; p2], _, _, (Vconstr ta [wb]), _.
    split; [exact Hfd |]. split; [reflexivity |]. split.
    - eapply BStep_constr; [cbn [get_list]; getset; reflexivity | reflexivity |].
      apply BStep_halt. getset. reflexivity.
    - apply V_array. eapply is_list_V; eassumption.
  Qed.

  (** [pow x n], [replicate n v], [pop l] ([lf_pow], [lf_rep], [lf_pop]). *)
  Section PowRepPop.
  Variables (fT tT : ctor_tag) (j1 j2 : ctor_ty_info).
  Hypothesis Hbool : bool_ok p fT tT.
  Hypothesis Hft : fT <> tT.
  Hypothesis Hj1 : M.get fT (cenv p) = Some j1.
  Hypothesis Hj2 : M.get tT (cenv p) = Some j2.
  Hypothesis Hjind : ctor_ind_tag j1 = ctor_ind_tag j2.

  Lemma Hccb2 e1 e2 tg : tg = fT \/ tg = tT -> caseConsistent (cenv p) [(tT, e1); (fT, e2)] tg.
  Proof.
    intros [-> | ->].
    - econstructor; [exact Hj1 | exact Hj2 | congruence |].
      econstructor; [exact Hj1 | exact Hj1 | reflexivity | constructor].
    - econstructor; [exact Hj2 | exact Hj2 | reflexivity |].
      econstructor; [exact Hj2 | exact Hj1 | congruence | constructor].
  Qed.

  Lemma eqb0 nn : (nn < 2 ^ 63)%N -> (of_Z (Z.of_N nn) =? 0)%uint63 = N.eqb nn 0.
  Proof. intros H. change 0%uint63 with (of_Z (Z.of_N 0)). apply of_Z_eqb; lia. Qed.

  Section Pow.
  Variables (fpow x n z c one m q r : var).
  Definition pow_body : exp :=
    Eprim_val z (prim_int 0) (Eprim c (pop "eqb") [n; z]
      (Eprim_val one (prim_int 1)
        (Ecase c [(tT, Ehalt one);
                  (fT, Eprim m (pop "sub") [n; one]
                         (Eletapp q fpow (ft 2) [x; m] (Eprim r (pop "mul") [x; q] (Ehalt r))))]))).
  Hypothesis Hpow : find_def fpow B = Some (ft 2, [x; n], pow_body).
  Hypothesis Hord : (fpow < x /\ x < n /\ n < z /\ z < c /\ c < one /\ one < m /\ m < q /\ q < r)%positive.

  Lemma pow_eval : forall k xa,
    (xa < 2 ^ 63)%N -> (N.of_nat k < 2 ^ 63)%N -> (xa ^ N.of_nat k < 2 ^ 63)%N ->
    exists c', bstep_e (pr p) (cenv p)
                 (M.set x (num_val xa) (M.set n (num_val (N.of_nat k)) (def_funs B B (M.empty _) (M.empty _))))
                 pow_body (num_val (xa ^ N.of_nat k)) c'.
  Proof.
    destruct Hord as (O1 & O2 & O3 & O4 & O5 & O6 & O7 & O8).
    pose proof (bool_ok_tags p _ _ Hbool) as Htags.
    induction k as [| k IH]; intros xa Hx Hk Hp.
    - eexists. eapply BStep_prim_val; [reflexivity |].
      eapply BStep_prim; [cbn [get_list]; getset; reflexivity | apply (pr_get p "eqb" (fun _ _ => eq_refl)) | | reflexivity |].
      { rewrite Htags. cbn [fst snd prim_impl]. unfold num_val, prim_int. cbn. reflexivity. }
      eapply BStep_prim_val; [reflexivity |].
      eapply BStep_case; [getset; reflexivity | apply Hccb2; auto | ftag |].
      apply BStep_halt. getset. reflexivity.
    - assert (Hk' : (N.of_nat k < 2 ^ 63)%N) by lia.
      assert (Hp' : (xa ^ N.of_nat k < 2 ^ 63)%N).
      { destruct (N.eq_dec xa 0) as [-> | Hnz].
        - destruct k; [cbn; lia |]. rewrite N.pow_0_l by lia. lia.
        - eapply N.le_lt_trans; [| exact Hp]. rewrite Nat2N.inj_succ, N.pow_succ_r'.
          apply N.le_mul_l. exact Hnz. }
      destruct (IH xa Hx Hk' Hp') as (c1 & Hb).
      assert (Hpow' : (xa ^ N.of_nat (S k) = xa * xa ^ N.of_nat k)%N) by (rewrite Nat2N.inj_succ, N.pow_succ_r'; reflexivity).
      remember (N.of_nat (S k)) as nk eqn:Enk.
      assert (Hnk : N.of_nat k = (nk - 1)%N) by (subst nk; lia).
      eexists. eapply BStep_prim_val; [reflexivity |].
      eapply BStep_prim; [cbn [get_list]; getset; reflexivity | apply (pr_get p "eqb" (fun _ _ => eq_refl)) | | reflexivity |].
      { rewrite Htags. cbn [fst snd prim_impl]. unfold num_val, prim_int. cbn.
        rewrite eqb0 by exact Hk. replace (nk =? 0)%N with false by (symmetry; apply N.eqb_neq; lia).
        reflexivity. }
      eapply BStep_prim_val; [reflexivity |].
      eapply BStep_case; [getset; reflexivity | apply Hccb2; auto | ftag |].
      eapply BStep_prim with (v := num_val (N.of_nat k));
        [cbn [get_list]; getset; reflexivity | apply (pr_get p "sub" (fun _ _ => eq_refl)) | | reflexivity |].
      { cbn [prim_impl]. unfold num_val, prim_int. cbn.
        replace 1%uint63 with (of_Z (Z.of_N 1)) by reflexivity. rewrite of_Z_sub by lia.
        rewrite Hnk. reflexivity. }
      eapply BStep_letapp.
      + getset. apply def_funs_eq. eapply find_def_name_in. exact Hpow.
      + cbn [get_list]. getset. reflexivity.
      + exact Hpow.
      + reflexivity.
      + exact Hb.
      + eapply BStep_prim with (v := num_val (xa ^ nk));
          [cbn [get_list]; getset; reflexivity | apply (pr_get p "mul" (fun _ _ => eq_refl)) | | reflexivity |].
        * cbn [prim_impl]. unfold num_val, prim_int. cbn.
          rewrite of_Z_mul by (try assumption; rewrite <- Hpow'; exact Hp).
          rewrite Hpow'. reflexivity.
        * apply BStep_halt. getset. reflexivity.
  Qed.

  End Pow.
  Lemma spec_pow fv w' p1 p2 r0 fpow x n z c one m q r :
    lookup (g_globals G) "Nat.pow" = Some (GFun fv 2 w') ->
    find_def fv B = Some (ft 2, [p1; p2], Eletapp r0 fpow (ft 2) [p1; p2] (Ehalt r0)) ->
    find_def fpow B = Some (ft 2, [x; n], pow_body fpow x n z c one m q r) ->
    (fpow < x /\ x < n /\ n < z /\ z < c /\ c < one /\ one < m /\ m < q /\ q < r)%positive ->
    (fpow < p1 /\ p1 < p2 /\ p2 < r0)%positive ->
    builtin_spec p G B "Nat.pow".
  Proof.
    intros Hglob Hfd Hpw Hord (O1 & O2 & O3) fv' ar w'' vs ws res g Hg Hk HF Hl Hgv.
    rewrite Hglob in Hg. injection Hg as <- <- <-.
    destruct vs as [| a [| b [|]]]; try (simpl in Hl; discriminate Hl).
    destruct ws as [| wa [| wb [|]]]; try (apply Forall2_length' in HF; discriminate HF).
    apply Forall2_2 in HF as [Ha Hb].
    assert (Himp : impurePrims "Nat.pow" = Some (nat2 (fun a b => INum (a ^ b)))) by reflexivity.
    destruct (kprim_nat2 _ _ _ _ _ _ Himp Hk Hgv) as (xa & ya & -> & -> & Hxa & Hya & Hr).
    change ((if N.ltb (xa ^ ya) (2 ^ 63) then Some (KNum (xa ^ ya)) else None) = Some res) in Hr.
    destruct (N.ltb (xa ^ ya) (2 ^ 63)) eqn:Es; [| discriminate Hr]. injection Hr as <-.
    apply V_KNum_inv in Ha as [-> _]. apply V_KNum_inv in Hb as [-> _].
    unfold CEval.small in Hxa, Hya. apply N.ltb_lt in Hxa, Hya. pose proof Es as Es'. apply N.ltb_lt in Es'.
    rewrite <- (N2Nat.id ya) in Hya, Es' |- *.
    destruct (pow_eval fpow x n z c one m q r Hpw Hord (N.to_nat ya) xa Hxa Hya Es') as (c' & Hb').
    eexists [p1; p2], _, _, (num_val (xa ^ N.of_nat (N.to_nat ya))), _.
    split; [exact Hfd |]. split; [reflexivity |]. split.
    - eapply BStep_letapp.
      + getset. apply def_funs_eq. eapply find_def_name_in. exact Hpw.
      + cbn [get_list]. getset. reflexivity.
      + exact Hpw.
      + reflexivity.
      + exact Hb'.
      + apply BStep_halt. getset. reflexivity.
    - apply V_num. unfold small. apply N.ltb_lt. exact Es'.
  Qed.


  Section Rep.
  Variables (frep n v z c e o m t r : var).
  Definition rep_body : exp :=
    Eprim_val z (prim_int 0) (Eprim c (pop "eqb") [n; z]
      (Ecase c [(tT, Econstr e tn [] (Ehalt e));
                (fT, Eprim_val o (prim_int 1) (Eprim m (pop "sub") [n; o]
                       (Eletapp t frep (ft 2) [m; v] (Econstr r tc [v; t] (Ehalt r)))))])).
  Hypothesis Hrep : find_def frep B = Some (ft 2, [n; v], rep_body).
  Hypothesis Hord : (frep < n /\ n < v /\ v < z /\ z < c /\ c < e /\ e < o /\ o < m /\ m < t /\ t < r)%positive.

  Lemma rep_eval : forall k kv vv, V kv vv -> (N.of_nat k < 2 ^ 63)%N ->
    exists w c', bstep_e (pr p) (cenv p)
                   (M.set n (num_val (N.of_nat k)) (M.set v vv (def_funs B B (M.empty _) (M.empty _))))
                   rep_body w c' /\ Vlist (repeat kv k) w.
  Proof.
    destruct Hord as (O1 & O2 & O3 & O4 & O5 & O6 & O7 & O8 & O9).
    pose proof (bool_ok_tags p _ _ Hbool) as Htags.
    induction k as [| k IH]; intros kv vv Hkv Hk.
    - eexists _, _. split; [| constructor].
      eapply BStep_prim_val; [reflexivity |].
      eapply BStep_prim; [cbn [get_list]; getset; reflexivity | apply (pr_get p "eqb" (fun _ _ => eq_refl)) | | reflexivity |].
      { rewrite Htags. cbn [fst snd prim_impl]. unfold num_val, prim_int. cbn. reflexivity. }
      eapply BStep_case; [getset; reflexivity | apply Hccb2; auto | ftag |].
      eapply BStep_constr; [reflexivity | reflexivity |]. apply BStep_halt. getset. reflexivity.
    - destruct (IH kv vv Hkv ltac:(lia)) as (w & c1 & Hb & Hw).
      remember (N.of_nat (S k)) as nk eqn:Enk.
      assert (Hnk : N.of_nat k = (nk - 1)%N) by (subst nk; lia).
      eexists _, _. split; [| simpl; constructor; [exact Hkv | exact Hw]].
      eapply BStep_prim_val; [reflexivity |].
      eapply BStep_prim; [cbn [get_list]; getset; reflexivity | apply (pr_get p "eqb" (fun _ _ => eq_refl)) | | reflexivity |].
      { rewrite Htags. cbn [fst snd prim_impl]. unfold num_val, prim_int. cbn.
        rewrite eqb0 by exact Hk. replace (nk =? 0)%N with false by (symmetry; apply N.eqb_neq; lia).
        reflexivity. }
      eapply BStep_case; [getset; reflexivity | apply Hccb2; auto | ftag |].
      eapply BStep_prim_val; [reflexivity |].
      eapply BStep_prim with (v := num_val (N.of_nat k));
        [cbn [get_list]; getset; reflexivity | apply (pr_get p "sub" (fun _ _ => eq_refl)) | | reflexivity |].
      { cbn [prim_impl]. unfold num_val, prim_int. cbn.
        replace 1%uint63 with (of_Z (Z.of_N 1)) by reflexivity. rewrite of_Z_sub by lia.
        rewrite Hnk. reflexivity. }
      eapply BStep_letapp.
      + getset. apply def_funs_eq. eapply find_def_name_in. exact Hrep.
      + cbn [get_list]. getset. reflexivity.
      + exact Hrep.
      + reflexivity.
      + exact Hb.
      + eapply BStep_constr; [cbn [get_list]; getset; reflexivity | reflexivity |].
        apply BStep_halt. getset. reflexivity.
  Qed.
  End Rep.

  Lemma spec_replicate fv w' p1 p2 p3 l1 r0 frep n v z c e o m t r :
    lookup (g_globals G) "Array.replicate" = Some (GFun fv 3 w') ->
    find_def fv B = Some (ft 3, [p1; p2; p3], Eletapp l1 frep (ft 2) [p2; p3] (Econstr r0 ta [l1] (Ehalt r0))) ->
    find_def frep B = Some (ft 2, [n; v], rep_body frep n v z c e o m t r) ->
    (frep < n /\ n < v /\ v < z /\ z < c /\ c < e /\ e < o /\ o < m /\ m < t /\ t < r)%positive ->
    (frep < p1 /\ p1 < p2 /\ p2 < p3 /\ p3 < l1 /\ l1 < r0)%positive ->
    builtin_spec p G B "Array.replicate".
  Proof.
    intros Hglob Hfd Hrp Hord (O1 & O2 & O3 & O4 & O5) fv' ar w'' vs ws res g Hg Hk HF Hl Hgv.
    rewrite Hglob in Hg. injection Hg as <- <- <-.
    destruct vs as [| a [| b [| cc [|]]]]; try (simpl in Hl; discriminate Hl).
    destruct ws as [| wa [| wb [| wc [|]]]]; try (apply Forall2_length' in HF; discriminate HF).
    apply Forall2_3 in HF as (Ha & Hb & Hc).
    destruct (kprim_inv "Array.replicate" _ _ _ _ eq_refl Hk Hgv) as (gi & ri & Hi & Hp & Hgi & Hr).
    cbn in Hi. injection Hi as <-. cbn [map] in Hgi.
    apply forallb_plain_3 in Hp as (_ & Hpb & Hpc).
    destruct (erase b) as [| nn | | | | ] eqn:Eb; try discriminate Hgi.
    destruct (plain_num b nn Hpb Eb) as [-> Hsn].
    cbn in Hgi. injection Hgi as <-.
    apply V_KNum_inv in Hb as [-> _]. unfold small in Hsn. apply N.ltb_lt in Hsn.
    rewrite <- map_repeat in Hr. rewrite rekind_arrI in Hr by (apply Forall_forall; intros y Hy; apply repeat_spec in Hy; subst; exact Hpc).
    injection Hr as <-.
    rewrite <- (N2Nat.id nn) in Hsn.
    destruct (rep_eval frep n v z c e o m t r Hrp Hord (N.to_nat nn) cc wc Hc Hsn) as (w & k & Hbw & Hw).
    rewrite N2Nat.id in Hbw.
    eexists [p1; p2; p3], _, _, (Vconstr ta [w]), _.
    split; [exact Hfd |]. split; [reflexivity |]. split; [| apply V_array; exact Hw].
    eapply BStep_letapp.
    - getset. apply def_funs_eq. eapply find_def_name_in. exact Hrp.
    - cbn [get_list]. getset. reflexivity.
    - exact Hrp.
    - reflexivity.
    - exact Hbw.
    - eapply BStep_constr; [cbn [get_list]; getset; reflexivity | reflexivity |].
      apply BStep_halt. getset. reflexivity.
  Qed.


  Section Pop.
  Variables (fpop l h t t' r : var).
  Definition pop_body : exp :=
    Ecase l [(tn, Ehalt l);
             (tc, Eproj h tc 0 l (Eproj t tc 1 l
                    (Ecase t [(tn, Ehalt t);
                              (tc, Eletapp t' fpop (ft 1) [t] (Econstr r tc [h; t'] (Ehalt r)))])))].
  Hypothesis Hpop : find_def fpop B = Some (ft 1, [l], pop_body).
  Hypothesis Hord : (fpop < l /\ l < h /\ h < t /\ t < t' /\ t' < r)%positive.

  Lemma pop_eval : forall ks lv, Vlist ks lv ->
    exists w c', bstep_e (pr p) (cenv p) (M.set l lv (def_funs B B (M.empty _) (M.empty _)))
                   pop_body w c' /\ Vlist (removelast ks) w.
  Proof.
    destruct Hord as (O1 & O2 & O3 & O4 & O5).
    induction ks as [| k0 ks IH]; intros lv Hl; inversion Hl as [| k0' ks' hv tv Hh Ht]; subst.
    - eexists _, _. split; [| constructor].
      eapply BStep_case; [getset; reflexivity | apply Hcc; auto | ftag |]. apply BStep_halt. getset. reflexivity.
    - inversion Ht as [| k1 ks1 hv1 tv1 Hh1 Ht1]; subst.
      + eexists _, _. split; [| constructor].
        eapply BStep_case; [getset; reflexivity | apply Hcc; auto | ftag |].
        eapply BStep_proj; [getset; reflexivity | reflexivity |].
        eapply BStep_proj; [getset; reflexivity | reflexivity |].
        eapply BStep_case; [getset; reflexivity | apply Hcc; auto | ftag |].
        apply BStep_halt. getset. reflexivity.
      + destruct (IH _ Ht) as (w & c1 & Hb & Hw).
        eexists _, _. split; [| change (removelast (k0 :: k1 :: ks1)) with (k0 :: removelast (k1 :: ks1));
                                  constructor; [exact Hh | exact Hw]].
        eapply BStep_case; [getset; reflexivity | apply Hcc; auto | ftag |].
        eapply BStep_proj; [getset; reflexivity | reflexivity |].
        eapply BStep_proj; [getset; reflexivity | reflexivity |].
        eapply BStep_case; [getset; reflexivity | apply Hcc; auto | ftag |].
        eapply BStep_letapp.
        * getset. apply def_funs_eq. eapply find_def_name_in. exact Hpop.
        * cbn [get_list]. getset. reflexivity.
        * exact Hpop.
        * reflexivity.
        * exact Hb.
        * eapply BStep_constr; [cbn [get_list]; getset; reflexivity | reflexivity |].
          apply BStep_halt. getset. reflexivity.
  Qed.
  End Pop.

  Lemma spec_pop fv w' p1 p2 l0 l1 r0 fpop l h t t' r :
    lookup (g_globals G) "Array.pop" = Some (GFun fv 2 w') ->
    find_def fv B = Some (ft 2, [p1; p2], Eproj l0 ta 0 p2 (Eletapp l1 fpop (ft 1) [l0] (Econstr r0 ta [l1] (Ehalt r0)))) ->
    find_def fpop B = Some (ft 1, [l], pop_body fpop l h t t' r) ->
    (fpop < l /\ l < h /\ h < t /\ t < t' /\ t' < r)%positive ->
    (fpop < p1 /\ p1 < p2 /\ p2 < l0 /\ l0 < l1 /\ l1 < r0)%positive ->
    builtin_spec p G B "Array.pop".
  Proof.
    intros Hglob Hfd Hpp Hord (O1 & O2 & O3 & O4 & O5) fv' ar w'' vs ws res g Hg Hk HF Hl Hgv.
    rewrite Hglob in Hg. injection Hg as <- <- <-.
    destruct vs as [| a [| b [|]]]; try (simpl in Hl; discriminate Hl).
    destruct ws as [| wa [| wb [|]]]; try (apply Forall2_length' in HF; discriminate HF).
    apply Forall2_2 in HF as [Ha Hb].
    destruct (kprim_inv "Array.pop" _ _ _ _ eq_refl Hk Hgv) as (gi & ri & Hi & Hp & Hgi & Hr).
    cbn in Hi. injection Hi as <-. cbn [map] in Hgi.
    destruct (arrOfI (erase b)) as [ls |] eqn:Hab; [| discriminate Hgi]. cbn in Hgi. injection Hgi as <-.
    apply forallb_plain_2 in Hp as [_ Hpb].
    destruct (array_V _ _ _ Hpb Hab Hb) as (ks & lv & -> & Hvl & -> & HFp).
    rewrite removelast_map, rekind_arrI in Hr by (apply Forall_removelast; exact HFp). injection Hr as <-.
    destruct (pop_eval fpop l h t t' r Hpp Hord ks lv Hvl) as (w & k & Hbw & Hw).
    eexists [p1; p2], _, _, (Vconstr ta [w]), _.
    split; [exact Hfd |]. split; [reflexivity |]. split; [| apply V_array; exact Hw].
    eapply BStep_proj; [getset; reflexivity | reflexivity |].
    eapply BStep_letapp.
    - getset. apply def_funs_eq. eapply find_def_name_in. exact Hpp.
    - cbn [get_list]. getset. reflexivity.
    - exact Hpp.
    - reflexivity.
    - exact Hbw.
    - eapply BStep_constr; [cbn [get_list]; getset; reflexivity | reflexivity |].
      apply BStep_halt. getset. reflexivity.
  Qed.

  End PowRepPop.


  Lemma set_result ks nn kv : Forall (fun k => plain_data k = true) ks -> plain_data kv = true ->
    rekind (arrI (nlist_set (map erase ks) nn (erase kv))) = Some (KCtor arrInfo [listK (lset ks (N.to_nat nn) kv)] []).
  Proof.
    intros HF Hk. rewrite nlist_set_lset, lset_map. apply rekind_arrI. apply lset_Forall; assumption.
  Qed.

  Lemma spec_set f ar fv w' ps p2 p3 p4 l0 l1 r0 fT tT j1 j2 fset l i v h t z c r o i' t' r' :
    (f = "Array.set" /\ ar = 5 \/ f = "Array.uset" /\ ar = 5 \/
     f = "Array.set!" /\ ar = 4 \/ f = "Array.setIfInBounds" /\ ar = 4) ->
    bool_ok p fT tT -> fT <> tT -> M.get fT (cenv p) = Some j1 -> M.get tT (cenv p) = Some j2 ->
    ctor_ind_tag j1 = ctor_ind_tag j2 ->
    lookup (g_globals G) f = Some (GFun fv ar w') ->
    find_def fv B = Some (ft ar, ps,
      Eproj l0 ta 0 p2 (Eletapp l1 fset (ft 3) [l0; p3; p4] (Econstr r0 ta [l1] (Ehalt r0)))) ->
    (exists p1, ps = [p1; p2; p3; p4] /\ ar = 4 /\ (fset < p1 /\ p1 < p2)%positive \/
     exists p5, ps = [p1; p2; p3; p4; p5] /\ ar = 5 /\ (fset < p1 /\ p1 < p2 /\ p4 < p5 /\ p5 < l0)%positive) ->
    find_def fset B = Some (ft 3, [l; i; v], set_body fT tT fset l i v h t z c r o i' t' r') ->
    (fset < l /\ l < i /\ i < v /\ v < h /\ h < t /\ t < z /\ z < c /\ c < r /\ r < o /\
     o < i' /\ i' < t' /\ t' < r')%positive ->
    (fset < p2 /\ p2 < p3 /\ p3 < p4 /\ p4 < l0 /\ l0 < l1 /\ l1 < r0)%positive ->
    builtin_spec p G B f.
  Proof.
    intros Hf Hbool Hft Hj1 Hj2 Hjind Hglob Hfd Hps Hst Hord (O1 & O2 & O3 & O4 & O5 & O6)
           fv' ar' w'' vs ws res g Hg Hk HF Hl Hgv.
    rewrite Hglob in Hg. injection Hg as <- <- <-.
    assert (Hbb : bool_builtin f = false) by (destruct Hf as [[-> _] | [[-> _] | [[-> _] | [-> _]]]]; reflexivity).
    destruct (kprim_inv _ _ _ _ _ Hbb Hk Hgv) as (gi & ri & Hi & Hp & Hgi & Hr).
    destruct Hps as (p1 & [(-> & -> & Q1 & Q2) | (p5 & -> & -> & Q1 & Q2 & Q3 & Q4)]).
    - destruct vs as [| a [| b [| cc [| dd [|]]]]]; try (simpl in Hl; discriminate Hl).
      destruct ws as [| wa [| wb [| wc [| wd [|]]]]]; try (apply Forall2_length' in HF; discriminate HF).
      apply Forall2_4 in HF as (Ha & Hb & Hc & Hd).
      assert (Hi' : impurePrims f = Some (4, fun vs => match vs with
                       | [_; a; INum i; v] => option_map (fun l => arrI (nlist_set l i v)) (arrOfI a)
                       | _ => None end)) by (destruct Hf as [[-> E] | [[-> E] | [[-> _] | [-> _]]]]; [discriminate E | discriminate E | reflexivity | reflexivity]).
      rewrite Hi' in Hi. injection Hi as <-. cbn [map] in Hgi.
      apply forallb_plain_4 in Hp as (_ & Hpb & Hpc & Hpd).
      destruct (erase cc) as [| nn | | | | ] eqn:Ec; try discriminate Hgi.
      destruct (plain_num _ _ Hpc Ec) as [-> Hsn].
      destruct (arrOfI (erase b)) as [ls |] eqn:Hab; [| discriminate Hgi].
      destruct (array_V _ _ _ Hpb Hab Hb) as (ks & lv & -> & Hvl & -> & HFp).
      apply V_KNum_inv in Hc as [-> _]. unfold small in Hsn. apply N.ltb_lt in Hsn.
      cbn in Hgi. injection Hgi as <-. rewrite (set_result _ _ _ HFp Hpd) in Hr. injection Hr as <-.
      destruct (set_eval fT tT j1 j2 Hbool Hft Hj1 Hj2 Hjind fset l i v h t z c r o i' t' r' Hst Hord
                  ks lv nn dd wd Hvl Hsn Hd) as (w & k & Hbw & Hw).
      eexists [p1; p2; p3; p4], _, _, (Vconstr ta [w]), _.
      split; [exact Hfd |]. split; [reflexivity |]. split; [| apply V_array; exact Hw].
      eapply BStep_proj; [getset; reflexivity | reflexivity |].
      eapply BStep_letapp.
      + getset. apply def_funs_eq. eapply find_def_name_in. exact Hst.
      + cbn [get_list]. getset. reflexivity.
      + exact Hst.
      + reflexivity.
      + exact Hbw.
      + eapply BStep_constr; [cbn [get_list]; getset; reflexivity | reflexivity |].
        apply BStep_halt. getset. reflexivity.
    - destruct vs as [| a [| b [| cc [| dd [| ee [|]]]]]]; try (simpl in Hl; discriminate Hl).
      destruct ws as [| wa [| wb [| wc [| wd [| we [|]]]]]]; try (apply Forall2_length' in HF; discriminate HF).
      inversion HF as [| ? ? ? ? Ha HF1]. inversion HF1 as [| ? ? ? ? Hb HF2].
      inversion HF2 as [| ? ? ? ? Hc HF3]. inversion HF3 as [| ? ? ? ? Hd _].
      assert (Hi' : impurePrims f = Some (5, fun vs => match vs with
                       | [_; a; INum i; v; _] => option_map (fun l => arrI (nlist_set l i v)) (arrOfI a)
                       | _ => None end)) by (destruct Hf as [[-> _] | [[-> _] | [[-> E] | [-> E]]]]; [reflexivity | reflexivity | discriminate E | discriminate E]).
      rewrite Hi' in Hi. injection Hi as <-. cbn [map] in Hgi.
      cbn [forallb] in Hp. apply andb_prop in Hp as [_ Hp]. apply andb_prop in Hp as [Hpb Hp].
      apply andb_prop in Hp as [Hpc Hp]. apply andb_prop in Hp as [Hpd _].
      destruct (erase cc) as [| nn | | | | ] eqn:Ec; try discriminate Hgi.
      destruct (plain_num cc nn Hpc Ec) as [-> Hsn].
      destruct (arrOfI (erase b)) as [ls |] eqn:Hab; [| discriminate Hgi].
      destruct (array_V _ _ _ Hpb Hab Hb) as (ks & lv & -> & Hvl & -> & HFp).
      apply V_KNum_inv in Hc as [-> _]. unfold small in Hsn. apply N.ltb_lt in Hsn.
      cbn in Hgi. injection Hgi as <-. rewrite (set_result _ _ _ HFp Hpd) in Hr. injection Hr as <-.
      destruct (set_eval fT tT j1 j2 Hbool Hft Hj1 Hj2 Hjind fset l i v h t z c r o i' t' r' Hst Hord
                  ks lv nn dd wd Hvl Hsn Hd) as (w & k & Hbw & Hw).
      eexists [p1; p2; p3; p4; p5], _, _, (Vconstr ta [w]), _.
      split; [exact Hfd |]. split; [reflexivity |]. split; [| apply V_array; exact Hw].
      eapply BStep_proj; [getset; reflexivity | reflexivity |].
      eapply BStep_letapp.
      + getset. apply def_funs_eq. eapply find_def_name_in. exact Hst.
      + cbn [get_list]. getset. reflexivity.
      + exact Hst.
      + reflexivity.
      + exact Hbw.
      + eapply BStep_constr; [cbn [get_list]; getset; reflexivity | reflexivity |].
        apply BStep_halt. getset. reflexivity.
  Qed.

  Lemma spec_swap fv w' p1 p2 p3 p4 p5 p6 l0 b0 x0 y0 l1 l2 r0 fT tT j1 j2
        fnth nl ni nd nh nt nz nc no ni' nr fset l i v h t z c r o i' t' r' :
    bool_ok p fT tT -> fT <> tT -> M.get fT (cenv p) = Some j1 -> M.get tT (cenv p) = Some j2 ->
    ctor_ind_tag j1 = ctor_ind_tag j2 ->
    lookup (g_globals G) "Array.swap" = Some (GFun fv 6 w') ->
    find_def fv B = Some (ft 6, [p1; p2; p3; p4; p5; p6],
      Eproj l0 ta 0 p2 (Econstr b0 box_tag []
        (Eletapp x0 fnth (ft 3) [l0; p3; b0] (Eletapp y0 fnth (ft 3) [l0; p4; b0]
        (Eletapp l1 fset (ft 3) [l0; p3; y0] (Eletapp l2 fset (ft 3) [l1; p4; x0]
        (Econstr r0 ta [l2] (Ehalt r0)))))))) ->
    find_def fnth B = Some (ft 3, [nl; ni; nd], nth_body fT tT fnth nl ni nd nh nt nz nc no ni' nr) ->
    (fnth < nl /\ nl < ni /\ ni < nd /\ nd < nh /\ nh < nt /\ nt < nz /\ nz < nc /\ nc < no /\
     no < ni' /\ ni' < nr)%positive ->
    find_def fset B = Some (ft 3, [l; i; v], set_body fT tT fset l i v h t z c r o i' t' r') ->
    (fset < l /\ l < i /\ i < v /\ v < h /\ h < t /\ t < z /\ z < c /\ c < r /\ r < o /\
     o < i' /\ i' < t' /\ t' < r')%positive ->
    (fnth < p1 /\ fset < p1 /\ p1 < p2 /\ p2 < p3 /\ p3 < p4 /\ p4 < p5 /\ p5 < p6 /\ p6 < l0 /\
     l0 < b0 /\ b0 < x0 /\ x0 < y0 /\ y0 < l1 /\ l1 < l2 /\ l2 < r0)%positive ->
    builtin_spec p G B "Array.swap".
  Proof.
    intros Hbool Hft Hj1 Hj2 Hjind Hglob Hfd Hnt Hordn Hst Hords
           (O1 & O2 & O3 & O4 & O5 & O6 & O7 & O8 & O9 & O10 & O11 & O12 & O13 & O14)
           fv' ar w'' vs ws res g Hg Hk HF Hl Hgv.
    rewrite Hglob in Hg. injection Hg as <- <- <-.
    destruct vs as [| a [| b [| cc [| dd [| ee [| ff [|]]]]]]]; try (simpl in Hl; discriminate Hl).
    destruct ws as [| wa [| wb [| wc [| wd [| we [| wf [|]]]]]]]; try (apply Forall2_length' in HF; discriminate HF).
    apply Forall2_6 in HF as (Ha & Hb & Hc & Hd & He & Hf).
    destruct (kprim_inv "Array.swap" _ _ _ _ eq_refl Hk Hgv) as (gi & ri & Hi & Hp & Hgi & Hr).
    cbn in Hi. injection Hi as <-. cbn [map] in Hgi.
    cbn [forallb] in Hp. apply andb_prop in Hp as [_ Hp]. apply andb_prop in Hp as [Hpb Hp].
    apply andb_prop in Hp as [Hpc Hp]. apply andb_prop in Hp as [Hpd _].
    destruct (erase cc) as [| ni0 | | | | ] eqn:Ec; try discriminate Hgi.
    destruct (erase dd) as [| nj0 | | | | ] eqn:Ed; try discriminate Hgi.
    destruct (plain_num cc ni0 Hpc Ec) as [-> Hsi]. destruct (plain_num dd nj0 Hpd Ed) as [-> Hsj].
    destruct (arrOfI (erase b)) as [ls |] eqn:Hab; [| discriminate Hgi].
    destruct (array_V _ _ _ Hpb Hab Hb) as (ks & lv & -> & Hvl & -> & HFp).
    apply V_KNum_inv in Hc as [-> _]. apply V_KNum_inv in Hd as [-> _].
    unfold small in Hsi, Hsj. apply N.ltb_lt in Hsi, Hsj.
    unfold nth_opt in Hgi. rewrite !nth_error_map in Hgi.
    destruct (nth_error ks (N.to_nat ni0)) as [kx |] eqn:Hx; [| discriminate Hgi].
    destruct (nth_error ks (N.to_nat nj0)) as [ky |] eqn:Hy; [| discriminate Hgi].
    cbn in Hgi. injection Hgi as <-.
    assert (Hpx : plain_data kx = true) by (rewrite Forall_forall in HFp; apply HFp; eapply nth_error_In; exact Hx).
    assert (Hpy : plain_data ky = true) by (rewrite Forall_forall in HFp; apply HFp; eapply nth_error_In; exact Hy).
    rewrite (nlist_set_lset _ ni0), lset_map, (nlist_set_lset _ nj0), lset_map in Hr.
    rewrite rekind_arrI in Hr by (apply lset_Forall; [apply lset_Forall |]; assumption).
    injection Hr as <-.
    destruct (nth_eval fT tT j1 j2 Hbool Hft Hj1 Hj2 Hjind fnth nl ni nd nh nt nz nc no ni' nr Hnt Hordn
                ks lv ni0 (Vconstr box_tag []) Hvl Hsi) as (vx & kx' & Hbx & Hvx).
    rewrite Hx in Hvx.
    destruct (nth_eval fT tT j1 j2 Hbool Hft Hj1 Hj2 Hjind fnth nl ni nd nh nt nz nc no ni' nr Hnt Hordn
                ks lv nj0 (Vconstr box_tag []) Hvl Hsj) as (vy & ky' & Hby & Hvy).
    rewrite Hy in Hvy.
    destruct (set_eval fT tT j1 j2 Hbool Hft Hj1 Hj2 Hjind fset l i v h t z c r o i' t' r' Hst Hords
                ks lv ni0 ky vy Hvl Hsi Hvy) as (w1 & k1 & Hb1 & Hw1).
    destruct (set_eval fT tT j1 j2 Hbool Hft Hj1 Hj2 Hjind fset l i v h t z c r o i' t' r' Hst Hords
                _ w1 nj0 kx vx Hw1 Hsj Hvx) as (w2 & k2 & Hb2 & Hw2).
    eexists [p1; p2; p3; p4; p5; p6], _, _, (Vconstr ta [w2]), _.
    split; [exact Hfd |]. split; [reflexivity |]. split; [| apply V_array; exact Hw2].
    eapply BStep_proj; [getset; reflexivity | reflexivity |].
    eapply BStep_constr; [reflexivity | reflexivity |].
    eapply BStep_letapp;
      [getset; apply def_funs_eq; eapply find_def_name_in; exact Hnt | cbn [get_list]; getset; reflexivity
      | exact Hnt | reflexivity | exact Hbx |].
    eapply BStep_letapp;
      [getset; apply def_funs_eq; eapply find_def_name_in; exact Hnt | cbn [get_list]; getset; reflexivity
      | exact Hnt | reflexivity | exact Hby |].
    eapply BStep_letapp;
      [getset; apply def_funs_eq; eapply find_def_name_in; exact Hst | cbn [get_list]; getset; reflexivity
      | exact Hst | reflexivity | exact Hb1 |].
    eapply BStep_letapp;
      [getset; apply def_funs_eq; eapply find_def_name_in; exact Hst | cbn [get_list]; getset; reflexivity
      | exact Hst | reflexivity | exact Hb2 |].
    eapply BStep_constr; [cbn [get_list]; getset; reflexivity | reflexivity |].
    apply BStep_halt. getset. reflexivity.
  Qed.



  Lemma spec_push fv w' p1 p2 p3 l0 l1 r0 fsnoc x0 x n r1 h t t' r2 :
    lookup (g_globals G) "Array.push" = Some (GFun fv 3 w') ->
    find_def fv B = Some (ft 3, [p1; p2; p3],
      Eproj l0 ta 0 p2 (Eletapp l1 fsnoc (ft 2) [l0; p3] (Econstr r0 ta [l1] (Ehalt r0)))) ->
    find_def fsnoc B = Some (ft 2, [x0; x], snoc_body fsnoc x0 x n r1 h t t' r2) ->
    (fsnoc < x0 /\ x0 < x /\ x < n /\ n < r1 /\ r1 < h /\ h < t /\ t < t' /\ t' < r2)%positive ->
    (fsnoc < p1 /\ p1 < p2 /\ p2 < p3 /\ p3 < l0 /\ l0 < l1 /\ l1 < r0)%positive ->
    builtin_spec p G B "Array.push".
  Proof.
    intros Hglob Hfd Hsn Hord (O1 & O2 & O3 & O4 & O5 & O6) fv' ar w'' vs ws r g Hg Hk HF Hl Hgv.
    rewrite Hglob in Hg. injection Hg as <- <- <-.
    destruct vs as [| a [| b [| c [|]]]]; try (simpl in Hl; discriminate Hl).
    destruct ws as [| wa [| wb [| wc [|]]]]; try (apply Forall2_length' in HF; discriminate HF).
    apply Forall2_3 in HF as (Ha & Hb & Hc).
    destruct (kprim_inv "Array.push" _ _ _ _ eq_refl Hk Hgv) as (gi & ri & Hi & Hp & Hgi & Hr).
    cbn in Hi. injection Hi as <-. cbn [map] in Hgi.
    destruct (arrOfI (erase b)) as [l |] eqn:Hab; [| discriminate Hgi]. cbn in Hgi. injection Hgi as <-.
    apply forallb_plain_3 in Hp as (_ & Hpb & Hpc).
    destruct (array_V _ _ _ Hpb Hab Hb) as (ks & lv & -> & Hvl & -> & HFp).
    replace (map erase ks ++ [erase c]) with (map erase (ks ++ [c])) in Hr by (rewrite map_app; reflexivity).
    rewrite rekind_arrI in Hr by (apply Forall_app; split; [exact HFp | constructor; [exact Hpc | constructor]]).
    injection Hr as <-.
    destruct (snoc_eval fsnoc x0 x n r1 h t t' r2 Hsn Hord ks lv c wc Hvl Hc) as (v & k & Hb' & Hv).
    eexists [p1; p2; p3], _, _, (Vconstr ta [v]), _.
    split; [exact Hfd |]. split; [reflexivity |]. split.
    - eapply BStep_proj; [getset; reflexivity | reflexivity |].
      eapply BStep_letapp.
      + getset. apply def_funs_eq. eapply find_def_name_in. exact Hsn.
      + cbn [get_list]. getset. reflexivity.
      + exact Hsn.
      + reflexivity.
      + exact Hb'.
      + eapply BStep_constr; [cbn [get_list]; getset; reflexivity | reflexivity |].
        apply BStep_halt. getset. reflexivity.
    - apply V_array. exact Hv.
  Qed.

  Lemma spec_size fv w' p1 p2 l0 r0 flen l z t m o m' :
    lookup (g_globals G) "Array.size" = Some (GFun fv 2 w') ->
    find_def fv B = Some (ft 2, [p1; p2], Eproj l0 ta 0 p2 (Eletapp r0 flen (ft 1) [l0] (Ehalt r0))) ->
    find_def flen B = Some (ft 1, [l], len_body flen l z t m o m') ->
    (flen < l /\ l < z /\ z < t /\ t < m /\ m < o /\ o < m')%positive ->
    (flen < p1 /\ p1 < p2 /\ p2 < l0 /\ l0 < r0)%positive ->
    builtin_spec p G B "Array.size".
  Proof.
    intros Hglob Hfd Hln Hord (O1 & O2 & O3 & O4) fv' ar w'' vs ws r g Hg Hk HF Hl Hgv.
    rewrite Hglob in Hg. injection Hg as <- <- <-.
    destruct vs as [| a [| b [|]]]; try (simpl in Hl; discriminate Hl).
    destruct ws as [| wa [| wb [|]]]; try (apply Forall2_length' in HF; discriminate HF).
    apply Forall2_2 in HF as [Ha Hb].
    destruct (kprim_inv "Array.size" _ _ _ _ eq_refl Hk Hgv) as (gi & ri & Hi & Hp & Hgi & Hr).
    cbn in Hi. injection Hi as <-. cbn [map] in Hgi.
    destruct (arrOfI (erase b)) as [ls |] eqn:Hab; [| discriminate Hgi]. cbn in Hgi. injection Hgi as <-.
    apply forallb_plain_2 in Hp as [_ Hpb].
    destruct (array_V _ _ _ Hpb Hab Hb) as (ks & lv & -> & Hvl & -> & HFp).
    rewrite length_map in Hr.
    change ((if N.ltb (N.of_nat (length ks)) (2 ^ 63) then Some (KNum (N.of_nat (length ks))) else None) = Some r) in Hr.
    destruct (N.ltb (N.of_nat (length ks)) (2 ^ 63)) eqn:Es; [| discriminate Hr]. injection Hr as <-.
    pose proof Es as Es'. apply N.ltb_lt in Es'.
    destruct (len_eval flen l z t m o m' Hln Hord ks lv Hvl Es') as (k & Hb').
    eexists [p1; p2], _, _, (num_val (N.of_nat (length ks))), _.
    split; [exact Hfd |]. split; [reflexivity |]. split.
    - eapply BStep_proj; [getset; reflexivity | reflexivity |].
      eapply BStep_letapp.
      + getset. apply def_funs_eq. eapply find_def_name_in. exact Hln.
      + cbn [get_list]. getset. reflexivity.
      + exact Hln.
      + reflexivity.
      + exact Hb'.
      + apply BStep_halt. getset. reflexivity.
    - apply V_num. exact Es.
  Qed.
End Lists.
