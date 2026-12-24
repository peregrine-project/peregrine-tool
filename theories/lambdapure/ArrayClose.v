(** * Array builtins from the translation, and the main theorem with them

    The bodies of [Array.mkEmpty], [Array.emptyWithCapacity], [Array.toList],
    [Array.push], [Array.size] and of the list functions [lf_snoc], [lf_len]
    are computed from the translation ([to_anf_structure_L]); with the
    decidable [lists_okb] (the layouts and tags of [List.nil], [List.cons],
    [Array.mk]) the lemmas of [ArrayBuiltins.v] give their [builtin_spec]. *)

From Stdlib Require Import List NArith ZArith Bool Lia.
From MetaRocq.Utils Require Import bytestring.
From CertiRocq.LambdaANF Require Import term eval.
From Peregrine.lambdapure Require Import Syntax Eval ToANF CEval CEvalErase Correct Builtins BuiltinsMore
  ArrayBuiltins TrFacts Main Examples CorrectClose.

Import ListNotations.
Local Open Scope bs_scope.
Local Open Scope list_scope.

(** ** The list functions of the block *)

Lemma list_fundefs_shape G L s lf s' :
  list_fundefs G L s = inr (lf, s') ->
  exists cn cc, lookup (cd_ctors (g_cd G)) "List.nil" = Some cn /\ lookup (cd_ctors (g_cd G)) "List.cons" = Some cc /\
  exists fT tT bt, lookup (cd_inds (g_cd G)) "Bool" = Some bt /\ lookupN bt 0 = Some fT /\ lookupN bt 1 = Some tT /\
  exists x0 x n r h t t' r2 l z t2 m o m' l3 i3 d3 h3 t3 z3 c3 o3 i3' r3
         l4 i4 v4 h4 t4 z4 c4 r4 o4 i4' t4' r4' l5 h5 t5 t5' r5 n6 v6 z6 c6 e6 o6 m6 t6 r6 x7 n7 z7 c7 one7 m7 p7 r7,
    lf = Fcons (lf_snoc L) (ft 2) [x0; x] (snoc_body (c_tag cn) (c_tag cc) (lf_snoc L) x0 x n r h t t' r2)
           (Fcons (lf_len L) (ft 1) [l] (len_body (c_tag cn) (c_tag cc) (lf_len L) l z t2 m o m')
             (Fcons (lf_nth L) (ft 3) [l3; i3; d3]
                (nth_body (c_tag cn) (c_tag cc) fT tT (lf_nth L) l3 i3 d3 h3 t3 z3 c3 o3 i3' r3)
             (Fcons (lf_set L) (ft 3) [l4; i4; v4]
                (set_body (c_tag cn) (c_tag cc) fT tT (lf_set L) l4 i4 v4 h4 t4 z4 c4 r4 o4 i4' t4' r4')
             (Fcons (lf_pop L) (ft 1) [l5] (pop_body (c_tag cn) (c_tag cc) (lf_pop L) l5 h5 t5 t5' r5)
             (Fcons (lf_rep L) (ft 2) [n6; v6] (rep_body (c_tag cn) (c_tag cc) fT tT (lf_rep L) n6 v6 z6 c6 e6 o6 m6 t6 r6)
             (Fcons (lf_pow L) (ft 2) [x7; n7] (pow_body fT tT (lf_pow L) x7 n7 z7 c7 one7 m7 p7 r7) Fnil)))))) /\
    (s <= x0 /\ x0 < x /\ x < n /\ n < r /\ r < h /\ h < t /\ t < t' /\ t' < r2 /\
     s <= l /\ l < z /\ z < t2 /\ t2 < m /\ m < o /\ o < m' /\
     s <= l3 /\ l3 < i3 /\ i3 < d3 /\ d3 < h3 /\ h3 < t3 /\ t3 < z3 /\ z3 < c3 /\ c3 < o3 /\ o3 < i3' /\ i3' < r3 /\
     s <= l4 /\ l4 < i4 /\ i4 < v4 /\ v4 < h4 /\ h4 < t4 /\ t4 < z4 /\ z4 < c4 /\ c4 < r4 /\ r4 < o4 /\
     o4 < i4' /\ i4' < t4' /\ t4' < r4' /\
     s <= l5 /\ l5 < h5 /\ h5 < t5 /\ t5 < t5' /\ t5' < r5 /\
     s <= n6 /\ n6 < v6 /\ v6 < z6 /\ z6 < c6 /\ c6 < e6 /\ e6 < o6 /\ o6 < m6 /\ m6 < t6 /\ t6 < r6 /\
     s <= x7 /\ x7 < n7 /\ n7 < z7 /\ z7 < c7 /\ c7 < one7 /\ one7 < m7 /\ m7 < p7 /\ p7 < r7)%positive.
Proof.
  unfold list_fundefs. cbv zeta. intros H.
  apply tbind_inv in H as (cn & s1 & E1 & H). cbv beta in H.
  unfold get_ctor, opt_to_tm in E1. destruct (lookup (cd_ctors (g_cd G)) "List.nil") as [cn' |] eqn:Hn; [| discriminate E1].
  apply tret_inv in E1 as [-> <-].
  apply tbind_inv in H as (cc & s1 & E1 & H). cbv beta in H.
  unfold get_ctor, opt_to_tm in E1. destruct (lookup (cd_ctors (g_cd G)) "List.cons") as [cc' |] eqn:Hc; [| discriminate E1].
  apply tret_inv in E1 as [-> <-].
  apply tbind_inv in H as ([fT tT] & s1 & E1 & H). cbv beta iota in H.
  unfold bool_tags, enum_tag, opt_to_tm in E1.
  destruct (lookup (cd_inds (g_cd G)) "Bool") as [bt |] eqn:Hbt; [| discriminate E1].
  destruct (lookupN bt 0) as [f0 |] eqn:H0; [| discriminate E1].
  destruct (lookupN bt 1) as [f1 |] eqn:H1; [| discriminate E1].
  unfold tbind, tret in E1. injection E1 as <- <- <-.
  exists cn, cc. split; [reflexivity |]. split; [reflexivity |].
  exists f0, f1, bt. split; [reflexivity |]. split; [exact H0 |]. split; [exact H1 |].
  tm_inv.
  do 58 eexists. split; [reflexivity |]. lia.
Qed.

(** ** The decidable condition on the constructors *)

Definition lists_okb (p : program) : bool :=
  match lookup (cd_ctors (cd p)) "List.nil", lookup (cd_ctors (cd p)) "List.cons",
        lookup (cd_ctors (cd p)) "Array.mk" with
  | Some cn, Some cc, Some ca =>
    match c_layout cn, c_layout cc, c_layout ca with
    | [], [FObject 0 _; FObject 1 _], [FObject 0 _] =>
      negb (Pos.eqb (c_tag cn) (c_tag cc)) &&
      match M.get (c_tag cn) (cenv p), M.get (c_tag cc) (cenv p) with
      | Some i1, Some i2 => Pos.eqb (ctor_ind_tag i1) (ctor_ind_tag i2)
      | _, _ => false
      end
    | _, _, _ => false
    end
  | _, _, _ => false
  end.

Lemma lists_okb_sound p : lists_okb p = true ->
  exists cn cc ca i1 i2,
    lookup (cd_ctors (cd p)) "List.nil" = Some cn /\ lookup (cd_ctors (cd p)) "List.cons" = Some cc /\
    lookup (cd_ctors (cd p)) "Array.mk" = Some ca /\
    c_layout cn = [] /\ (exists t0 t1, c_layout cc = [FObject 0 t0; FObject 1 t1]) /\
    (exists t0, c_layout ca = [FObject 0 t0]) /\ c_tag cn <> c_tag cc /\
    M.get (c_tag cn) (cenv p) = Some i1 /\ M.get (c_tag cc) (cenv p) = Some i2 /\
    ctor_ind_tag i1 = ctor_ind_tag i2.
Proof.
  unfold lists_okb.
  destruct (lookup (cd_ctors (cd p)) "List.nil") as [cn |]; [| discriminate].
  destruct (lookup (cd_ctors (cd p)) "List.cons") as [cc |]; [| discriminate].
  destruct (lookup (cd_ctors (cd p)) "Array.mk") as [ca |]; [| discriminate].
  destruct (c_layout cn) as [| ? ?] eqn:L1; [| discriminate].
  destruct (c_layout cc) as [| [i0 t0 | | | |] [| [i1 t1 | | | |] [|]]] eqn:L2; try discriminate;
    destruct i0 as [| [] ]; try discriminate; destruct i1 as [| [| |] ]; try discriminate.
  destruct (c_layout ca) as [| [i2 t2 | | | |] [|]] eqn:L3; try discriminate; destruct i2; try discriminate.
  intros H. apply andb_prop in H as [Hne H]. apply negb_true_iff, Pos.eqb_neq in Hne.
  destruct (M.get (c_tag cn) (cenv p)) as [j1 |] eqn:J1; [| discriminate].
  destruct (M.get (c_tag cc) (cenv p)) as [j2 |] eqn:J2; [| discriminate].
  apply Pos.eqb_eq in H.
  exists cn, cc, ca, j1, j2. repeat split; eauto.
Qed.

(** ** The array builtins from the translation *)

Section FromTr.
  Variables (p : program) (G : genv) (B : fundefs) (L : list_funs) (gb s6 s7 : positive) (lf ifn : fundefs).
  Hypothesis Hcd : g_cd G = cd p.
  Hypothesis Hbf : forall f fv ar w, lookup (g_globals G) f = Some (GFun fv ar w) -> ip_decl (CEval.P p) f = None ->
       exists ar' mk ps b sa sb sc, builtin_impl G L f = Some (ar', mk) /\
         find_def fv B = Some (ft ar, ps, b) /\ (gb <= sa)%positive /\
         tmap (fun _ => fresh) (repeat tt ar) sa = inr (ps, sb) /\ mk ps sb = inr (b, sc).
  Hypothesis HE7 : list_fundefs G L s6 = inr (lf, s7).
  Hypothesis Hgb6 : (gb <= s6)%positive.
  Hypothesis Hlow : forall f, (f < first_var + 10)%positive -> find_def f B = find_def f (fundefs_app lf ifn).
  Hypothesis HL : [lf_snoc L; lf_len L; lf_nth L; lf_set L; lf_pop L; lf_rep L; lf_pow L; lf_isub L; lf_ineg L; lf_iadd L] =
    [first_var; first_var + 1; first_var + 2; first_var + 3; first_var + 4; first_var + 5;
     first_var + 6; first_var + 7; first_var + 8; first_var + 9]%positive.
  Hypothesis Hgb : (first_var + 10 <= gb)%positive.
  Hypothesis Hlists : lists_okb p = true.
  Hypothesis Hinds : inds_ok (cd p) = true.

  Lemma Lsnoc : lf_snoc L = first_var.
  Proof. injection HL. auto. Qed.
  Lemma Llen : lf_len L = (first_var + 1)%positive.
  Proof. injection HL. auto. Qed.

  Lemma kprim_ar f ar ar' g g' : kprim f = Some (ar, g) -> kprim f = Some (ar', g') -> ar = ar'.
  Proof. intros H1 H2. rewrite H1 in H2. exact (f_equal (fun o => match o with Some q => fst q | None => 0 end) H2). Qed.

  Lemma impl_mk {ar ar' : nat} {mk mk' : list var -> TM exp} f :
    builtin_impl G L f = Some (ar, mk) -> builtin_impl G L f = Some (ar', mk') -> mk = mk'.
  Proof.
    intros H1 H2. rewrite H1 in H2.
    exact (f_equal (fun o : option (nat * (list var -> TM exp)) => match o with Some q => snd q | None => mk end) H2).
  Qed.

  Theorem array_builtin_spec f :
    In f ["Array.mkEmpty"; "Array.emptyWithCapacity"; "Array.toList"; "Array.push"; "Array.size";
          "Array.getInternal"; "Array.uget"; "Array.get!Internal";
          "Array.set"; "Array.uset"; "Array.set!"; "Array.setIfInBounds"; "Array.swap"; "Nat.pow"; "Array.pop"; "Array.replicate"; "Array.mk"] ->
    ip_decl (CEval.P p) f = None -> builtin_spec p G B f.
  Proof.
    intros Hf Hn.
    destruct (lists_okb_sound p Hlists)
      as (cn & cc & ca & i1 & i2 & Hnil & Hcons & Harr & Hlnil & Hlcons & Hlarr & Hne & Hi1 & Hi2 & Hind).
    destruct (list_fundefs_shape _ _ _ _ _ HE7) as (cn' & cc' & Hn' & Hc' & fT & tT & bt & Hbt & Hb0 & Hb1 &
                                                    x0 & x & n & r & h & t & t' & r2 &
                                                    l & z & t2 & m & o & m' &
                                                    l3 & i3 & d3 & h3 & t3 & z3 & c3 & o3 & i3' & r3 &
                                                    l4 & i4 & v4 & h4 & t4 & z4 & c4 & r4 & o4 & i4' & t4' & r4' &
                                                    l5 & h5 & t5 & t5' & r5 & n6 & v6 & z6 & c6 & e6 & o6 & m6 & t6 & r6 &
                                                    x7 & n7 & z7 & c7 & one7 & m7 & p7 & r7 & Hlf & Hord).
    rewrite Hcd in Hn', Hc', Hbt.
    assert (Hbool : bool_ok p fT tT) by (exists bt; auto).
    assert (Hbc : fT <> tT /\ exists j1 j2, M.get fT (cenv p) = Some j1 /\ M.get tT (cenv p) = Some j2 /\
                                         ctor_ind_tag j1 = ctor_ind_tag j2) by (eapply bool_ok_cenv; eassumption).
    destruct Hbc as (Hft & j1 & j2 & Hj1 & Hj2 & Hjind). rewrite Hnil in Hn'. rewrite Hcons in Hc'. injection Hn' as <-. injection Hc' as <-.
    assert (Hsnoc : find_def (lf_snoc L) B = Some (ft 2, [x0; x], snoc_body (c_tag cn) (c_tag cc) (lf_snoc L) x0 x n r h t t' r2)).
    { rewrite Hlow by (rewrite Lsnoc; lia). rewrite Hlf. cbn [fundefs_app find_def].
      destruct (M.elt_eq (lf_snoc L) (lf_snoc L)); [reflexivity | congruence]. }
    assert (Hlen : find_def (lf_len L) B = Some (ft 1, [l], len_body (c_tag cn) (c_tag cc) (lf_len L) l z t2 m o m')).
    { rewrite Hlow by (rewrite Llen; lia). rewrite Hlf. cbn [fundefs_app find_def].
      destruct (M.elt_eq (lf_len L) (lf_snoc L)) as [E |]; [rewrite Llen, Lsnoc in E; lia |].
      destruct (M.elt_eq (lf_len L) (lf_len L)); [reflexivity | congruence]. }
    assert (Hnth : find_def (lf_nth L) B = Some (ft 3, [l3; i3; d3],
                     nth_body (c_tag cn) (c_tag cc) fT tT (lf_nth L) l3 i3 d3 h3 t3 z3 c3 o3 i3' r3)).
    { assert (EN : lf_nth L = (first_var + 2)%positive) by (injection HL; auto).
      rewrite Hlow by (rewrite EN; lia). rewrite Hlf. cbn [fundefs_app find_def].
      destruct (M.elt_eq (lf_nth L) (lf_snoc L)) as [E |]; [rewrite EN, Lsnoc in E; lia |].
      destruct (M.elt_eq (lf_nth L) (lf_len L)) as [E |]; [rewrite EN, Llen in E; lia |].
      destruct (M.elt_eq (lf_nth L) (lf_nth L)); [reflexivity | congruence]. }
    assert (EN : lf_nth L = (first_var + 2)%positive) by (injection HL; auto).
    assert (ESt : lf_set L = (first_var + 3)%positive) by (injection HL; auto).
    assert (Hset : find_def (lf_set L) B = Some (ft 3, [l4; i4; v4],
                     set_body (c_tag cn) (c_tag cc) fT tT (lf_set L) l4 i4 v4 h4 t4 z4 c4 r4 o4 i4' t4' r4')).
    { rewrite Hlow by (rewrite ESt; lia). rewrite Hlf. cbn [fundefs_app find_def].
      destruct (M.elt_eq (lf_set L) (lf_snoc L)) as [E |]; [rewrite ESt, Lsnoc in E; lia |].
      destruct (M.elt_eq (lf_set L) (lf_len L)) as [E |]; [rewrite ESt, Llen in E; lia |].
      destruct (M.elt_eq (lf_set L) (lf_nth L)) as [E |]; [rewrite ESt, EN in E; lia |].
      destruct (M.elt_eq (lf_set L) (lf_set L)); [reflexivity | congruence]. }
    assert (EP : lf_pow L = (first_var + 6)%positive) by (injection HL; auto).
    assert (EPo' : lf_pop L = (first_var + 4)%positive) by (injection HL; auto).
    assert (ER' : lf_rep L = (first_var + 5)%positive) by (injection HL; auto).
    assert (Hpop : find_def (lf_pop L) B = Some (ft 1, [l5], pop_body (c_tag cn) (c_tag cc) (lf_pop L) l5 h5 t5 t5' r5)).
    { rewrite Hlow by (rewrite EPo'; lia). rewrite Hlf. cbn [fundefs_app find_def].
      destruct (M.elt_eq (lf_pop L) (lf_snoc L)) as [E |]; [rewrite EPo', Lsnoc in E; lia |].
      destruct (M.elt_eq (lf_pop L) (lf_len L)) as [E |]; [rewrite EPo', Llen in E; lia |].
      destruct (M.elt_eq (lf_pop L) (lf_nth L)) as [E |]; [rewrite EPo', EN in E; lia |].
      destruct (M.elt_eq (lf_pop L) (lf_set L)) as [E |]; [rewrite EPo', ESt in E; lia |].
      destruct (M.elt_eq (lf_pop L) (lf_pop L)); [reflexivity | congruence]. }
    assert (Hrep : find_def (lf_rep L) B = Some (ft 2, [n6; v6], rep_body (c_tag cn) (c_tag cc) fT tT (lf_rep L) n6 v6 z6 c6 e6 o6 m6 t6 r6)).
    { rewrite Hlow by (rewrite ER'; lia). rewrite Hlf. cbn [fundefs_app find_def].
      destruct (M.elt_eq (lf_rep L) (lf_snoc L)) as [E |]; [rewrite ER', Lsnoc in E; lia |].
      destruct (M.elt_eq (lf_rep L) (lf_len L)) as [E |]; [rewrite ER', Llen in E; lia |].
      destruct (M.elt_eq (lf_rep L) (lf_nth L)) as [E |]; [rewrite ER', EN in E; lia |].
      destruct (M.elt_eq (lf_rep L) (lf_set L)) as [E |]; [rewrite ER', ESt in E; lia |].
      destruct (M.elt_eq (lf_rep L) (lf_pop L)) as [E |]; [rewrite ER', EPo' in E; lia |].
      destruct (M.elt_eq (lf_rep L) (lf_rep L)); [reflexivity | congruence]. }
    assert (Hpow : find_def (lf_pow L) B = Some (ft 2, [x7; n7], pow_body fT tT (lf_pow L) x7 n7 z7 c7 one7 m7 p7 r7)).
    { assert (EPo : lf_pop L = (first_var + 4)%positive) by (injection HL; auto).
      assert (ER : lf_rep L = (first_var + 5)%positive) by (injection HL; auto).
      rewrite Hlow by (rewrite EP; lia). rewrite Hlf. cbn [fundefs_app find_def].
      destruct (M.elt_eq (lf_pow L) (lf_snoc L)) as [E |]; [rewrite EP, Lsnoc in E; lia |].
      destruct (M.elt_eq (lf_pow L) (lf_len L)) as [E |]; [rewrite EP, Llen in E; lia |].
      destruct (M.elt_eq (lf_pow L) (lf_nth L)) as [E |]; [rewrite EP, EN in E; lia |].
      destruct (M.elt_eq (lf_pow L) (lf_set L)) as [E |]; [rewrite EP, ESt in E; lia |].
      destruct (M.elt_eq (lf_pow L) (lf_pop L)) as [E |]; [rewrite EP, EPo in E; lia |].
      destruct (M.elt_eq (lf_pow L) (lf_rep L)) as [E |]; [rewrite EP, ER in E; lia |].
      destruct (M.elt_eq (lf_pow L) (lf_pow L)); [reflexivity | congruence]. }
    pose proof Lsnoc as ES. pose proof Llen as EL.
    intros fv ar w vs ws res g Hg.
    destruct (Hbf _ _ _ _ Hg Hn) as (ar' & mk & ps & b & sa & sb & sc & Hbi & Hfd & Hsa & Ht & Hmk).
    unfold In in Hf. repeat (destruct Hf as [Hf | Hf]; [subst f |]); [.. | destruct Hf].
    - (* mkEmpty *)
      intros Hk. assert (Hk2 : exists g', kprim "Array.mkEmpty" = Some (2, g')) by (eexists; reflexivity).
      destruct Hk2 as (g' & Hk2). pose proof (kprim_ar _ _ _ _ _ Hk Hk2) as ->.
      pose proof (impl_mk "Array.mkEmpty" Hbi eq_refl) as ->.
      cbn in Ht. injection Ht as <- <-.
      unfold get_ctor, opt_to_tm, tbind, fresh, tret in Hmk. rewrite Hcd, Hnil, Harr in Hmk. cbn in Hmk.
      injection Hmk as <- _.
      revert Hk. eapply spec_mkEmpty with (tn := c_tag cn) (tc := c_tag cc) (ta := c_tag ca); try eassumption; try reflexivity; try (left; reflexivity); lia.
    - (* emptyWithCapacity *)
      intros Hk. assert (Hk2 : exists g', kprim "Array.emptyWithCapacity" = Some (2, g')) by (eexists; reflexivity).
      destruct Hk2 as (g' & Hk2). pose proof (kprim_ar _ _ _ _ _ Hk Hk2) as ->.
      pose proof (impl_mk "Array.emptyWithCapacity" Hbi eq_refl) as ->.
      cbn in Ht. injection Ht as <- <-.
      unfold get_ctor, opt_to_tm, tbind, fresh, tret in Hmk. rewrite Hcd, Hnil, Harr in Hmk. cbn in Hmk.
      injection Hmk as <- _.
      revert Hk. eapply spec_mkEmpty with (tn := c_tag cn) (tc := c_tag cc) (ta := c_tag ca); try eassumption; try reflexivity; try (right; reflexivity); lia.
    - (* toList *)
      intros Hk. assert (Hk2 : exists g', kprim "Array.toList" = Some (2, g')) by (eexists; reflexivity).
      destruct Hk2 as (g' & Hk2). pose proof (kprim_ar _ _ _ _ _ Hk Hk2) as ->.
      pose proof (impl_mk "Array.toList" Hbi eq_refl) as ->.
      cbn in Ht. injection Ht as <- <-.
      unfold get_ctor, opt_to_tm, tbind, fresh, tret in Hmk. rewrite Hcd, Harr in Hmk. cbn in Hmk.
      injection Hmk as <- _.
      revert Hk. eapply spec_toList with (tn := c_tag cn) (tc := c_tag cc) (ta := c_tag ca); try eassumption; try reflexivity; lia.
    - (* push *)
      intros Hk. assert (Hk2 : exists g', kprim "Array.push" = Some (3, g')) by (eexists; reflexivity).
      destruct Hk2 as (g' & Hk2). pose proof (kprim_ar _ _ _ _ _ Hk Hk2) as ->.
      pose proof (impl_mk "Array.push" Hbi eq_refl) as ->.
      cbn in Ht. injection Ht as <- <-.
      unfold get_ctor, opt_to_tm, tbind, fresh, tret in Hmk. rewrite Hcd, Harr in Hmk. cbn in Hmk.
      injection Hmk as <- _.
      revert Hk. eapply spec_push with (tn := c_tag cn) (tc := c_tag cc) (ta := c_tag ca); try eassumption; try reflexivity; lia.
    - (* size *)
      intros Hk. assert (Hk2 : exists g', kprim "Array.size" = Some (2, g')) by (eexists; reflexivity).
      destruct Hk2 as (g' & Hk2). pose proof (kprim_ar _ _ _ _ _ Hk Hk2) as ->.
      pose proof (impl_mk "Array.size" Hbi eq_refl) as ->.
      cbn in Ht. injection Ht as <- <-.
      unfold get_ctor, opt_to_tm, tbind, fresh, tret in Hmk. rewrite Hcd, Harr in Hmk. cbn in Hmk.
      injection Hmk as <- _.
      revert Hk. eapply spec_size with (tn := c_tag cn) (tc := c_tag cc) (ta := c_tag ca); try eassumption; try reflexivity; lia.
    - (* getInternal *)
      intros Hk. assert (Hk2 : exists g', kprim "Array.getInternal" = Some (4, g')) by (eexists; reflexivity).
      destruct Hk2 as (g' & Hk2). pose proof (kprim_ar _ _ _ _ _ Hk Hk2) as ->.
      pose proof (impl_mk "Array.getInternal" Hbi eq_refl) as ->.
      cbn in Ht. injection Ht as <- <-.
      unfold get_ctor, opt_to_tm, tbind, fresh, tret in Hmk. rewrite Hcd, Harr in Hmk. cbn in Hmk.
      injection Hmk as <- _.
      revert Hk. eapply spec_get with (tn := c_tag cn) (tc := c_tag cc) (ta := c_tag ca); try eassumption; try reflexivity; try (left; reflexivity); lia.
    - (* uget *)
      intros Hk. assert (Hk2 : exists g', kprim "Array.uget" = Some (4, g')) by (eexists; reflexivity).
      destruct Hk2 as (g' & Hk2). pose proof (kprim_ar _ _ _ _ _ Hk Hk2) as ->.
      pose proof (impl_mk "Array.uget" Hbi eq_refl) as ->.
      cbn in Ht. injection Ht as <- <-.
      unfold get_ctor, opt_to_tm, tbind, fresh, tret in Hmk. rewrite Hcd, Harr in Hmk. cbn in Hmk.
      injection Hmk as <- _.
      revert Hk. eapply spec_get with (tn := c_tag cn) (tc := c_tag cc) (ta := c_tag ca); try eassumption; try reflexivity; try (right; reflexivity); lia.
    - (* get!Internal *)
      intros Hk. assert (Hk2 : exists g', kprim "Array.get!Internal" = Some (4, g')) by (eexists; reflexivity).
      destruct Hk2 as (g' & Hk2). pose proof (kprim_ar _ _ _ _ _ Hk Hk2) as ->.
      pose proof (impl_mk "Array.get!Internal" Hbi eq_refl) as ->.
      cbn in Ht. injection Ht as <- <-.
      unfold get_ctor, opt_to_tm, tbind, fresh, tret in Hmk. rewrite Hcd, Harr in Hmk. cbn in Hmk.
      injection Hmk as <- _.
      revert Hk. eapply spec_getd with (tn := c_tag cn) (tc := c_tag cc) (ta := c_tag ca); try eassumption; try reflexivity; lia.
    - (* Array.set *)
      intros Hk. assert (Hk2 : exists g', kprim "Array.set" = Some (5, g')) by (eexists; reflexivity).
      destruct Hk2 as (g' & Hk2). pose proof (kprim_ar _ _ _ _ _ Hk Hk2) as ->.
      pose proof (impl_mk "Array.set" Hbi eq_refl) as ->.
      cbn in Ht. injection Ht as <- <-.
      unfold get_ctor, opt_to_tm, tbind, fresh, tret in Hmk. rewrite Hcd, Harr in Hmk. cbn in Hmk.
      injection Hmk as <- _.
      revert Hk. eapply spec_set with (tn := c_tag cn) (tc := c_tag cc) (ta := c_tag ca) (f := "Array.set") (ar := 5)
.
      all: first [ (left; split; reflexivity) | (right; left; split; reflexivity)
                 | (right; right; left; split; reflexivity) | (right; right; right; split; reflexivity)
                 | eassumption | reflexivity
                 | (eexists; left; split; [reflexivity | split; [reflexivity | lia]])
                 | (eexists; right; eexists; split; [reflexivity | split; [reflexivity | lia]]) | lia ].
    - (* Array.uset *)
      intros Hk. assert (Hk2 : exists g', kprim "Array.uset" = Some (5, g')) by (eexists; reflexivity).
      destruct Hk2 as (g' & Hk2). pose proof (kprim_ar _ _ _ _ _ Hk Hk2) as ->.
      pose proof (impl_mk "Array.uset" Hbi eq_refl) as ->.
      cbn in Ht. injection Ht as <- <-.
      unfold get_ctor, opt_to_tm, tbind, fresh, tret in Hmk. rewrite Hcd, Harr in Hmk. cbn in Hmk.
      injection Hmk as <- _.
      revert Hk. eapply spec_set with (tn := c_tag cn) (tc := c_tag cc) (ta := c_tag ca) (f := "Array.uset") (ar := 5)
.
      all: first [ (left; split; reflexivity) | (right; left; split; reflexivity)
                 | (right; right; left; split; reflexivity) | (right; right; right; split; reflexivity)
                 | eassumption | reflexivity
                 | (eexists; left; split; [reflexivity | split; [reflexivity | lia]])
                 | (eexists; right; eexists; split; [reflexivity | split; [reflexivity | lia]]) | lia ].
    - (* Array.set! *)
      intros Hk. assert (Hk2 : exists g', kprim "Array.set!" = Some (4, g')) by (eexists; reflexivity).
      destruct Hk2 as (g' & Hk2). pose proof (kprim_ar _ _ _ _ _ Hk Hk2) as ->.
      pose proof (impl_mk "Array.set!" Hbi eq_refl) as ->.
      cbn in Ht. injection Ht as <- <-.
      unfold get_ctor, opt_to_tm, tbind, fresh, tret in Hmk. rewrite Hcd, Harr in Hmk. cbn in Hmk.
      injection Hmk as <- _.
      revert Hk. eapply spec_set with (tn := c_tag cn) (tc := c_tag cc) (ta := c_tag ca) (f := "Array.set!") (ar := 4)
.
      all: first [ (left; split; reflexivity) | (right; left; split; reflexivity)
                 | (right; right; left; split; reflexivity) | (right; right; right; split; reflexivity)
                 | eassumption | reflexivity
                 | (eexists; left; split; [reflexivity | split; [reflexivity | lia]])
                 | (eexists; right; eexists; split; [reflexivity | split; [reflexivity | lia]]) | lia ].
    - (* Array.setIfInBounds *)
      intros Hk. assert (Hk2 : exists g', kprim "Array.setIfInBounds" = Some (4, g')) by (eexists; reflexivity).
      destruct Hk2 as (g' & Hk2). pose proof (kprim_ar _ _ _ _ _ Hk Hk2) as ->.
      pose proof (impl_mk "Array.setIfInBounds" Hbi eq_refl) as ->.
      cbn in Ht. injection Ht as <- <-.
      unfold get_ctor, opt_to_tm, tbind, fresh, tret in Hmk. rewrite Hcd, Harr in Hmk. cbn in Hmk.
      injection Hmk as <- _.
      revert Hk. eapply spec_set with (tn := c_tag cn) (tc := c_tag cc) (ta := c_tag ca) (f := "Array.setIfInBounds") (ar := 4)
.
      all: first [ (left; split; reflexivity) | (right; left; split; reflexivity)
                 | (right; right; left; split; reflexivity) | (right; right; right; split; reflexivity)
                 | eassumption | reflexivity
                 | (eexists; left; split; [reflexivity | split; [reflexivity | lia]])
                 | (eexists; right; eexists; split; [reflexivity | split; [reflexivity | lia]]) | lia ].
    - (* swap *)
      intros Hk. assert (Hk2 : exists g', kprim "Array.swap" = Some (6, g')) by (eexists; reflexivity).
      destruct Hk2 as (g' & Hk2). pose proof (kprim_ar _ _ _ _ _ Hk Hk2) as ->.
      pose proof (impl_mk "Array.swap" Hbi eq_refl) as ->.
      cbn in Ht. injection Ht as <- <-.
      unfold get_ctor, opt_to_tm, tbind, fresh, tret in Hmk. rewrite Hcd, Harr in Hmk. cbn in Hmk.
      injection Hmk as <- _.
      revert Hk. eapply spec_swap with (tn := c_tag cn) (tc := c_tag cc) (ta := c_tag ca); try eassumption; try reflexivity; lia.
    - (* Nat.pow *)
      intros Hk. assert (Hk2 : exists g', kprim "Nat.pow" = Some (2, g')) by (eexists; reflexivity).
      destruct Hk2 as (g' & Hk2). pose proof (kprim_ar _ _ _ _ _ Hk Hk2) as ->.
      pose proof (impl_mk "Nat.pow" Hbi eq_refl) as ->.
      cbn in Ht. injection Ht as <- <-.
      unfold tbind, fresh, tret in Hmk. cbn in Hmk.
      injection Hmk as <- _.
      revert Hk. eapply spec_pow with (tn := c_tag cn) (tc := c_tag cc) (ta := c_tag ca); try eassumption; try reflexivity; lia.
    - (* Array.pop *)
      intros Hk. assert (Hk2 : exists g', kprim "Array.pop" = Some (2, g')) by (eexists; reflexivity).
      destruct Hk2 as (g' & Hk2). pose proof (kprim_ar _ _ _ _ _ Hk Hk2) as ->.
      pose proof (impl_mk "Array.pop" Hbi eq_refl) as ->.
      cbn in Ht. injection Ht as <- <-.
      unfold get_ctor, opt_to_tm, tbind, fresh, tret in Hmk. rewrite Hcd, Harr in Hmk. cbn in Hmk.
      injection Hmk as <- _.
      revert Hk. eapply spec_pop with (tn := c_tag cn) (tc := c_tag cc) (ta := c_tag ca); try eassumption; try reflexivity; lia.
    - (* Array.replicate *)
      intros Hk. assert (Hk2 : exists g', kprim "Array.replicate" = Some (3, g')) by (eexists; reflexivity).
      destruct Hk2 as (g' & Hk2). pose proof (kprim_ar _ _ _ _ _ Hk Hk2) as ->.
      pose proof (impl_mk "Array.replicate" Hbi eq_refl) as ->.
      cbn in Ht. injection Ht as <- <-.
      unfold get_ctor, opt_to_tm, tbind, fresh, tret in Hmk. rewrite Hcd, Harr in Hmk. cbn in Hmk.
      injection Hmk as <- _.
      revert Hk. eapply spec_replicate with (tn := c_tag cn) (tc := c_tag cc) (ta := c_tag ca); try eassumption; try reflexivity; lia.
    - (* Array.mk *)
      intros Hk. assert (Hk2 : exists g', kprim "Array.mk" = Some (2, g')) by (eexists; reflexivity).
      destruct Hk2 as (g' & Hk2). pose proof (kprim_ar _ _ _ _ _ Hk Hk2) as ->.
      pose proof (impl_mk "Array.mk" Hbi eq_refl) as ->.
      cbn in Ht. injection Ht as <- <-.
      unfold get_ctor, opt_to_tm, tbind, fresh, tret in Hmk. rewrite Hcd, Harr in Hmk. cbn in Hmk.
      injection Hmk as <- _.
      revert Hk. eapply spec_mk with (tn := c_tag cn) (tc := c_tag cc) (ta := c_tag ca); try eassumption; try reflexivity; lia.
  Qed.
End FromTr.

(** ** The main theorem with the array builtins *)

Definition array_builtins : list string :=
  ["Array.mkEmpty"; "Array.emptyWithCapacity"; "Array.toList"; "Array.push"; "Array.size";
   "Array.getInternal"; "Array.uget"; "Array.get!Internal";
   "Array.set"; "Array.uset"; "Array.set!"; "Array.setIfInBounds"; "Array.swap"; "Nat.pow"; "Array.pop"; "Array.replicate"; "Array.mk"].

(** Every builtin called is proved: one of [all_proved_builtins], or an
    array builtin of [array_builtins] when the list constructors have the
    expected layouts. *)
Definition uses_proved_builtins_arr (p : program) : bool :=
  forallb (fun n => match ip_decl (CEval.P p) n with
                   | None => mem n all_proved_builtins || (mem n array_builtins && lists_okb p)
                   | Some _ => true
                   end) (externs_of p)
  && bool_okb p.

Theorem lambdapure_to_anf_closed_arr (p : program) env e prs fuel v :
  wf_prog p = true -> tr_ok p = true -> uses_proved_builtins_arr p = true ->
  to_anf p = inr ((env, e), prs) ->
  ceval_prog fuel p = Ok v ->
  exists G B main, e = Efun B main /\ anf_globals_of p = Some G /\
    eval_decl (iprog_of p) fuel (prog_entry p) = Ok (erase v) /\
    exists v' k, bstep_e (pr p) (cenv p) (M.empty _) e v' k /\ V (cd p) G B v v'.
Proof.
  intros Hwf Hok Hu Hto Hrun.
  destruct (to_anf_structure_L p env e prs Hwf Hok Hto)
    as (G & B & main & L & gb & s6 & lf & s7 & ifn & He & Htf & Hg & Hcd & Hext & Hbl & HE7 & Hgb6 & Hlow & HL & Hgb).
  destruct (to_anf_structure p env e prs Hwf Hok Hto) as (G' & B' & main' & He' & _ & Hbf & Hg' & _).
  rewrite Hg in Hg'. injection Hg' as <-. rewrite He in He'. injection He' as <- <-.
  exists G, B, main. split; [exact He |]. split; [exact Hg |].
  split; [apply ceval_prog_erase; exact Hrun |].
  unfold uses_proved_builtins_arr in Hu. apply andb_prop in Hu as [Hu Hb].
  assert (Hinds : inds_ok (cd p) = true).
  { unfold wf_prog in Hwf. apply andb_prop in Hwf as [_ Hwf]. exact Hwf. }
  eapply lambdapure_to_anf_correct_spec; [exact Hwf | exact Hto | exact He | exact Htf | | exact Hrun].
  intros f Hn. intros fv ar w vs ws r g Hgl.
  pose proof (Hext _ _ Hgl Hn) as Hx. rewrite forallb_forall in Hu. specialize (Hu f Hx).
  rewrite Hn in Hu. apply orb_true_iff in Hu as [Hu | Hu].
  - revert fv ar w vs ws r g Hgl.
    eapply (all_proved_builtins_spec p G B); first [eassumption | exact (bool_okb_sound p Hb) | apply mem_In; exact Hu].
  - apply andb_prop in Hu as [Hm Hl]. apply mem_In in Hm.
    revert fv ar w vs ws r g Hgl. eapply array_builtin_spec; eassumption.
Qed.

Print Assumptions lambdapure_to_anf_closed_arr.

(** ** The instance [tv7] *)

Lemma closed_instance_arr (p : program) (fuel : nat) :
  wf_prog p = true -> tr_ok p = true -> uses_proved_builtins_arr p = true ->
  anf_succeeds p = true -> run_succeeds p fuel = true ->
  exists G B main, anf_term p = Efun B main /\ anf_globals_of p = Some G /\
    eval_decl (iprog_of p) fuel (prog_entry p) = Ok (erase (crun p fuel)) /\
    exists v' k, bstep_e (pr p) (cenv p) (M.empty _) (anf_term p) v' k /\ V (cd p) G B (crun p fuel) v'.
Proof.
  intros Hwf Hok Hu Ha Hr. unfold anf_succeeds in Ha. unfold run_succeeds in Hr.
  unfold anf_term, crun.
  destruct (to_anf p) as [err | [[env e] prs]] eqn:Ht; [discriminate Ha |].
  destruct (ceval_prog fuel p) as [v | | ] eqn:Hrun; try discriminate Hr.
  exact (lambdapure_to_anf_closed_arr p env e prs fuel v Hwf Hok Hu Ht Hrun).
Qed.

Theorem tv7_closed :
  exists G B main, anf_term p7 = Efun B main /\ anf_globals_of p7 = Some G /\
    eval_decl (iprog_of p7) 4000 (prog_entry p7) = Ok (erase (crun p7 4000)) /\
    exists v' k, bstep_e (pr p7) (cenv p7) (M.empty _) (anf_term p7) v' k /\ V (cd p7) G B (crun p7 4000) v'.
Proof. apply closed_instance_arr; vm_compute; reflexivity. Qed.

Eval vm_compute in crun p7 4000.
Print Assumptions tv7_closed.
