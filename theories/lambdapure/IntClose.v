(** * The [Int] builtins from the translation
    The bodies of the [Int] builtins and of the [Int] functions of the block
    ([int_fundefs]) are computed from the translation; with them, the main
    theorem covers the [Int] builtins of the corpus. *)
From Stdlib Require Import List NArith ZArith Bool Lia.
From MetaRocq.Utils Require Import bytestring.
From CertiRocq.LambdaANF Require Import term eval identifiers.
From Peregrine.lambdapure Require Import Syntax Eval ToANF CEval CEvalErase Correct Builtins BuiltinsMore
     ArrayBuiltins TrFacts Main ArrayClose IntBuiltins UIntMore StrBuiltins NatLoops.

Import ListNotations.
Local Open Scope bs_scope.

(** ** The decidable condition on the constructors *)

Definition ints_okb (p : program) : bool :=
  match lookup (cd_ctors (cd p)) "Int.ofNat", lookup (cd_ctors (cd p)) "Int.negSucc" with
  | Some co, Some cn =>
    match c_layout co, c_layout cn with
    | [FObject 0 _], [FObject 0 _] =>
      negb (Pos.eqb (c_tag co) (c_tag cn)) &&
      match M.get (c_tag co) (cenv p), M.get (c_tag cn) (cenv p) with
      | Some i1, Some i2 => Pos.eqb (ctor_ind_tag i1) (ctor_ind_tag i2)
      | _, _ => false
      end
    | _, _ => false
    end
  | _, _ => false
  end.

Lemma ints_okb_sound p : ints_okb p = true ->
  exists co cn i1 i2,
    lookup (cd_ctors (cd p)) "Int.ofNat" = Some co /\ lookup (cd_ctors (cd p)) "Int.negSucc" = Some cn /\
    (exists t, c_layout co = [FObject 0 t]) /\ (exists t, c_layout cn = [FObject 0 t]) /\
    c_tag co <> c_tag cn /\
    M.get (c_tag co) (cenv p) = Some i1 /\ M.get (c_tag cn) (cenv p) = Some i2 /\
    ctor_ind_tag i1 = ctor_ind_tag i2.
Proof.
  unfold ints_okb.
  destruct (lookup (cd_ctors (cd p)) "Int.ofNat") as [co |]; [| discriminate].
  destruct (lookup (cd_ctors (cd p)) "Int.negSucc") as [cn |]; [| discriminate].
  destruct (c_layout co) as [| [i0 t0 | | | |] [|]] eqn:L1; try discriminate; destruct i0; try discriminate.
  destruct (c_layout cn) as [| [i1 t1 | | | |] [|]] eqn:L2; try discriminate; destruct i1; try discriminate.
  intros H. apply andb_prop in H as [Hne H]. apply negb_true_iff, Pos.eqb_neq in Hne.
  destruct (M.get (c_tag co) (cenv p)) as [j1 |] eqn:J1; [| discriminate].
  destruct (M.get (c_tag cn) (cenv p)) as [j2 |] eqn:J2; [| discriminate].
  apply Pos.eqb_eq in H.
  exists co, cn, j1, j2. repeat split; eauto.
Qed.

Definition strs_okb (p : program) : bool :=
  match lookup (cd_ctors (cd p)) str_nil, lookup (cd_ctors (cd p)) str_cons with
  | Some cn, Some cc =>
    negb (Pos.eqb (c_tag cn) (c_tag cc)) &&
    match M.get (c_tag cn) (cenv p), M.get (c_tag cc) (cenv p) with
    | Some i1, Some i2 => Pos.eqb (ctor_ind_tag i1) (ctor_ind_tag i2)
    | _, _ => false
    end
  | _, _ => false
  end.

Lemma strs_okb_sound p : strs_okb p = true ->
  exists cn cc i1 i2,
    lookup (cd_ctors (cd p)) str_nil = Some cn /\ lookup (cd_ctors (cd p)) str_cons = Some cc /\
    c_tag cn <> c_tag cc /\
    M.get (c_tag cn) (cenv p) = Some i1 /\ M.get (c_tag cc) (cenv p) = Some i2 /\
    ctor_ind_tag i1 = ctor_ind_tag i2.
Proof.
  unfold strs_okb.
  destruct (lookup (cd_ctors (cd p)) str_nil) as [cn |]; [| discriminate].
  destruct (lookup (cd_ctors (cd p)) str_cons) as [cc |]; [| discriminate].
  intros H. apply andb_prop in H as [Hne H]. apply negb_true_iff, Pos.eqb_neq in Hne.
  destruct (M.get (c_tag cn) (cenv p)) as [j1 |] eqn:J1; [| discriminate].
  destruct (M.get (c_tag cc) (cenv p)) as [j2 |] eqn:J2; [| discriminate].
  apply Pos.eqb_eq in H.
  exists cn, cc, j1, j2. repeat split; eauto.
Qed.

Lemma find_def_app_notin f lf ifn :
  ~ In f (fd_names lf) -> find_def f (fundefs_app lf ifn) = find_def f ifn.
Proof.
  induction lf as [g t xs e lf IH |]; intros Hn; [| reflexivity].
  cbn [fundefs_app find_def fd_names] in *.
  destruct (M.elt_eq f g) as [-> | _]; [exfalso; apply Hn; left; reflexivity |].
  apply IH. intros H. apply Hn. right. exact H.
Qed.

Lemma mono_subnn G m n : mono (int_subnn_body G m n).
Proof. unfold int_subnn_body, int_tags, mk_of, mk_negs, p2, lit1. mono_s. Qed.

Lemma mono_negof G q : mono (int_negof_body G q).
Proof. unfold int_negof_body, int_tags, mk_of, mk_negs, p2, lit1. mono_s. Qed.

Lemma int_fundefs_inv G L s ifn s' :
  int_fundefs G L s = inr (ifn, s') ->
  exists e1 s1 e2 s2 e3 s3,
    int_subnn_body G s (Pos.succ s) (Pos.succ (Pos.succ s)) = inr (e1, s1) /\
    int_negof_body G s1 (Pos.succ s1) = inr (e2, s2) /\
    int_add_body G L s2 (Pos.succ s2) (Pos.succ (Pos.succ s2)) = inr (e3, s3) /\
    ifn = Fcons (lf_isub L) (ft 2) [s; Pos.succ s] e1
            (Fcons (lf_ineg L) (ft 1) [s1] e2 (Fcons (lf_iadd L) (ft 2) [s2; Pos.succ s2] e3 Fnil)).
Proof.
  unfold int_fundefs. intros H. tm_inv.
  do 6 eexists. split; [eassumption |]. split; [eassumption |]. split; [eassumption |]. reflexivity.
Qed.

(** ** The [Int] builtins from the translation *)

Definition int_names : list string :=
  ["Int.ofNat"; "Int.negSucc"; "Int.add"; "Int.neg"; "Int.sub"; "Int.mul"; "Int.natAbs"; "Int.toNat";
   "Int.decEq"; "Int.decLt"; "Int.decLe"; "Int.ediv"; "Int.emod"].

Section FromTr.
  Variables (p : program) (G : genv) (B : fundefs) (L : list_funs) (gb s6 s7 s8 : positive) (lf ifn : fundefs).
  Variables (fT tT : ctor_tag).
  Hypothesis Hcd : g_cd G = cd p.
  Hypothesis Hbf : forall f fv ar w, lookup (g_globals G) f = Some (GFun fv ar w) -> ip_decl (CEval.P p) f = None ->
       exists ar' mk ps b sa sb sc, builtin_impl G L f = Some (ar', mk) /\
         find_def fv B = Some (ft ar, ps, b) /\ (gb <= sa)%positive /\
         tmap (fun _ => fresh) (repeat tt ar) sa = inr (ps, sb) /\ mk ps sb = inr (b, sc).
  Hypothesis HE7 : list_fundefs G L s6 = inr (lf, s7).
  Hypothesis HE8 : int_fundefs G L s7 = inr (ifn, s8).
  Hypothesis Hgb6 : (gb <= s6)%positive.
  Hypothesis Hlow : forall f, (f < first_var + 10)%positive -> find_def f B = find_def f (fundefs_app lf ifn).
  Hypothesis HL : [lf_snoc L; lf_len L; lf_nth L; lf_set L; lf_pop L; lf_rep L; lf_pow L; lf_isub L; lf_ineg L; lf_iadd L] =
    [first_var; first_var + 1; first_var + 2; first_var + 3; first_var + 4; first_var + 5;
     first_var + 6; first_var + 7; first_var + 8; first_var + 9]%positive.
  Hypothesis Hgb : (first_var + 10 <= gb)%positive.
  Hypothesis Hints : ints_okb p = true.
  Hypothesis Hbool : bool_ok p fT tT.
  Hypothesis Hinds : inds_ok (cd p) = true.

  Notation rho0 := (def_funs B B (M.empty _) (M.empty _)).

  Lemma clo f d : find_def f B = Some d -> M.get f rho0 = Some (Vfun (M.empty _) B f).
  Proof. intros H. apply def_funs_eq. eapply find_def_name_in. exact H. Qed.

  Theorem int_builtin_spec f :
    In f int_names -> ip_decl (CEval.P p) f = None -> builtin_spec p G B f.
  Proof.
    intros Hf Hn.
    destruct (ints_okb_sound p Hints) as (cO & cN & jO & jN & HcO & HcN & HlO & HlN & HtON & HjO & HjN & HjON).
    destruct (bool_ok_cenv p Hinds fT tT Hbool) as (HfT & jF & jT & HjF & HjT & HjFT).
    assert (Hs67 : (s6 <= s7)%positive) by (eapply mono_list_fundefs; exact HE7).
    destruct (int_fundefs_inv _ _ _ _ _ HE8) as (e1 & s1 & e2 & s2 & e3 & s3 & E1 & E2 & E3 & Hifn).
    assert (M1 : (Pos.succ (Pos.succ s7) <= s1)%positive) by (eapply mono_subnn; exact E1).
    assert (M2 : (Pos.succ s1 <= s2)%positive) by (eapply mono_negof; exact E2).
    assert (EI : lf_isub L = (first_var + 7)%positive) by (injection HL; auto).
    assert (EN : lf_ineg L = (first_var + 8)%positive) by (injection HL; auto).
    assert (EA : lf_iadd L = (first_var + 9)%positive) by (injection HL; auto).
    assert (Hnames : forall g, g = lf_isub L \/ g = lf_ineg L \/ g = lf_iadd L -> ~ In g (fd_names lf)).
    { intros g Hg. rewrite (list_fundefs_names _ _ _ _ _ HE7).
      assert (A : forall k, In k [lf_snoc L; lf_len L; lf_nth L; lf_set L; lf_pop L; lf_rep L; lf_pow L] ->
                         (k < first_var + 7)%positive).
      { intros k Hk. assert (HL' := HL). injection HL' as Q1 Q2 Q3 Q4 Q5 Q6 Q7 _ _ _.
        cbn in Hk. rewrite Q1, Q2, Q3, Q4, Q5, Q6, Q7 in Hk.
        unfold first_var in *. repeat (destruct Hk as [<- | Hk]; [lia |]). destruct Hk. }
      intros Hin. apply A in Hin. destruct Hg as [-> | [-> | ->]]; lia. }
    assert (Hfi : find_def (lf_isub L) B = Some (ft 2, [s7; Pos.succ s7], e1)).
    { rewrite Hlow by lia. rewrite find_def_app_notin by (apply Hnames; auto). rewrite Hifn.
      cbn [find_def]. destruct (M.elt_eq (lf_isub L) (lf_isub L)); [reflexivity | congruence]. }
    assert (Hfn : find_def (lf_ineg L) B = Some (ft 1, [s1], e2)).
    { rewrite Hlow by lia. rewrite find_def_app_notin by (apply Hnames; auto). rewrite Hifn.
      cbn [find_def]. destruct (M.elt_eq (lf_ineg L) (lf_isub L)) as [E |]; [rewrite EN, EI in E; lia |].
      destruct (M.elt_eq (lf_ineg L) (lf_ineg L)); [reflexivity | congruence]. }
    assert (Hfa : find_def (lf_iadd L) B = Some (ft 2, [s2; Pos.succ s2], e3)).
    { rewrite Hlow by lia. rewrite find_def_app_notin by (apply Hnames; auto). rewrite Hifn.
      cbn [find_def]. destruct (M.elt_eq (lf_iadd L) (lf_isub L)) as [E |]; [rewrite EA, EI in E; lia |].
      destruct (M.elt_eq (lf_iadd L) (lf_ineg L)) as [E |]; [rewrite EA, EN in E; lia |].
      destruct (M.elt_eq (lf_iadd L) (lf_iadd L)); [reflexivity | congruence]. }
    pose proof (clo _ _ Hfi) as Hci. pose proof (clo _ _ Hfn) as Hcn. pose proof (clo _ _ Hfa) as Hca.
    assert (Hei : forall a b, (a < 2 ^ 63)%N -> (b < 2 ^ 63)%N ->
      exists c, bstep_e (pr p) (cenv p) (M.set s7 (num_val a) (M.set (Pos.succ s7) (num_val b) rho0))
                        e1 (ivl cO cN (Z.of_N a - Z.of_N b)) c).
    { intros a b Ha Hb. eapply isub_eval; try eassumption; try lia.
      - rewrite M.gss. reflexivity.
      - rewrite M.gso by lia. rewrite M.gss. reflexivity. }
    assert (Hen : forall a, (a < 2 ^ 63)%N ->
      exists c, bstep_e (pr p) (cenv p) (M.set s1 (num_val a) rho0) e2 (ivl cO cN (- Z.of_N a)) c).
    { intros a Ha. eapply ineg_eval; try eassumption; try lia. rewrite M.gss. reflexivity. }
    assert (Hea : forall x y, (- 2 ^ 63 < x < 2 ^ 63)%Z -> (- 2 ^ 63 < y < 2 ^ 63)%Z ->
      (- 2 ^ 63 <= x + y < 2 ^ 63)%Z ->
      exists c, bstep_e (pr p) (cenv p) (M.set s2 (ivl cO cN x) (M.set (Pos.succ s2) (ivl cO cN y) rho0)) e3
                        (ivl cO cN (x + y)) c).
    { intros x y Rx Ry Rxy. eapply iadd_eval; try eassumption; try lia.
      - rewrite !M.gso by lia. exact Hci.
      - rewrite M.gss. reflexivity.
      - rewrite M.gso by lia. rewrite M.gss. reflexivity. }
    intros fv ar w vs ws res g Hg.
    destruct (Hbf _ _ _ _ Hg Hn) as (ar' & mk & ps & b & sa & sb & sc & Hbi & Hfd & Hsa & Ht & Hmk).
    assert (Hlt : (lf_isub L < sa /\ lf_ineg L < sa /\ lf_iadd L < sa)%positive) by lia.
    unfold int_names, In in Hf. repeat (destruct Hf as [Hf | Hf]; [subst f |]); [.. | destruct Hf].
    - (* Int.ofNat *)
      intros Hk. assert (Hk2 : exists g', kprim "Int.ofNat" = Some (1, g')) by (eexists; reflexivity).
      destruct Hk2 as (g' & Hk2). pose proof (kprim_ar _ _ _ _ _ Hk Hk2) as ->.
      assert (Hii : int_builtin G L "Int.ofNat" = Some (ar', mk)) by exact Hbi.
      pose proof Hii as Hii'. cbn in Hii'. injection Hii' as Har _. subst ar'.
      cbn in Ht. injection Ht as <- <-.
      assert (Hspec : builtin_spec p G B "Int.ofNat").
      { eapply spec_nat_int with (F := fun n => Z.of_N n) (sa := sa) (e := b); try eassumption; try reflexivity.
        intros n Hn0. eapply body_ofNat with (L := L); try eassumption; try reflexivity; lia. }
      exact (Hspec fv 1 w vs ws res g Hg Hk).
    - (* Int.negSucc *)
      intros Hk. assert (Hk2 : exists g', kprim "Int.negSucc" = Some (1, g')) by (eexists; reflexivity).
      destruct Hk2 as (g' & Hk2). pose proof (kprim_ar _ _ _ _ _ Hk Hk2) as ->.
      assert (Hii : int_builtin G L "Int.negSucc" = Some (ar', mk)) by exact Hbi.
      pose proof Hii as Hii'. cbn in Hii'. injection Hii' as Har _. subst ar'.
      cbn in Ht. injection Ht as <- <-.
      assert (Hspec : builtin_spec p G B "Int.negSucc").
      { eapply spec_nat_int with (F := fun n => (- Z.of_N n - 1)%Z) (sa := sa) (e := b); try eassumption; try reflexivity.
        intros n Hn0. eapply body_negSucc with (L := L); try eassumption; try reflexivity; lia. }
      exact (Hspec fv 1 w vs ws res g Hg Hk).
    - (* Int.add *)
      intros Hk. assert (Hk2 : exists g', kprim "Int.add" = Some (2, g')) by (eexists; reflexivity).
      destruct Hk2 as (g' & Hk2). pose proof (kprim_ar _ _ _ _ _ Hk Hk2) as ->.
      assert (Hii : int_builtin G L "Int.add" = Some (ar', mk)) by exact Hbi.
      pose proof Hii as Hii'. cbn in Hii'. injection Hii' as Har _. subst ar'.
      cbn in Ht. injection Ht as <- <-.
      assert (Hspec : builtin_spec p G B "Int.add").
      { eapply spec_int2 with (F := Z.add) (sa := sa) (e := b); try eassumption; try reflexivity.
        intros x y Rx Ry Rxy. eapply body_add with (L := L); try eassumption; try reflexivity; lia. }
      exact (Hspec fv 2 w vs ws res g Hg Hk).
    - (* Int.neg *)
      intros Hk. assert (Hk2 : exists g', kprim "Int.neg" = Some (1, g')) by (eexists; reflexivity).
      destruct Hk2 as (g' & Hk2). pose proof (kprim_ar _ _ _ _ _ Hk Hk2) as ->.
      assert (Hii : int_builtin G L "Int.neg" = Some (ar', mk)) by exact Hbi.
      pose proof Hii as Hii'. cbn in Hii'. injection Hii' as Har _. subst ar'.
      cbn in Ht. injection Ht as <- <-.
      assert (Hspec : builtin_spec p G B "Int.neg").
      { eapply spec_int1 with (F := Z.opp) (sa := sa) (e := b); try eassumption; try reflexivity.
        intros x Rx Rn. eapply body_neg with (L := L); try eassumption; try reflexivity; lia. }
      exact (Hspec fv 1 w vs ws res g Hg Hk).
    - (* Int.sub *)
      intros Hk. assert (Hk2 : exists g', kprim "Int.sub" = Some (2, g')) by (eexists; reflexivity).
      destruct Hk2 as (g' & Hk2). pose proof (kprim_ar _ _ _ _ _ Hk Hk2) as ->.
      assert (Hii : int_builtin G L "Int.sub" = Some (ar', mk)) by exact Hbi.
      pose proof Hii as Hii'. cbn in Hii'. injection Hii' as Har _. subst ar'.
      cbn in Ht. injection Ht as <- <-.
      assert (Hspec : builtin_spec p G B "Int.sub").
      { eapply spec_int2 with (F := Z.sub) (sa := sa) (e := b); try eassumption; try reflexivity.
        intros x y Rx Ry Rxy. eapply body_sub with (L := L); try eassumption; try reflexivity; lia. }
      exact (Hspec fv 2 w vs ws res g Hg Hk).
    - (* Int.mul *)
      intros Hk. assert (Hk2 : exists g', kprim "Int.mul" = Some (2, g')) by (eexists; reflexivity).
      destruct Hk2 as (g' & Hk2). pose proof (kprim_ar _ _ _ _ _ Hk Hk2) as ->.
      assert (Hii : int_builtin G L "Int.mul" = Some (ar', mk)) by exact Hbi.
      pose proof Hii as Hii'. cbn in Hii'. injection Hii' as Har _. subst ar'.
      cbn in Ht. injection Ht as <- <-.
      assert (Hspec : builtin_spec p G B "Int.mul").
      { eapply spec_int2 with (F := Z.mul) (sa := sa) (e := b); try eassumption; try reflexivity.
        intros x y Rx Ry Rxy. eapply body_mul with (L := L); try eassumption; try reflexivity; lia. }
      exact (Hspec fv 2 w vs ws res g Hg Hk).
    - (* Int.natAbs *)
      intros Hk. assert (Hk2 : exists g', kprim "Int.natAbs" = Some (1, g')) by (eexists; reflexivity).
      destruct Hk2 as (g' & Hk2). pose proof (kprim_ar _ _ _ _ _ Hk Hk2) as ->.
      assert (Hii : int_builtin G L "Int.natAbs" = Some (ar', mk)) by exact Hbi.
      pose proof Hii as Hii'. cbn in Hii'. injection Hii' as Har _. subst ar'.
      cbn in Ht. injection Ht as <- <-.
      assert (Hspec : builtin_spec p G B "Int.natAbs").
      { eapply spec_int_nat with (F := Z.abs_N) (sa := sa) (e := b); try eassumption; try reflexivity.
        intros x Rx Rn. eapply body_natAbs with (L := L); try eassumption; try reflexivity; lia. }
      exact (Hspec fv 1 w vs ws res g Hg Hk).
    - (* Int.toNat *)
      intros Hk. assert (Hk2 : exists g', kprim "Int.toNat" = Some (1, g')) by (eexists; reflexivity).
      destruct Hk2 as (g' & Hk2). pose proof (kprim_ar _ _ _ _ _ Hk Hk2) as ->.
      assert (Hii : int_builtin G L "Int.toNat" = Some (ar', mk)) by exact Hbi.
      pose proof Hii as Hii'. cbn in Hii'. injection Hii' as Har _. subst ar'.
      cbn in Ht. injection Ht as <- <-.
      assert (Hspec : builtin_spec p G B "Int.toNat").
      { eapply spec_int_nat with (F := Z.to_N) (sa := sa) (e := b); try eassumption; try reflexivity.
        intros x Rx Rn. eapply body_toNat with (L := L); try eassumption; try reflexivity; lia. }
      exact (Hspec fv 1 w vs ws res g Hg Hk).
    - (* Int.decEq *)
      intros Hk. assert (Hk2 : exists g', kprim "Int.decEq" = Some (2, g')) by (eexists; reflexivity).
      destruct Hk2 as (g' & Hk2). pose proof (kprim_ar _ _ _ _ _ Hk Hk2) as ->.
      assert (Hii : int_builtin G L "Int.decEq" = Some (ar', mk)) by exact Hbi.
      pose proof Hii as Hii'. cbn in Hii'. injection Hii' as Har _. subst ar'.
      cbn in Ht. injection Ht as <- <-.
      assert (Hspec : builtin_spec p G B "Int.decEq").
      { eapply spec_int_cmp with (C := Z.eqb) (sa := sa) (e := b); try eassumption; try reflexivity.
        intros x y Rx Ry. eapply body_decEq with (L := L); try eassumption; try reflexivity; lia. }
      exact (Hspec fv 2 w vs ws res g Hg Hk).
    - (* Int.decLt *)
      intros Hk. assert (Hk2 : exists g', kprim "Int.decLt" = Some (2, g')) by (eexists; reflexivity).
      destruct Hk2 as (g' & Hk2). pose proof (kprim_ar _ _ _ _ _ Hk Hk2) as ->.
      assert (Hii : int_builtin G L "Int.decLt" = Some (ar', mk)) by exact Hbi.
      pose proof Hii as Hii'. cbn in Hii'. injection Hii' as Har _. subst ar'.
      cbn in Ht. injection Ht as <- <-.
      assert (Hspec : builtin_spec p G B "Int.decLt").
      { eapply spec_int_cmp with (C := Z.ltb) (sa := sa) (e := b); try eassumption; try reflexivity.
        intros x y Rx Ry. eapply body_decLt with (L := L); try eassumption; try reflexivity; lia. }
      exact (Hspec fv 2 w vs ws res g Hg Hk).
    - (* Int.decLe *)
      intros Hk. assert (Hk2 : exists g', kprim "Int.decLe" = Some (2, g')) by (eexists; reflexivity).
      destruct Hk2 as (g' & Hk2). pose proof (kprim_ar _ _ _ _ _ Hk Hk2) as ->.
      assert (Hii : int_builtin G L "Int.decLe" = Some (ar', mk)) by exact Hbi.
      pose proof Hii as Hii'. cbn in Hii'. injection Hii' as Har _. subst ar'.
      cbn in Ht. injection Ht as <- <-.
      assert (Hspec : builtin_spec p G B "Int.decLe").
      { eapply spec_int_cmp with (C := Z.leb) (sa := sa) (e := b); try eassumption; try reflexivity.
        intros x y Rx Ry. eapply body_decLe with (L := L); try eassumption; try reflexivity; lia. }
      exact (Hspec fv 2 w vs ws res g Hg Hk).
    - (* Int.ediv *)
      intros Hk. assert (Hk2 : exists g', kprim "Int.ediv" = Some (2, g')) by (eexists; reflexivity).
      destruct Hk2 as (g' & Hk2). pose proof (kprim_ar _ _ _ _ _ Hk Hk2) as ->.
      assert (Hii : int_builtin G L "Int.ediv" = Some (ar', mk)) by exact Hbi.
      pose proof Hii as Hii'. cbn in Hii'. injection Hii' as Har _. subst ar'.
      cbn in Ht. injection Ht as <- <-.
      assert (Hspec : builtin_spec p G B "Int.ediv").
      { eapply spec_int2 with (F := zediv) (sa := sa) (e := b); try eassumption; try reflexivity.
        intros x y Rx Ry Rxy. eapply body_ediv with (L := L); try eassumption; try reflexivity; lia. }
      exact (Hspec fv 2 w vs ws res g Hg Hk).
    - (* Int.emod *)
      intros Hk. assert (Hk2 : exists g', kprim "Int.emod" = Some (2, g')) by (eexists; reflexivity).
      destruct Hk2 as (g' & Hk2). pose proof (kprim_ar _ _ _ _ _ Hk Hk2) as ->.
      assert (Hii : int_builtin G L "Int.emod" = Some (ar', mk)) by exact Hbi.
      pose proof Hii as Hii'. cbn in Hii'. injection Hii' as Har _. subst ar'.
      cbn in Ht. injection Ht as <- <-.
      assert (Hspec : builtin_spec p G B "Int.emod").
      { eapply spec_int2 with (F := zemod) (sa := sa) (e := b); try eassumption; try reflexivity.
        intros x y Rx Ry Rxy. eapply body_emod with (L := L); try eassumption; try reflexivity; lia. }
      exact (Hspec fv 2 w vs ws res g Hg Hk).
  Qed.
  Theorem str_builtin_spec :
    strs_okb p = true -> ip_decl (CEval.P p) "String.decEq" = None -> builtin_spec p G B "String.decEq".
  Proof.
    intros Hs Hn.
    destruct (strs_okb_sound p Hs) as (cn & cc & jn & jc & Hcn & Hcc & Htnc & Hjn & Hjc & Hjnc).
    destruct (bool_ok_cenv p Hinds fT tT Hbool) as (HfT & jF & jT & HjF & HjT & HjFT).
    intros fv ar w vs ws res g Hg.
    destruct (Hbf _ _ _ _ Hg Hn) as (ar' & mk & ps & b & sa & sb & sc & Hbi & Hfd & Hsa & Ht & Hmk).
    intros Hk. assert (Hk2 : exists g', kprim "String.decEq" = Some (2, g')) by (eexists; reflexivity).
    destruct Hk2 as (g' & Hk2). pose proof (kprim_ar _ _ _ _ _ Hk Hk2) as ->.
    assert (Hii : array_builtin G L "String.decEq" = Some (ar', mk)) by exact Hbi.
    pose proof Hii as Hii'. cbn in Hii'. injection Hii' as Har Hmk'. subst ar'. subst mk.
    cbn in Ht. injection Ht as <- <-.
    destruct Hbool as (bt & Hbt & Hb0 & Hb1).
    unfold bool_tags, enum_tag, get_ctor, opt_to_tm, tbind, fresh, tret in Hmk.
    rewrite Hcd in Hmk. rewrite Hbt, Hcn, Hcc in Hmk. cbn -[pop streq_body] in Hmk. rewrite Hb0, Hb1 in Hmk.
    cbn -[pop streq_body] in Hmk. injection Hmk as <- _.
    assert (Hspec : builtin_spec p G B "String.decEq").
    { eapply (spec_streq p G B cn cc jn jc fT tT jF jT); try eassumption; try (exists bt; auto); try lia. }
    exact (Hspec fv 2 w vs ws res g Hg Hk).
  Qed.
End FromTr.

(** ** The main theorem with the [Int] builtins *)

(** Every builtin called is proved: one of [all_proved_builtins],
    [nat_loop_builtins] or [uint_more_builtins], an array builtin when the list constructors have
    the expected layouts, or an [Int] builtin when the [Int] constructors
    have the expected layouts. *)
Definition uses_proved_builtins_all (p : program) : bool :=
  forallb (fun n => match ip_decl (CEval.P p) n with
                   | None => mem n all_proved_builtins || mem n (nat_loop_builtins ++ uint_more_builtins)
                             || (mem n array_builtins && lists_okb p)
                             || (mem n int_names && ints_okb p)
                             || ((n =? "String.decEq") && strs_okb p)
                   | Some _ => true
                   end) (externs_of p)
  && bool_okb p.

Theorem lambdapure_to_anf_closed_all (p : program) env e prs fuel v :
  wf_prog p = true -> tr_ok p = true -> uses_proved_builtins_all p = true ->
  to_anf p = inr ((env, e), prs) ->
  ceval_prog fuel p = Ok v ->
  exists G B main, e = Efun B main /\ anf_globals_of p = Some G /\
    eval_decl (iprog_of p) fuel (prog_entry p) = Ok (erase v) /\
    exists v' k, bstep_e (pr p) (cenv p) (M.empty _) e v' k /\ V (cd p) G B v v'.
Proof.
  intros Hwf Hok Hu Hto Hrun.
  destruct (to_anf_structure_LI p env e prs Hwf Hok Hto)
    as (G & B & main & L & gb & s6 & lf & s7 & ifn & s8 & He & Htf & Hg & Hcd & Hext & Hbl & HE7 & Hgb6 & HE8 & Hlow & HL & Hgb).
  destruct (to_anf_structure p env e prs Hwf Hok Hto) as (G' & B' & main' & He' & _ & Hbf & Hg' & _).
  rewrite Hg in Hg'. injection Hg' as <-. rewrite He in He'. injection He' as <- <-.
  exists G, B, main. split; [exact He |]. split; [exact Hg |].
  split; [apply ceval_prog_erase; exact Hrun |].
  unfold uses_proved_builtins_all in Hu. apply andb_prop in Hu as [Hu Hb].
  destruct (bool_okb_sound p Hb) as (fT & tT & Hbool).
  assert (Hinds : inds_ok (cd p) = true).
  { unfold wf_prog in Hwf. apply andb_prop in Hwf as [_ Hwf]. exact Hwf. }
  eapply lambdapure_to_anf_correct_spec; [exact Hwf | exact Hto | exact He | exact Htf | | exact Hrun].
  intros f Hn. intros fv ar w vs ws r g Hgl.
  pose proof (Hext _ _ Hgl Hn) as Hx. rewrite forallb_forall in Hu. specialize (Hu f Hx).
  rewrite Hn in Hu. apply orb_true_iff in Hu as [Hu | Hu];
    [apply orb_true_iff in Hu as [Hu | Hu]; [apply orb_true_iff in Hu as [Hu | Hu];
       [apply orb_true_iff in Hu as [Hu | Hu] | ] | ] |].
  - revert fv ar w vs ws r g Hgl.
    eapply (all_proved_builtins_spec p G B); first [eassumption | exact (bool_okb_sound p Hb) | apply mem_In; exact Hu].
  - apply mem_In, in_app_or in Hu as [Hu | Hu]; revert fv ar w vs ws r g Hgl.
    + eapply (nat_loop_builtin_spec p G B); eassumption.
    + eapply (uint_more_builtin_spec_In p G B); eassumption.
  - apply andb_prop in Hu as [Hm Hl]. apply mem_In in Hm.
    revert fv ar w vs ws r g Hgl. eapply array_builtin_spec; eassumption.
  - apply andb_prop in Hu as [Hm Hl]. apply mem_In in Hm.
    revert fv ar w vs ws r g Hgl. eapply int_builtin_spec; eassumption.
  - apply andb_prop in Hu as [Hm Hl]. apply bs_eqb_eq in Hm. subst f.
    revert fv ar w vs ws r g Hgl. eapply str_builtin_spec; eassumption.
Qed.

Print Assumptions lambdapure_to_anf_closed_all.
