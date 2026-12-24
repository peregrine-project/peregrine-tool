(** * [Nat.gcd] and [Nat.log2]
    Each is a local recursive function ([gcd_body], [log2_body] of
    [ToANF.v]) whose recursive call is a tail call: Euclid's algorithm, and
    halving with the number of steps as second argument. *)
From Stdlib Require Import List NArith ZArith Bool Lia Uint63.
From MetaRocq.Utils Require Import bytestring.
From CertiRocq.LambdaANF Require Import term eval term_util identifiers List_util.
From Peregrine.lambdapure Require Import Syntax Eval ToANF CEval Correct Builtins.

Import ListNotations.
Local Open Scope bs_scope.

Definition nat_loop_builtins : list string := ["Nat.gcd"; "Nat.log2"].

Section NatLoops.
  Variables (p : program) (G : genv) (B : fundefs) (fT tT : ctor_tag) (jF jT : ctor_ty_info).
  Hypothesis Hbool : bool_ok p fT tT.
  Hypothesis HfT : fT <> tT.
  Hypothesis HjF : M.get fT (cenv p) = Some jF.
  Hypothesis HjT : M.get tT (cenv p) = Some jT.
  Hypothesis HjFT : ctor_ind_tag jF = ctor_ind_tag jT.

  Lemma bool_case e1 e2 b : caseConsistent (cenv p) [(tT, e1); (fT, e2)] (if b : bool then tT else fT).
  Proof.
    destruct b.
    - econstructor; [exact HjT | exact HjT | reflexivity |].
      econstructor; [exact HjT | exact HjF | congruence | constructor].
    - econstructor; [exact HjF | exact HjT | congruence |].
      econstructor; [exact HjF | exact HjF | reflexivity | constructor].
  Qed.

  Lemma bool_tags_eq : cd_bool_tags (cd p) = (fT, tT).
  Proof. apply bool_ok_tags. exact Hbool. Qed.

  Ltac gs := repeat (rewrite M.gss || (rewrite M.gso by lia) ||
                     match goal with H : M.get ?x ?r = Some _ |- context [M.get ?x ?r] => rewrite H end).
  Ltac ftag := cbn [findtag]; repeat (destruct (M.elt_eq _ _); try congruence); reflexivity.
  (** One primitive operation, whose result is given by the equation [Heq]. *)
  Ltac prim o Heq :=
    eapply BStep_prim; [cbn [get_list]; gs; reflexivity | apply (pr_get p o (fun _ _ => eq_refl)) |
      rewrite bool_tags_eq; cbn [fst snd]; unfold num_val, prim_int; cbn;
        let H := fresh in pose proof Heq as H; cbn in H; rewrite H; reflexivity | reflexivity |].

  Lemma small_mod x y : (x <> 0 -> x < 2 ^ 63 -> N.modulo y x < 2 ^ 63)%N.
  Proof. intros Hx Hs. pose proof (N.mod_lt y x Hx). lia. Qed.

  Section Gcd.
    Variables (g x y z c m : var).
    Hypothesis Hord : (g < x /\ x < y /\ y < z /\ z < c /\ c < m)%positive.
    Definition gfl := Fcons g (ft 2) [x; y] (gcd_body fT tT g x y z c m) Fnil.

    Lemma gcd_eval rho0 : forall b k a, (N.to_nat a < k)%nat -> (a < 2 ^ 63)%N -> (b < 2 ^ 63)%N ->
      exists n, bstep_e (pr p) (cenv p) (M.set x (num_val a) (M.set y (num_val b) (def_funs gfl gfl rho0 rho0)))
                  (gcd_body fT tT g x y z c m) (num_val (N.gcd a b)) n.
    Proof.
      intros b k. revert b.
      assert (Hg : M.get g (def_funs gfl gfl rho0 rho0) = Some (Vfun rho0 gfl g))
        by (apply def_funs_eq; left; reflexivity).
      destruct Hord as (O1 & O2 & O3 & O4 & O5).
      induction k as [| k IH]; intros b a Hk Ha Hb; [lia |].
      destruct (N.eqb a 0) eqn:E.
      - eexists. unfold gcd_body.
        eapply BStep_prim_val; [reflexivity |].
        prim "eqb" (of_Z_eqb a 0 Ha eq_refl). rewrite E. unfold vbool.
        eapply BStep_case; [gs; reflexivity | apply (bool_case _ _ true) | ftag |].
        apply N.eqb_eq in E. subst a. rewrite N.gcd_0_l. apply BStep_halt. gs. reflexivity.
      - pose proof E as Hz. apply N.eqb_neq in Hz.
        destruct (IH a (N.modulo b a)) as (n & Hn);
          [pose proof (N.mod_lt b a Hz); lia | apply small_mod; assumption | exact Ha |].
        rewrite (N.Lcm0.gcd_mod b a) in Hn.
        eexists. unfold gcd_body at 1.
        eapply BStep_prim_val; [reflexivity |].
        prim "eqb" (of_Z_eqb a 0 Ha eq_refl). rewrite E. unfold vbool.
        eapply BStep_case; [gs; reflexivity | apply (bool_case _ _ false) | ftag |].
        prim "mod" (of_Z_mod b a Hb Ha (small_mod a b Hz Ha)).
        eapply BStep_app; [gs; reflexivity | cbn [get_list]; gs; reflexivity |
          cbn [find_def gfl]; destruct (M.elt_eq g g); [reflexivity | congruence] | reflexivity | exact Hn].
    Qed.
  End Gcd.

  Section Log2.
    Variables (g x n o c h m : var).
    Hypothesis Hord : (g < x /\ x < n /\ n < o /\ o < c /\ c < h /\ h < m)%positive.
    Definition lfl := Fcons g (ft 2) [x; n] (log2_body fT tT g x n o c h m) Fnil.

    Lemma log2_eval rho0 : forall k a i, (N.to_nat a < k)%nat -> (a < 2 ^ 63)%N -> (i + N.log2 a < 2 ^ 63)%N ->
      exists j, bstep_e (pr p) (cenv p) (M.set x (num_val a) (M.set n (num_val i) (def_funs lfl lfl rho0 rho0)))
                  (log2_body fT tT g x n o c h m) (num_val (i + N.log2 a)) j.
    Proof.
      assert (Hg : M.get g (def_funs lfl lfl rho0 rho0) = Some (Vfun rho0 lfl g))
        by (apply def_funs_eq; left; reflexivity).
      destruct Hord as (O1 & O2 & O3 & O4 & O5 & O6).
      induction k as [| k IH]; intros a i Hk Ha Hi; [lia |].
      destruct (N.leb a 1) eqn:E.
      - eexists. unfold log2_body.
        eapply BStep_prim_val; [reflexivity |].
        prim "leb" (of_Z_leb a 1 Ha eq_refl). rewrite E. unfold vbool.
        eapply BStep_case; [gs; reflexivity | apply (bool_case _ _ true) | ftag |].
        apply N.leb_le in E. replace (N.log2 a) with 0%N by (symmetry; apply N.log2_null; exact E).
        rewrite N.add_0_r. apply BStep_halt. gs. reflexivity.
      - pose proof E as Hz. apply N.leb_gt in Hz.
        assert (Hsh : (N.shiftr a 1 < a)%N) by (rewrite N.shiftr_div_pow2; apply N.div_lt; lia).
        assert (Hlp : (0 < N.log2 a)%N) by (apply N.log2_pos; exact Hz).
        assert (Hl : (i + 1 + N.log2 (N.shiftr a 1) = i + N.log2 a)%N) by (rewrite N.log2_shiftr; lia).
        destruct (IH (N.shiftr a 1) (i + 1)%N) as (j & Hj); [lia | lia | rewrite Hl; exact Hi |].
        rewrite Hl in Hj.
        eexists. unfold log2_body at 1.
        eapply BStep_prim_val; [reflexivity |].
        prim "leb" (of_Z_leb a 1 Ha eq_refl). rewrite E. unfold vbool.
        eapply BStep_case; [gs; reflexivity | apply (bool_case _ _ false) | ftag |].
        prim "lsr" (of_Z_lsr a 1 Ha eq_refl ltac:(lia)).
        prim "add" (of_Z_add i 1 ltac:(lia)).
        eapply BStep_app; [gs; reflexivity | cbn [get_list]; gs; reflexivity |
          cbn [find_def lfl]; destruct (M.elt_eq g g); [reflexivity | congruence] | reflexivity | exact Hj].
    Qed.
  End Log2.

  Lemma spec_Nat_gcd fv w' a b g x y z c m :
    lookup (g_globals G) "Nat.gcd" = Some (GFun fv 2 w') ->
    find_def fv B = Some (ft 2, [a; b], Efun (gfl g x y z c m) (Eapp g (ft 2) [a; b])) ->
    a <> b -> (a < g /\ b < g)%positive ->
    (g < x /\ x < y /\ y < z /\ z < c /\ c < m)%positive ->
    builtin_spec p G B "Nat.gcd".
  Proof.
    intros Hglob Hfd Hab [Hag Hbg] Hord fv' ar w'' vs ws r f Hg Hk HF Hl Hgv.
    rewrite Hglob in Hg. injection Hg as <- <- <-.
    destruct vs as [| ka [| kb [|]]]; try (simpl in Hl; discriminate Hl).
    destruct ws as [| wa [| wb [|]]]; try (apply Forall2_length' in HF; discriminate HF).
    apply Forall2_2 in HF as [Ha Hb].
    assert (Himp : impurePrims "Nat.gcd" = Some (nat2 (fun a b => INum (N.gcd a b)))) by reflexivity.
    destruct (kprim_nat2 _ _ _ _ _ _ Himp Hk Hgv) as (xa & ya & -> & -> & Hxa & Hya & Hr).
    change ((if N.ltb (N.gcd xa ya) (2 ^ 63) then Some (KNum (N.gcd xa ya)) else None) = Some r) in Hr.
    destruct (N.ltb (N.gcd xa ya) (2 ^ 63)) eqn:Es; [| discriminate Hr]. injection Hr as <-.
    apply V_KNum_inv in Ha as [-> _]. apply V_KNum_inv in Hb as [-> _].
    unfold CEval.small in Hxa, Hya. apply N.ltb_lt in Hxa, Hya.
    set (rho1 := M.set a (num_val xa) (M.set b (num_val ya) (def_funs B B (M.empty _) (M.empty _)))).
    destruct (gcd_eval g x y z c m Hord rho1 ya (S (N.to_nat xa)) xa ltac:(lia) Hxa Hya) as (n & Hn).
    eexists [a; b], _, rho1, _, _.
    split; [exact Hfd |]. split; [reflexivity |]. split; [| apply V_num; exact Es].
    eapply BStep_fun. eapply BStep_app; [| | | | exact Hn].
    - apply def_funs_eq. left. reflexivity.
    - cbn [get_list]. rewrite !def_funs_neq by (intros Hin; inversion Hin as [? Hs | ? Hs]; subst; inversion Hs; subst; lia).
      unfold rho1. rewrite M.gss, M.gso, M.gss by congruence. reflexivity.
    - cbn [find_def gfl]. destruct (M.elt_eq g g); [reflexivity | congruence].
    - reflexivity.
  Qed.

  Lemma spec_Nat_log2 fv w' a g x n o c h m z :
    lookup (g_globals G) "Nat.log2" = Some (GFun fv 1 w') ->
    find_def fv B = Some (ft 1, [a], Efun (lfl g x n o c h m) (Eprim_val z (prim_int 0) (Eapp g (ft 2) [a; z]))) ->
    (a < g /\ m < z)%positive ->
    (g < x /\ x < n /\ n < o /\ o < c /\ c < h /\ h < m)%positive ->
    builtin_spec p G B "Nat.log2".
  Proof.
    intros Hglob Hfd [Hag Hmz] Hord fv' ar w'' vs ws r f Hg Hk HF Hl Hgv.
    rewrite Hglob in Hg. injection Hg as <- <- <-.
    destruct vs as [| ka [|]]; try (simpl in Hl; discriminate Hl).
    destruct ws as [| wa [|]]; try (apply Forall2_length' in HF; discriminate HF).
    inversion HF as [| ? ? ? ? Ha _]; subst.
    assert (Himp : impurePrims "Nat.log2" = Some (nat1 (fun a => INum (N.log2 a)))) by reflexivity.
    destruct (kprim_nat1 _ _ _ _ _ Himp Hk Hgv) as (xa & -> & Hxa & Hr).
    change ((if N.ltb (N.log2 xa) (2 ^ 63) then Some (KNum (N.log2 xa)) else None) = Some r) in Hr.
    destruct (N.ltb (N.log2 xa) (2 ^ 63)) eqn:Es; [| discriminate Hr]. injection Hr as <-.
    apply V_KNum_inv in Ha as [-> _].
    unfold CEval.small in Hxa. apply N.ltb_lt in Hxa. pose proof Es as Es'. apply N.ltb_lt in Es'.
    set (rho1 := M.set a (num_val xa) (def_funs B B (M.empty _) (M.empty _))).
    destruct (log2_eval g x n o c h m Hord rho1 (S (N.to_nat xa)) xa 0 ltac:(lia) Hxa Es') as (j & Hj).
    rewrite N.add_0_l in Hj.
    eexists [a], _, rho1, _, _.
    split; [exact Hfd |]. split; [reflexivity |]. split; [| apply V_num; exact Es].
    eapply BStep_fun. eapply BStep_prim_val; [reflexivity |]. eapply BStep_app; [| | | | exact Hj].
    - rewrite M.gso by lia. apply def_funs_eq. left. reflexivity.
    - cbn [get_list]. rewrite M.gso by lia.
      rewrite def_funs_neq by (intros Hin; inversion Hin as [? Hs | ? Hs]; subst; inversion Hs; subst; lia).
      unfold rho1. rewrite !M.gss. reflexivity.
    - cbn [find_def lfl]. destruct (M.elt_eq g g); [reflexivity | congruence].
    - reflexivity.
  Qed.
End NatLoops.

(** ** From the translation *)

Section FromTranslation.
  Variables (p : program) (G : genv) (B : fundefs).
  Hypothesis Hcd : g_cd G = cd p.
  Hypothesis Hinds : inds_ok (cd p) = true.
  Hypothesis Hbf : builtin_facts p G B.

  Lemma nat_loop_builtin_spec f :
    In f nat_loop_builtins -> ip_decl (CEval.P p) f = None -> builtin_spec p G B f.
  Proof.
    intros Hf Hn fv ar w vs ws r g Hg.
    destruct (Hbf _ _ _ _ Hg Hn) as (L & ar' & mk & ps & b & s1 & s2 & Hbi & Hfd & Hlen & Hnd & Hlt & Hmk).
    assert (Htags : forall (k : ctor_tag * ctor_tag -> TM exp) s e s',
               tbind (bool_tags G) k s = inr (e, s') ->
               exists fT tT, bool_ok p fT tT /\ k (fT, tT) s = inr (e, s')).
    { intros k s e s' H. unfold bool_tags, enum_tag, tbind, tret, opt_to_tm in H. rewrite Hcd in H.
      destruct (lookup (cd_inds (cd p)) "Bool") as [tags |] eqn:Hl; [| discriminate H].
      destruct (lookupN tags 0) as [fT |] eqn:H0; [| discriminate H].
      destruct (lookupN tags 1) as [tT |] eqn:H1; [| discriminate H].
      exists fT, tT. split; [exists tags; auto | exact H]. }
    destruct Hf as [<- | [<- | []]].
    - rewrite (builtin_impl_scalar G L "Nat.gcd"
                 (2, fun ps => match ps with [x; y] => nat_gcd G x y | _ => tfail "arity" end) eq_refl) in Hbi.
      injection Hbi as <- <-.
      destruct ps as [| x [| y [|]]]; try discriminate Hmk.
      simpl in Hlen. subst ar.
      unfold nat_gcd in Hmk. apply Htags in Hmk as (fT & tT & Hbool & Hmk).
      destruct (bool_ok_cenv p Hinds fT tT Hbool) as (HfT & jF & jT & HjF & HjT & HjFT).
      unfold tbind, fresh, tret in Hmk. injection Hmk as <- _.
      inversion Hlt as [| ? ? Hx Hlt']; subst. inversion Hlt' as [| ? ? Hy _]; subst.
      inversion Hnd as [| ? ? Hnx _]; subst.
      eapply (spec_Nat_gcd p G B fT tT jF jT Hbool HfT HjF HjT HjFT); [exact Hg | exact Hfd | | | | exact Hg].
      + intros ->. simpl in Hnx. tauto.
      + split; assumption.
      + lia.
    - rewrite (builtin_impl_scalar G L "Nat.log2"
                 (1, fun ps => match ps with [x] => nat_log2 G x | _ => tfail "arity" end) eq_refl) in Hbi.
      injection Hbi as <- <-.
      destruct ps as [| x [|]]; try discriminate Hmk.
      simpl in Hlen. subst ar.
      unfold nat_log2 in Hmk. apply Htags in Hmk as (fT & tT & Hbool & Hmk).
      destruct (bool_ok_cenv p Hinds fT tT Hbool) as (HfT & jF & jT & HjF & HjT & HjFT).
      unfold tbind, fresh, tret in Hmk. injection Hmk as <- _.
      inversion Hlt as [| ? ? Hx _]; subst.
      eapply (spec_Nat_log2 p G B fT tT jF jT Hbool HfT HjF HjT HjFT); [exact Hg | exact Hfd | | | exact Hg]; lia.
  Qed.
End FromTranslation.
