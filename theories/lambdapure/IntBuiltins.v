(** * [Int] builtins
    [builtin_spec] for the [Int] builtins of the translation ([int_builtin]
    of [ToANF.v]). An [Int] is the object [Int.ofNat n] or [Int.negSucc n]
    with one [Nat] field, in the interpreter ([intI]) and in λANF ([ivl]).
    The fields are 63-bit numbers; the range is [-2^63 < z < 2^63]: the
    value [-2^63] is excluded by [kguard] of the checked interpreter (the
    λANF code computes [n + 1] for the field [n] of an [Int.negSucc]). The
    layouts and tags of the two constructors are a decidable condition
    ([ints_okb]). *)
From Stdlib Require Import List NArith ZArith Bool Lia Uint63.
From MetaRocq.Utils Require Import bytestring.
From CertiRocq.LambdaANF Require Import term eval term_util identifiers List_util.
From Peregrine.lambdapure Require Import Syntax Eval ToANF CEval Correct Builtins ArrayBuiltins.

Import ListNotations.
Local Open Scope bs_scope.
Local Open Scope list_scope.

(** ** The interpreter side *)

(** [kprim] of an [Int] builtin with a non-[Bool] result. *)
Lemma kprim_int_inv f ar g vs r :
  String.prefix "Int." f = true -> bool_builtin f = false -> kprim f = Some (ar, g) -> g vs = Some r ->
  exists gi ri, impurePrims f = Some (ar, gi) /\ forallb plain_data vs = true /\
                existsb int_min_k vs = false /\
                gi (map erase vs) = Some ri /\ int_min_i ri = false /\ rekind ri = Some r.
Proof.
  intros Hpre Hbb Hk Hg. unfold kprim in Hk.
  destruct (impurePrims f) as [[ar' gi] |] eqn:Hi; [| discriminate Hk].
  assert (Har : ar' = ar) by (exact (f_equal (fun o : option (nat * (list kval -> option kval)) =>
                                         match o with Some q => fst q | None => 0 end) Hk)).
  subst ar'.
  pose proof (f_equal (fun o : option (nat * (list kval -> option kval)) =>
                         match o with Some q => snd q | None => fun _ => None end) Hk) as Hg2.
  cbv beta iota delta [snd] in Hg2. subst g. cbv beta in Hg.
  destruct (kguard f vs (gi (map erase vs))) eqn:Hgd; [| discriminate Hg].
  unfold kguard in Hgd. rewrite Hpre in Hgd.
  destruct (forallb plain_data vs) eqn:Hp; [| discriminate Hg].
  destruct (gi (map erase vs)) as [ri |] eqn:Hr; [| discriminate Hg].
  apply andb_prop in Hgd as [Hgd _]. apply andb_prop in Hgd as [_ Hgd]. apply andb_prop in Hgd as [Hg1 Hg2].
  apply negb_true_iff in Hg1, Hg2.
  exists gi, ri. repeat split; try assumption; try reflexivity.
  rewrite Hbb in Hg. destruct ri; exact Hg.
Qed.

(** [kprim] of a [Bool]-valued builtin. *)
Lemma kprim_bool_inv f ar g vs r :
  bool_builtin f = true -> kprim f = Some (ar, g) -> g vs = Some r ->
  exists gi b, impurePrims f = Some (ar, gi) /\ forallb plain_data vs = true /\
               gi (map erase vs) = Some (INum b) /\ (b < 2)%N /\ r = KEnum "Bool" b.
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
  rewrite Hbb in Hg. destruct ri; try discriminate Hg.
  destruct (N.ltb n 2) eqn:E; [| discriminate Hg]. injection Hg as <-.
  apply N.ltb_lt in E. exists gi, n. auto.
Qed.

(** The [Int] of a [plain_data] argument. *)
Lemma int_arg_inv a z :
  plain_data a = true -> intOfI (erase a) = Some z ->
  exists ci n sc, a = KCtor ci [KNum n] sc /\ small n = true /\
    ((ci_name ci = "Int.ofNat" /\ z = Z.of_N n) \/
     (ci_name ci = "Int.negSucc" /\ z = (- Z.of_N n - 1)%Z)).
Proof.
  intros Hp Hi. destruct a as [| | | | ci objs sc | |]; try discriminate Hi.
  destruct objs as [| o objs]; [cbn in Hi; discriminate Hi |].
  destruct o as [| n | ind n | | | |]; try (cbn in Hi; discriminate Hi);
    (destruct objs; [| cbn in Hi; discriminate Hi]); [| cbn in Hp; discriminate Hp].
  - cbn [plain_data] in Hp. apply andb_prop in Hp as [Hp _]. apply andb_prop in Hp as [Hn _].
    exists ci, n, sc. split; [reflexivity |]. split; [exact Hn |].
    cbn [erase map intOfI] in Hi.
    destruct (ci_name ci =? "Int.ofNat") eqn:E1.
    + apply bs_eqb_eq in E1. injection Hi as <-. left. auto.
    + destruct (ci_name ci =? "Int.negSucc") eqn:E2; [| discriminate Hi].
      apply bs_eqb_eq in E2. injection Hi as <-. right. auto.
Qed.

Lemma int_min_k_neg ci n sc :
  ci_name ci = "Int.negSucc" -> int_min_k (KCtor ci [KNum n] sc) = false -> n <> (2 ^ 63 - 1)%N.
Proof.
  intros Hn H E. subst n. cbn [int_min_k] in H. rewrite Hn in H. cbn in H. discriminate H.
Qed.

(** The result [intI z], back. *)
Lemma rekind_intI z r :
  rekind (intI z) = Some r ->
  ((0 <= z)%Z /\ (Z.to_N z < 2 ^ 63)%N /\ r = KCtor intOfNatInfo [KNum (Z.to_N z)] []) \/
  ((z < 0)%Z /\ (Z.to_N (- z - 1) < 2 ^ 63)%N /\ r = KCtor intNegSuccInfo [KNum (Z.to_N (- z - 1))] []).
Proof.
  destruct z as [| q | q]; cbn [intI rekind]; intros H.
  - injection H as <-. left. cbn. repeat split; (lia || reflexivity).
  - destruct (N.ltb (Z.to_N (Z.pos q)) (2 ^ 63)) eqn:E; [| discriminate H].
    cbn in H. injection H as <-. apply N.ltb_lt in E. left. repeat split; (lia || exact E || reflexivity).
  - destruct (N.ltb (Pos.pred_N q) (2 ^ 63)) eqn:E; [| discriminate H].
    cbn in H. injection H as <-. apply N.ltb_lt in E.
    assert (Eq : Z.to_N (- Z.neg q - 1) = Pos.pred_N q) by lia.
    right. rewrite Eq. repeat split; (lia || exact E || reflexivity).
Qed.

Lemma int_min_i_intI z : int_min_i (intI z) = false -> z <> (- 2 ^ 63)%Z.
Proof. intros H E. subst z. cbn in H. discriminate H. Qed.

(** ** Euclidean division *)

Lemma ndiv_le a b : (a / b <= a)%N.
Proof.
  destruct (N.eq_dec b 0) as [-> | Hb]; [rewrite N.div_0_r; lia |].
  apply N.Div0.div_le_upper_bound. nia.
Qed.

Lemma zdiv_negsucc m n : (0 <= m)%Z -> (0 < n)%Z -> ((- m - 1) / n = - (m / n) - 1)%Z.
Proof.
  intros Hm Hn. pose proof (Z.mod_pos_bound m n Hn). pose proof (Z.div_mod m n ltac:(lia)).
  symmetry. apply Z.div_unique with (r := (n - 1 - m mod n)%Z); [left; lia | lia].
Qed.

Lemma zmod_negsucc m n : (0 <= m)%Z -> (0 < n)%Z -> ((- m - 1) mod n = n - 1 - m mod n)%Z.
Proof.
  intros Hm Hn. pose proof (Z.mod_pos_bound m n Hn). pose proof (Z.div_mod m n ltac:(lia)).
  symmetry. apply Z.mod_unique with (q := (- (m / n) - 1)%Z); [left; lia | lia].
Qed.

Lemma zediv_pos a b : (0 < b)%Z -> zediv a b = (a / b)%Z.
Proof.
  intros Hb. unfold zediv, zemod. destruct (Z.eqb_spec b 0); [lia |].
  rewrite Z.abs_eq by lia. pose proof (Z.div_mod a b ltac:(lia)).
  replace (a - a mod b)%Z with (b * (a / b))%Z by lia. rewrite Z.mul_comm. apply Z.div_mul. lia.
Qed.

Lemma zediv_neg a b : (b < 0)%Z -> zediv a b = (- (a / - b))%Z.
Proof.
  intros Hb. unfold zediv, zemod. destruct (Z.eqb_spec b 0); [lia |].
  rewrite Z.abs_neq by lia. pose proof (Z.div_mod a (- b) ltac:(lia)).
  replace (a - a mod - b)%Z with ((- (a / - b)) * b)%Z by lia. apply Z.div_mul. lia.
Qed.

Lemma zemod_nz a b : (b <> 0)%Z -> zemod a b = (a mod Z.abs b)%Z.
Proof. intros Hb. unfold zemod. destruct (Z.eqb_spec b 0); [lia | reflexivity]. Qed.

(** ** Primitive values *)

Section PrimVals.
  Variables (fT tT : ctor_tag).

  Lemma pv_add x y : (x + y < 2 ^ 63)%N ->
    prim_impl fT tT "add" [num_val x; num_val y] = Some (num_val (x + y)).
  Proof. intros H. unfold num_val, prim_int. cbn. rewrite of_Z_add by exact H. reflexivity. Qed.

  Lemma pv_sub x y : (x < 2 ^ 63)%N -> (y <= x)%N ->
    prim_impl fT tT "sub" [num_val x; num_val y] = Some (num_val (x - y)).
  Proof. intros H H'. unfold num_val, prim_int. cbn. rewrite of_Z_sub by assumption. reflexivity. Qed.

  Lemma pv_mul x y : (x < 2 ^ 63)%N -> (y < 2 ^ 63)%N -> (x * y < 2 ^ 63)%N ->
    prim_impl fT tT "mul" [num_val x; num_val y] = Some (num_val (x * y)).
  Proof. intros H H' H''. unfold num_val, prim_int. cbn. rewrite of_Z_mul by assumption. reflexivity. Qed.

  Lemma pv_div x y : (x < 2 ^ 63)%N -> (y < 2 ^ 63)%N ->
    prim_impl fT tT "div" [num_val x; num_val y] = Some (num_val (x / y)).
  Proof.
    intros H H'. unfold num_val, prim_int. cbn.
    pose proof (ndiv_le x y). rewrite of_Z_div by lia.
    reflexivity.
  Qed.

  Lemma pv_mod x y : (x < 2 ^ 63)%N -> (y < 2 ^ 63)%N ->
    prim_impl fT tT "mod" [num_val x; num_val y] = Some (num_val (N.modulo x y)).
  Proof.
    intros H H'. unfold num_val, prim_int. cbn.
    pose proof (N.Div0.mod_le x y). rewrite of_Z_mod by lia.
    reflexivity.
  Qed.

  Lemma pv_eqb x y : (x < 2 ^ 63)%N -> (y < 2 ^ 63)%N ->
    prim_impl fT tT "eqb" [num_val x; num_val y] = Some (vbool fT tT (N.eqb x y)).
  Proof. intros H H'. unfold num_val, prim_int. cbn. rewrite of_Z_eqb by assumption. reflexivity. Qed.

  Lemma pv_ltb x y : (x < 2 ^ 63)%N -> (y < 2 ^ 63)%N ->
    prim_impl fT tT "ltb" [num_val x; num_val y] = Some (vbool fT tT (N.ltb x y)).
  Proof. intros H H'. unfold num_val, prim_int. cbn. rewrite of_Z_ltb by assumption. reflexivity. Qed.

  Lemma pv_leb x y : (x < 2 ^ 63)%N -> (y < 2 ^ 63)%N ->
    prim_impl fT tT "leb" [num_val x; num_val y] = Some (vbool fT tT (N.leb x y)).
  Proof. intros H H'. unfold num_val, prim_int. cbn. rewrite of_Z_leb by assumption. reflexivity. Qed.
End PrimVals.

(** ** [Int] in λANF *)

Section Ints.
  Variables (p : program) (G : genv) (B : fundefs).
  Variables (cO cN : cinfo) (jO jN : ctor_ty_info) (fT tT : ctor_tag) (jF jT : ctor_ty_info).
  Hypothesis HcO : lookup (cd_ctors (cd p)) "Int.ofNat" = Some cO.
  Hypothesis HcN : lookup (cd_ctors (cd p)) "Int.negSucc" = Some cN.
  Hypothesis HlO : exists t, c_layout cO = [FObject 0 t].
  Hypothesis HlN : exists t, c_layout cN = [FObject 0 t].
  Hypothesis HtON : c_tag cO <> c_tag cN.
  Hypothesis HjO : M.get (c_tag cO) (cenv p) = Some jO.
  Hypothesis HjN : M.get (c_tag cN) (cenv p) = Some jN.
  Hypothesis HjON : ctor_ind_tag jO = ctor_ind_tag jN.
  Hypothesis Hbool : bool_ok p fT tT.
  Hypothesis HfT : fT <> tT.
  Hypothesis HjF : M.get fT (cenv p) = Some jF.
  Hypothesis HjT : M.get tT (cenv p) = Some jT.
  Hypothesis HjFT : ctor_ind_tag jF = ctor_ind_tag jT.

  Notation V := (V (cd p) G B).
  Notation tO := (c_tag cO).
  Notation tN := (c_tag cN).

  (** The λANF value of an [Int]. *)
  Definition ivl (z : Z) : val :=
    if Z.leb 0 z then Vconstr tO [num_val (Z.to_N z)] else Vconstr tN [num_val (Z.to_N (- z - 1))].

  Lemma ivl_of n : ivl (Z.of_N n) = Vconstr tO [num_val n].
  Proof. unfold ivl. destruct (Z.leb_spec 0 (Z.of_N n)); [| lia]. rewrite N2Z.id. reflexivity. Qed.

  Lemma ivl_pos z : (0 <= z)%Z -> ivl z = Vconstr tO [num_val (Z.to_N z)].
  Proof. intros H. unfold ivl. destruct (Z.leb_spec 0 z); [reflexivity | lia]. Qed.

  Lemma ivl_negz z : (z < 0)%Z -> ivl z = Vconstr tN [num_val (Z.to_N (- z - 1))].
  Proof. intros H. unfold ivl. destruct (Z.leb_spec 0 z); [lia | reflexivity]. Qed.

  Lemma ivl_neg n : ivl (- Z.of_N n - 1) = Vconstr tN [num_val n].
  Proof.
    unfold ivl. destruct (Z.leb_spec 0 (- Z.of_N n - 1)); [lia |].
    replace (- (- Z.of_N n - 1) - 1)%Z with (Z.of_N n) by lia. rewrite N2Z.id. reflexivity.
  Qed.

  (** The argument of an [Int] builtin: [Int.ofNat n] or [Int.negSucc n]. *)
  Lemma V_int_arg a v z :
    plain_data a = true -> intOfI (erase a) = Some z -> V a v ->
    v = ivl z /\ (- 2 ^ 63 <= z < 2 ^ 63)%Z.
  Proof.
    intros Hp Hi HV.
    destruct (int_arg_inv a z Hp Hi) as (ci & n & sc & -> & Hs & H).
    apply V_ctor_inv in HV as (c & vs & Hc & -> & Hf).
    unfold CEval.small in Hs. apply N.ltb_lt in Hs.
    destruct H as [[Hn ->] | [Hn ->]]; rewrite Hn in Hc.
    - rewrite HcO in Hc. injection Hc as <-. destruct HlO as (t & Hl). rewrite Hl in Hf.
      inversion Hf as [| ? ? ? ? ? o v1 lay vs1 Ho Hv1 Hf1 | |]; subst. inversion Hf1; subst.
      cbn in Ho. injection Ho as <-. apply V_KNum_inv in Hv1 as [-> _]. rewrite ivl_of. split; [reflexivity | lia].
    - rewrite HcN in Hc. injection Hc as <-. destruct HlN as (t & Hl). rewrite Hl in Hf.
      inversion Hf as [| ? ? ? ? ? o v1 lay vs1 Ho Hv1 Hf1 | |]; subst. inversion Hf1; subst.
      cbn in Ho. injection Ho as <-. apply V_KNum_inv in Hv1 as [-> _]. rewrite ivl_neg. split; [reflexivity | lia].
  Qed.

  Lemma int_min_arg a z :
    plain_data a = true -> intOfI (erase a) = Some z -> int_min_k a = false -> z <> (- 2 ^ 63)%Z.
  Proof.
    intros Hp Hi Hm. destruct (int_arg_inv a z Hp Hi) as (ci & n & sc & -> & Hs & H).
    destruct H as [[Hn ->] | [Hn ->]]; [lia |].
    pose proof (int_min_k_neg _ _ _ Hn Hm). lia.
  Qed.

  (** The result of an [Int] builtin. *)
  Lemma V_int_res z r : rekind (intI z) = Some r -> V r (ivl z).
  Proof.
    intros H. apply rekind_intI in H as [(Hz & Hs & ->) | (Hz & Hs & ->)]; unfold ivl.
    - destruct (Z.leb_spec 0 z); [| lia].
      eapply V_ctor; [exact HcO |]. destruct HlO as (t & ->).
      econstructor; [reflexivity | apply V_num; apply N.ltb_lt; exact Hs | constructor].
    - destruct (Z.leb_spec 0 z); [lia |].
      eapply V_ctor; [exact HcN |]. destruct HlN as (t & ->).
      econstructor; [reflexivity | apply V_num; apply N.ltb_lt; exact Hs | constructor].
  Qed.

  Lemma rekind_intI_range z r : rekind (intI z) = Some r -> (- 2 ^ 63 <= z < 2 ^ 63)%Z.
  Proof. intros H. apply rekind_intI in H as [(Hz & Hs & _) | (Hz & Hs & _)]; lia. Qed.

  Lemma HccI e1 e2 t : t = tO \/ t = tN -> caseConsistent (cenv p) [(tO, e1); (tN, e2)] t.
  Proof.
    intros [-> | ->].
    - econstructor; [exact HjO | exact HjO | reflexivity |].
      econstructor; [exact HjO | exact HjN | congruence | constructor].
    - econstructor; [exact HjN | exact HjO | congruence |].
      econstructor; [exact HjN | exact HjN | reflexivity | constructor].
  Qed.

  Lemma HccB e1 e2 t : t = tT \/ t = fT -> caseConsistent (cenv p) [(tT, e1); (fT, e2)] t.
  Proof.
    intros [-> | ->].
    - econstructor; [exact HjT | exact HjT | reflexivity |].
      econstructor; [exact HjT | exact HjF | congruence | constructor].
    - econstructor; [exact HjF | exact HjT | congruence |].
      econstructor; [exact HjF | exact HjF | reflexivity | constructor].
  Qed.

  Lemma Htags : cd_bool_tags (cd p) = (fT, tT).
  Proof. apply bool_ok_tags. exact Hbool. Qed.

  Ltac gs := repeat (rewrite M.gss || (rewrite M.gso by (try congruence; try lia)) ||
                     match goal with H : M.get ?x ?r = Some _ |- context [M.get ?x ?r] => rewrite H end).
  Ltac callf Hc := eapply BStep_letapp; [gs; reflexivity | cbn [get_list]; gs; reflexivity | eassumption | reflexivity | exact Hc |].
  Ltac ftag := cbn [findtag]; repeat (destruct (M.elt_eq _ _); try congruence); reflexivity.
  Ltac prget := match goal with |- M.get (pop ?o) (pr p) = _ => apply (pr_get p o (fun _ _ => eq_refl)) end.
  Ltac pv := rewrite ?Htags; cbn [fst snd];
             first [apply pv_add | apply pv_sub | apply pv_mul | apply pv_div | apply pv_mod
                   | apply pv_eqb | apply pv_ltb | apply pv_leb]; lia.
  Ltac rwb := repeat match goal with
                     | H : ?x = true |- context [?x] => rewrite H
                     | H : ?x = false |- context [?x] => rewrite H
                     end.
  Ltac ev1 :=
    match goal with
    | |- bstep_e _ _ _ (Ehalt _) _ _ => apply BStep_halt; gs; try reflexivity
    | |- bstep_e _ _ _ (Econstr _ _ _ _) _ _ => eapply BStep_constr; [cbn [get_list]; gs; reflexivity | reflexivity |]
    | |- bstep_e _ _ _ (Eproj _ _ _ _ _) _ _ => eapply BStep_proj; [gs; reflexivity | reflexivity |]
    | |- bstep_e _ _ _ (Eprim_val _ _ _) _ _ =>
        eapply BStep_prim_val; [reflexivity |];
        try change (Vprim (prim_int 1%Z)) with (num_val 1); try change (Vprim (prim_int 0%Z)) with (num_val 0)
    | |- bstep_e _ _ _ (Eprim _ _ _ _) _ _ =>
        eapply BStep_prim; [cbn [get_list]; gs; reflexivity | prget | pv | reflexivity |]
    | |- bstep_e _ _ _ (Ecase _ _) _ _ =>
        unfold vbool; rwb; eapply BStep_case; [gs; reflexivity | first [apply HccI | apply HccB]; auto | ftag |]
    end.
  Ltac run := repeat ev1.


  Lemma int_cases z : (- 2 ^ 63 < z < 2 ^ 63)%Z ->
    (exists n, z = Z.of_N n /\ (n < 2 ^ 63)%N) \/ (exists n, z = (- Z.of_N n - 1)%Z /\ (n < 2 ^ 63 - 1)%N).
  Proof.
    intros H. destruct (Z.leb_spec 0 z).
    - left. exists (Z.to_N z). split; lia.
    - right. exists (Z.to_N (- z - 1)). split; lia.
  Qed.

  Lemma int_cases0 z : (- 2 ^ 63 <= z < 2 ^ 63)%Z ->
    (exists n, z = Z.of_N n /\ (n < 2 ^ 63)%N) \/ (exists n, z = (- Z.of_N n - 1)%Z /\ (n < 2 ^ 63)%N).
  Proof.
    intros H. destruct (Z.leb_spec 0 z).
    - left. exists (Z.to_N z). split; lia.
    - right. exists (Z.to_N (- z - 1)). split; lia.
  Qed.

  Notation rho0 := (def_funs B B (M.empty _) (M.empty _)).

  (** ** From [kprim] to the body *)

  (** A binary [Int] builtin with an [Int] result. *)
  Lemma spec_int2 f (F : Z -> Z -> Z) fv w' sa e :
    String.prefix "Int." f = true -> bool_builtin f = false ->
    impurePrims f = Some (i2 (fun a b => intI (F a b))) ->
    lookup (g_globals G) f = Some (GFun fv 2 w') ->
    find_def fv B = Some (ft 2, [sa; Pos.succ sa], e) ->
    (forall x y, (- 2 ^ 63 < x < 2 ^ 63)%Z -> (- 2 ^ 63 < y < 2 ^ 63)%Z -> (- 2 ^ 63 < F x y < 2 ^ 63)%Z ->
       exists c, bstep_e (pr p) (cenv p) (M.set sa (ivl x) (M.set (Pos.succ sa) (ivl y) rho0)) e (ivl (F x y)) c) ->
    builtin_spec p G B f.
  Proof.
    intros Hpre Hbb Himp Hglob Hfd Hbody fv' ar w'' vs ws r g Hg Hk HF Hl Hgv.
    rewrite Hglob in Hg. injection Hg as <- <- <-.
    destruct vs as [| a [| b [|]]]; try (simpl in Hl; discriminate Hl).
    destruct ws as [| wa [| wb [|]]]; try (apply Forall2_length' in HF; discriminate HF).
    apply Forall2_2 in HF as [Ha Hb].
    destruct (kprim_int_inv _ _ _ _ _ Hpre Hbb Hk Hgv) as (gi & ri & Hi & Hp & Hm & Hgi & Hmi & Hr).
    rewrite Himp in Hi. unfold i2 in Hi. injection Hi as <-. cbn [map] in Hgi.
    destruct (intOfI (erase a)) as [x |] eqn:Ex; [| discriminate Hgi].
    destruct (intOfI (erase b)) as [y |] eqn:Ey; [| discriminate Hgi].
    injection Hgi as <-.
    apply forallb_plain_2 in Hp as [Hpa Hpb].
    cbn [existsb] in Hm. apply orb_false_iff in Hm as [Hma Hm]. apply orb_false_iff in Hm as [Hmb _].
    destruct (V_int_arg _ _ _ Hpa Ex Ha) as [-> Rx]. destruct (V_int_arg _ _ _ Hpb Ey Hb) as [-> Ry].
    pose proof (int_min_arg _ _ Hpa Ex Hma). pose proof (int_min_arg _ _ Hpb Ey Hmb).
    pose proof (rekind_intI_range _ _ Hr). pose proof (int_min_i_intI _ Hmi).
    destruct (Hbody x y) as (c & Hc); [lia | lia | lia |].
    exists [sa; Pos.succ sa], e, (M.set sa (ivl x) (M.set (Pos.succ sa) (ivl y) rho0)), (ivl (F x y)), c.
    split; [exact Hfd |]. split; [reflexivity |]. split; [exact Hc |]. apply V_int_res. exact Hr.
  Qed.

  (** A unary [Int] builtin with an [Int] result. *)
  Lemma spec_int1 f (F : Z -> Z) fv w' sa e :
    String.prefix "Int." f = true -> bool_builtin f = false ->
    impurePrims f = Some (i1 (fun a => intI (F a))) ->
    lookup (g_globals G) f = Some (GFun fv 1 w') ->
    find_def fv B = Some (ft 1, [sa], e) ->
    (forall x, (- 2 ^ 63 < x < 2 ^ 63)%Z -> (- 2 ^ 63 < F x < 2 ^ 63)%Z ->
       exists c, bstep_e (pr p) (cenv p) (M.set sa (ivl x) rho0) e (ivl (F x)) c) ->
    builtin_spec p G B f.
  Proof.
    intros Hpre Hbb Himp Hglob Hfd Hbody fv' ar w'' vs ws r g Hg Hk HF Hl Hgv.
    rewrite Hglob in Hg. injection Hg as <- <- <-.
    destruct vs as [| a [|]]; try (simpl in Hl; discriminate Hl).
    destruct ws as [| wa [|]]; try (apply Forall2_length' in HF; discriminate HF).
    inversion HF as [| ? ? ? ? Ha _]; subst.
    destruct (kprim_int_inv _ _ _ _ _ Hpre Hbb Hk Hgv) as (gi & ri & Hi & Hp & Hm & Hgi & Hmi & Hr).
    rewrite Himp in Hi. unfold i1 in Hi. injection Hi as <-. cbn [map] in Hgi.
    destruct (intOfI (erase a)) as [x |] eqn:Ex; [| discriminate Hgi].
    injection Hgi as <-.
    cbn [forallb] in Hp. apply andb_prop in Hp as [Hpa _].
    cbn [existsb] in Hm. apply orb_false_iff in Hm as [Hma _].
    destruct (V_int_arg _ _ _ Hpa Ex Ha) as [-> Rx].
    pose proof (int_min_arg _ _ Hpa Ex Hma).
    pose proof (rekind_intI_range _ _ Hr). pose proof (int_min_i_intI _ Hmi).
    destruct (Hbody x) as (c & Hc); [lia | lia |].
    exists [sa], e, (M.set sa (ivl x) rho0), (ivl (F x)), c.
    split; [exact Hfd |]. split; [reflexivity |]. split; [exact Hc |]. apply V_int_res. exact Hr.
  Qed.

  (** A unary [Int] builtin with a [Nat] result. *)
  Lemma spec_int_nat f (F : Z -> N) fv w' sa e :
    String.prefix "Int." f = true -> bool_builtin f = false ->
    impurePrims f = Some (i1 (fun a => INum (F a))) ->
    lookup (g_globals G) f = Some (GFun fv 1 w') ->
    find_def fv B = Some (ft 1, [sa], e) ->
    (forall x, (- 2 ^ 63 < x < 2 ^ 63)%Z -> (F x < 2 ^ 63)%N ->
       exists c, bstep_e (pr p) (cenv p) (M.set sa (ivl x) rho0) e (num_val (F x)) c) ->
    builtin_spec p G B f.
  Proof.
    intros Hpre Hbb Himp Hglob Hfd Hbody fv' ar w'' vs ws r g Hg Hk HF Hl Hgv.
    rewrite Hglob in Hg. injection Hg as <- <- <-.
    destruct vs as [| a [|]]; try (simpl in Hl; discriminate Hl).
    destruct ws as [| wa [|]]; try (apply Forall2_length' in HF; discriminate HF).
    inversion HF as [| ? ? ? ? Ha _]; subst.
    destruct (kprim_int_inv _ _ _ _ _ Hpre Hbb Hk Hgv) as (gi & ri & Hi & Hp & Hm & Hgi & Hmi & Hr).
    rewrite Himp in Hi. unfold i1 in Hi. injection Hi as <-. cbn [map] in Hgi.
    destruct (intOfI (erase a)) as [x |] eqn:Ex; [| discriminate Hgi].
    injection Hgi as <-.
    cbn [forallb] in Hp. apply andb_prop in Hp as [Hpa _].
    cbn [existsb] in Hm. apply orb_false_iff in Hm as [Hma _].
    destruct (V_int_arg _ _ _ Hpa Ex Ha) as [-> Rx].
    pose proof (int_min_arg _ _ Hpa Ex Hma).
    cbn [rekind] in Hr. destruct (N.ltb (F x) (2 ^ 63)) eqn:Es; [| discriminate Hr]. injection Hr as <-.
    pose proof Es as Es'. apply N.ltb_lt in Es'.
    destruct (Hbody x) as (c & Hc); [lia | exact Es' |].
    exists [sa], e, (M.set sa (ivl x) rho0), (num_val (F x)), c.
    split; [exact Hfd |]. split; [reflexivity |]. split; [exact Hc |]. apply V_num. exact Es.
  Qed.

  (** A binary [Int] comparison. *)
  Lemma spec_int_cmp f (C : Z -> Z -> bool) fv w' sa e :
    bool_builtin f = true ->
    impurePrims f = Some (i2 (fun a b => boolI (C a b))) ->
    lookup (g_globals G) f = Some (GFun fv 2 w') ->
    find_def fv B = Some (ft 2, [sa; Pos.succ sa], e) ->
    (forall x y, (- 2 ^ 63 <= x < 2 ^ 63)%Z -> (- 2 ^ 63 <= y < 2 ^ 63)%Z ->
       exists c, bstep_e (pr p) (cenv p) (M.set sa (ivl x) (M.set (Pos.succ sa) (ivl y) rho0)) e
                         (vbool fT tT (C x y)) c) ->
    builtin_spec p G B f.
  Proof.
    intros Hbb Himp Hglob Hfd Hbody fv' ar w'' vs ws r g Hg Hk HF Hl Hgv.
    rewrite Hglob in Hg. injection Hg as <- <- <-.
    destruct vs as [| a [| b [|]]]; try (simpl in Hl; discriminate Hl).
    destruct ws as [| wa [| wb [|]]]; try (apply Forall2_length' in HF; discriminate HF).
    apply Forall2_2 in HF as [Ha Hb].
    destruct (kprim_bool_inv _ _ _ _ _ Hbb Hk Hgv) as (gi & bn & Hi & Hp & Hgi & Hb2 & ->).
    rewrite Himp in Hi. unfold i2 in Hi. injection Hi as <-. cbn [map] in Hgi.
    destruct (intOfI (erase a)) as [x |] eqn:Ex; [| discriminate Hgi].
    destruct (intOfI (erase b)) as [y |] eqn:Ey; [| discriminate Hgi].
    unfold boolI in Hgi. injection Hgi as <-.
    apply forallb_plain_2 in Hp as [Hpa Hpb].
    destruct (V_int_arg _ _ _ Hpa Ex Ha) as [-> Rx]. destruct (V_int_arg _ _ _ Hpb Ey Hb) as [-> Ry].
    destruct (Hbody x y Rx Ry) as (c & Hc).
    exists [sa; Pos.succ sa], e, (M.set sa (ivl x) (M.set (Pos.succ sa) (ivl y) rho0)), (vbool fT tT (C x y)), c.
    split; [exact Hfd |]. split; [reflexivity |]. split; [exact Hc |].
    destruct Hbool as (tags & Hlk & H0 & H1).
    unfold vbool. destruct (C x y).
    - eapply V_enum; [exact Hlk | exact H1].
    - eapply V_enum; [exact Hlk | exact H0].
  Qed.


  (** [Int.ofNat], [Int.negSucc]: a [Nat] argument. *)
  Lemma spec_nat_int f (F : N -> Z) fv w' sa e :
    String.prefix "Int." f = true -> bool_builtin f = false ->
    impurePrims f = Some (1, fun vs => match vs with [INum n] => Some (intI (F n)) | _ => None end) ->
    lookup (g_globals G) f = Some (GFun fv 1 w') ->
    find_def fv B = Some (ft 1, [sa], e) ->
    (forall n, (n < 2 ^ 63)%N -> exists c, bstep_e (pr p) (cenv p) (M.set sa (num_val n) rho0) e (ivl (F n)) c) ->
    builtin_spec p G B f.
  Proof.
    intros Hpre Hbb Himp Hglob Hfd Hbody fv' ar w'' vs ws r g Hg Hk HF Hl Hgv.
    rewrite Hglob in Hg. injection Hg as <- <- <-.
    destruct vs as [| a [|]]; try (simpl in Hl; discriminate Hl).
    destruct ws as [| wa [|]]; try (apply Forall2_length' in HF; discriminate HF).
    inversion HF as [| ? ? ? ? Ha _]; subst.
    destruct (kprim_int_inv _ _ _ _ _ Hpre Hbb Hk Hgv) as (gi & ri & Hi & Hp & Hm & Hgi & Hmi & Hr).
    rewrite Himp in Hi. injection Hi as <-. cbn [map] in Hgi.
    destruct a as [| n | ind n | | | |]; cbn [erase] in Hgi; try discriminate Hgi; [| cbn in Hp; discriminate Hp].
    injection Hgi as <-.
    apply V_KNum_inv in Ha as [-> Hs]. unfold CEval.small in Hs. pose proof Hs as Hs'. apply N.ltb_lt in Hs'.
    destruct (Hbody n Hs') as (c & Hc).
    exists [sa], e, (M.set sa (num_val n) rho0), (ivl (F n)), c.
    split; [exact Hfd |]. split; [reflexivity |]. split; [exact Hc |]. apply V_int_res. exact Hr.
  Qed.
  Section Block.
    Variable (L : list_funs).
    Hypothesis Hcd : g_cd G = cd p.

    Lemma int_tags_eq s : int_tags G s = inr ((tO, tN), s).
    Proof. unfold int_tags, get_ctor, opt_to_tm, tbind, tret. rewrite Hcd, HcO, HcN. reflexivity. Qed.

    Lemma bool_tags_eq s : bool_tags G s = inr ((fT, tT), s).
    Proof.
      destruct Hbool as (bt & Hbt & H0 & H1).
      unfold bool_tags, enum_tag, opt_to_tm, tbind, tret. rewrite Hcd, Hbt, H0, H1. reflexivity.
    Qed.

    Ltac unf H :=
      unfold int_subnn_body, int_negof_body, int_add_body, int_cmp, case_int, mk_of, mk_negs, p2, lit1, succ,
             call, halt_prim, bconst, int_tags, bool_tags, enum_tag, get_ctor, opt_to_tm, fresh, tbind, tret in H;
      let bt := fresh "bt" in let E := fresh "Ebt" in let E0 := fresh "Ebt" in let E1 := fresh "Ebt" in
      destruct Hbool as (bt & E & E0 & E1);
      rewrite ?Hcd in H; rewrite ?HcO, ?HcN, ?E in H; cbn -[pop prim_int] in H; rewrite ?E0, ?E1 in H; cbn -[pop prim_int] in H.

    (** [subNatNat m n]. *)
    Lemma isub_eval m n s e s' rho a b :
      int_subnn_body G m n s = inr (e, s') -> (m < s)%positive -> (n < s)%positive ->
      M.get m rho = Some (num_val a) -> M.get n rho = Some (num_val b) ->
      (a < 2 ^ 63)%N -> (b < 2 ^ 63)%N ->
      exists c, bstep_e (pr p) (cenv p) rho e (ivl (Z.of_N a - Z.of_N b)) c.
    Proof.
      intros H Hm Hn Ha Hb Ha' Hb'.
      unf H. injection H as <- _. eexists.
      destruct (N.leb b a) eqn:E; pose proof E as E'.
      - apply N.leb_le in E'. replace (Z.of_N a - Z.of_N b)%Z with (Z.of_N (a - b)) by lia.
        rewrite ivl_of. run.
      - apply N.leb_gt in E'. replace (Z.of_N a - Z.of_N b)%Z with (- Z.of_N (b - a - 1) - 1)%Z by lia.
        rewrite ivl_neg. run.
    Qed.

    Lemma ineg_eval q s e s' rho a :
      int_negof_body G q s = inr (e, s') -> (q < s)%positive ->
      M.get q rho = Some (num_val a) -> (a < 2 ^ 63)%N ->
      exists c, bstep_e (pr p) (cenv p) rho e (ivl (- Z.of_N a)) c.
    Proof.
      intros H Hq Ha Ha'.
      unf H. injection H as <- _. eexists.
      destruct (N.eqb a 0) eqn:E; pose proof E as E'.
      - apply N.eqb_eq in E'. subst a. change (- Z.of_N 0)%Z with (Z.of_N 0). rewrite ivl_of. run.
      - apply N.eqb_neq in E'. replace (- Z.of_N a)%Z with (- Z.of_N (a - 1) - 1)%Z by lia.
        rewrite ivl_neg. run.
    Qed.

    (** Calls of the functions of the block. *)
    Variables (mi ni pi ai bi : var) (ei eni ea : exp).
    Hypothesis Hfi : find_def (lf_isub L) B = Some (ft 2, [mi; ni], ei).
    Hypothesis Hei : forall a b, (a < 2 ^ 63)%N -> (b < 2 ^ 63)%N ->
      exists c, bstep_e (pr p) (cenv p) (M.set mi (num_val a) (M.set ni (num_val b) (def_funs B B (M.empty _) (M.empty _))))
                        ei (ivl (Z.of_N a - Z.of_N b)) c.

    Lemma call_isub rho r x y a b k v c' :
      M.get (lf_isub L) rho = Some (Vfun (M.empty _) B (lf_isub L)) ->
      M.get x rho = Some (num_val a) -> M.get y rho = Some (num_val b) ->
      (a < 2 ^ 63)%N -> (b < 2 ^ 63)%N ->
      bstep_e (pr p) (cenv p) (M.set r (ivl (Z.of_N a - Z.of_N b)) rho) k v c' ->
      exists c, bstep_e (pr p) (cenv p) rho (Eletapp r (lf_isub L) (ft 2) [x; y] k) v c.
    Proof.
      intros Hf Hx Hy Ha Hb Hk. destruct (Hei a b Ha Hb) as (c & Hc). eexists.
      eapply BStep_letapp; [exact Hf | cbn [get_list]; rewrite Hx, Hy; reflexivity | exact Hfi | reflexivity | exact Hc | exact Hk].
    Qed.

    (** [Int.add]. *)
    Lemma iadd_eval a b s e s' rho x y :
      int_add_body G L a b s = inr (e, s') -> (a < s)%positive -> (b < s)%positive -> (lf_isub L < s)%positive ->
      M.get (lf_isub L) rho = Some (Vfun (M.empty _) B (lf_isub L)) ->
      M.get a rho = Some (ivl x) -> M.get b rho = Some (ivl y) ->
      (- 2 ^ 63 < x < 2 ^ 63)%Z -> (- 2 ^ 63 < y < 2 ^ 63)%Z -> (- 2 ^ 63 <= x + y < 2 ^ 63)%Z ->
      exists c, bstep_e (pr p) (cenv p) rho e (ivl (x + y)) c.
    Proof.
      intros H Ha Hb Hl Hf Hx Hy Rx Ry Rxy.
      unf H. injection H as <- _.
      destruct (Z.leb_spec 0 x) as [Px | Px]; [rewrite ivl_pos in Hx by exact Px | rewrite ivl_negz in Hx by exact Px];
      (destruct (Z.leb_spec 0 y) as [Py | Py]; [rewrite ivl_pos in Hy by exact Py | rewrite ivl_negz in Hy by exact Py]).
      - replace (x + y)%Z with (Z.of_N (Z.to_N x + Z.to_N y)) by lia. rewrite ivl_of. eexists. run.
      - destruct (Hei (Z.to_N x) (Z.to_N (- y - 1) + 1)) as (c0 & Hc0); [lia | lia |].
        replace (x + y)%Z with (Z.of_N (Z.to_N x) - Z.of_N (Z.to_N (- y - 1) + 1))%Z by lia.
        eexists. run. callf Hc0. run.
      - destruct (Hei (Z.to_N y) (Z.to_N (- x - 1) + 1)) as (c0 & Hc0); [lia | lia |].
        replace (x + y)%Z with (Z.of_N (Z.to_N y) - Z.of_N (Z.to_N (- x - 1) + 1))%Z by lia.
        eexists. run. callf Hc0. run.
      - replace (x + y)%Z with (- Z.of_N (Z.to_N (- x - 1) + Z.to_N (- y - 1) + 1) - 1)%Z by lia.
        rewrite ivl_neg. eexists. run.
    Qed.

    Hypothesis Hfn : find_def (lf_ineg L) B = Some (ft 1, [pi], eni).
    Hypothesis Hen : forall a, (a < 2 ^ 63)%N ->
      exists c, bstep_e (pr p) (cenv p) (M.set pi (num_val a) rho0) eni (ivl (- Z.of_N a)) c.
    Hypothesis Hfa : find_def (lf_iadd L) B = Some (ft 2, [ai; bi], ea).
    Hypothesis Hea : forall x y, (- 2 ^ 63 < x < 2 ^ 63)%Z -> (- 2 ^ 63 < y < 2 ^ 63)%Z ->
      (- 2 ^ 63 <= x + y < 2 ^ 63)%Z ->
      exists c, bstep_e (pr p) (cenv p) (M.set ai (ivl x) (M.set bi (ivl y) rho0)) ea (ivl (x + y)) c.
    Hypothesis Hci : M.get (lf_isub L) rho0 = Some (Vfun (M.empty _) B (lf_isub L)).
    Hypothesis Hcn : M.get (lf_ineg L) rho0 = Some (Vfun (M.empty _) B (lf_ineg L)).
    Hypothesis Hca : M.get (lf_iadd L) rho0 = Some (Vfun (M.empty _) B (lf_iadd L)).

    Ltac icase x := destruct (int_cases x ltac:(lia)) as [(?n & -> & ?) | (?n & -> & ?)]; rewrite ?ivl_of, ?ivl_neg.
    Ltac start Hi Hmk := cbn -[pop prim_int] in Hi; injection Hi as <-; unf Hmk; injection Hmk as <- _.

    Section Bodies.
      Variable (sa : var).
      Hypothesis Hlt : (lf_isub L < sa /\ lf_ineg L < sa /\ lf_iadd L < sa)%positive.

      Lemma body_add mk s e s' x y :
        int_builtin G L "Int.add" = Some (2, mk) -> mk [sa; Pos.succ sa] s = inr (e, s') -> (Pos.succ sa < s)%positive ->
        (- 2 ^ 63 < x < 2 ^ 63)%Z -> (- 2 ^ 63 < y < 2 ^ 63)%Z -> (- 2 ^ 63 < x + y < 2 ^ 63)%Z ->
        exists c, bstep_e (pr p) (cenv p) (M.set sa (ivl x) (M.set (Pos.succ sa) (ivl y) rho0)) e (ivl (x + y)) c.
      Proof.
        intros Hi Hmk Hs Rx Ry Rxy. destruct Hlt as (L1 & L2 & L3). start Hi Hmk.
        destruct (Hea x y) as (c0 & Hc0); [lia | lia | lia |]. eexists. callf Hc0. run.
      Qed.

      Lemma body_neg mk s e s' x :
        int_builtin G L "Int.neg" = Some (1, mk) -> mk [sa] s = inr (e, s') -> (sa < s)%positive ->
        (- 2 ^ 63 < x < 2 ^ 63)%Z -> (- 2 ^ 63 < - x < 2 ^ 63)%Z ->
        exists c, bstep_e (pr p) (cenv p) (M.set sa (ivl x) rho0) e (ivl (- x)) c.
      Proof.
        intros Hi Hmk Hs Rx Rn. destruct Hlt as (L1 & L2 & L3). start Hi Hmk.
        icase x.
        - destruct (Hen n) as (c0 & Hc0); [lia |]. eexists. run. callf Hc0. run.
        - replace (- (- Z.of_N n - 1))%Z with (Z.of_N (n + 1)) by lia. rewrite ivl_of. eexists. run.
      Qed.

      Lemma body_sub mk s e s' x y :
        int_builtin G L "Int.sub" = Some (2, mk) -> mk [sa; Pos.succ sa] s = inr (e, s') -> (Pos.succ sa < s)%positive ->
        (- 2 ^ 63 < x < 2 ^ 63)%Z -> (- 2 ^ 63 < y < 2 ^ 63)%Z -> (- 2 ^ 63 < x - y < 2 ^ 63)%Z ->
        exists c, bstep_e (pr p) (cenv p) (M.set sa (ivl x) (M.set (Pos.succ sa) (ivl y) rho0)) e (ivl (x - y)) c.
      Proof.
        intros Hi Hmk Hs Rx Ry Rxy. destruct Hlt as (L1 & L2 & L3). start Hi Hmk.
        icase y.
        - destruct (Hen n) as (c0 & Hc0); [lia |].
          destruct (Hea x (- Z.of_N n)) as (c1 & Hc1); [lia | lia | lia |].
          replace (x - Z.of_N n)%Z with (x + - Z.of_N n)%Z by lia.
          eexists. run. callf Hc0. callf Hc1. run.
        - destruct (Hea x (Z.of_N (n + 1))) as (c1 & Hc1); [lia | lia | lia |].
          rewrite ivl_of in Hc1.
          replace (x - (- Z.of_N n - 1))%Z with (x + Z.of_N (n + 1))%Z by lia.
          eexists. run. callf Hc1. run.
      Qed.

      Lemma body_mul mk s e s' x y :
        int_builtin G L "Int.mul" = Some (2, mk) -> mk [sa; Pos.succ sa] s = inr (e, s') -> (Pos.succ sa < s)%positive ->
        (- 2 ^ 63 < x < 2 ^ 63)%Z -> (- 2 ^ 63 < y < 2 ^ 63)%Z -> (- 2 ^ 63 < x * y < 2 ^ 63)%Z ->
        exists c, bstep_e (pr p) (cenv p) (M.set sa (ivl x) (M.set (Pos.succ sa) (ivl y) rho0)) e (ivl (x * y)) c.
      Proof.
        intros Hi Hmk Hs Rx Ry Rxy. destruct Hlt as (L1 & L2 & L3). start Hi Hmk.
        icase x; rename n into a; icase y; rename n into b.
        - assert (Hm : (a * b < 2 ^ 63)%N) by nia.
          replace (Z.of_N a * Z.of_N b)%Z with (Z.of_N (a * b)) by lia. rewrite ivl_of. eexists. run.
        - assert (Hm : (a * (b + 1) < 2 ^ 63)%N) by nia.
          destruct (Hen (a * (b + 1))) as (c0 & Hc0); [lia |].
          replace (Z.of_N a * (- Z.of_N b - 1))%Z with (- Z.of_N (a * (b + 1)))%Z by lia.
          eexists. run. callf Hc0. run.
        - assert (Hm : ((a + 1) * b < 2 ^ 63)%N) by nia.
          destruct (Hen ((a + 1) * b)) as (c0 & Hc0); [lia |].
          replace ((- Z.of_N a - 1) * Z.of_N b)%Z with (- Z.of_N ((a + 1) * b))%Z by lia.
          eexists. run. callf Hc0. run.
        - assert (Hm : ((a + 1) * (b + 1) < 2 ^ 63)%N) by nia.
          replace ((- Z.of_N a - 1) * (- Z.of_N b - 1))%Z with (Z.of_N ((a + 1) * (b + 1))) by lia.
          rewrite ivl_of. eexists. run.
      Qed.

      Lemma body_natAbs mk s e s' x :
        int_builtin G L "Int.natAbs" = Some (1, mk) -> mk [sa] s = inr (e, s') -> (sa < s)%positive ->
        (- 2 ^ 63 < x < 2 ^ 63)%Z -> (Z.abs_N x < 2 ^ 63)%N ->
        exists c, bstep_e (pr p) (cenv p) (M.set sa (ivl x) rho0) e (num_val (Z.abs_N x)) c.
      Proof.
        intros Hi Hmk Hs Rx Rn. start Hi Hmk.
        icase x.
        - replace (Z.abs_N (Z.of_N n)) with n by lia. eexists. run.
        - replace (Z.abs_N (- Z.of_N n - 1)) with (n + 1)%N by lia. eexists. run.
      Qed.

      Lemma body_toNat mk s e s' x :
        int_builtin G L "Int.toNat" = Some (1, mk) -> mk [sa] s = inr (e, s') -> (sa < s)%positive ->
        (- 2 ^ 63 < x < 2 ^ 63)%Z ->
        exists c, bstep_e (pr p) (cenv p) (M.set sa (ivl x) rho0) e (num_val (Z.to_N x)) c.
      Proof.
        intros Hi Hmk Hs Rx. start Hi Hmk.
        icase x.
        - rewrite N2Z.id. eexists. run.
        - replace (Z.to_N (- Z.of_N n - 1)) with 0%N by lia. eexists. run.
      Qed.

      Ltac bsolve := repeat match goal with
                          | |- context [Z.eqb ?a ?b] => destruct (Z.eqb_spec a b)
                          | |- context [N.eqb ?a ?b] => destruct (N.eqb_spec a b)
                          | |- context [Z.ltb ?a ?b] => destruct (Z.ltb_spec a b)
                          | |- context [N.ltb ?a ?b] => destruct (N.ltb_spec a b)
                          | |- context [Z.leb ?a ?b] => destruct (Z.leb_spec a b)
                          | |- context [N.leb ?a ?b] => destruct (N.leb_spec a b)
                          end; try reflexivity; exfalso; lia.
      Ltac icase0 x := destruct (int_cases0 x ltac:(lia)) as [(?n & -> & ?) | (?n & -> & ?)]; rewrite ?ivl_of, ?ivl_neg.

      Lemma body_decEq mk s e s' x y :
        int_builtin G L "Int.decEq" = Some (2, mk) -> mk [sa; Pos.succ sa] s = inr (e, s') -> (Pos.succ sa < s)%positive ->
        (- 2 ^ 63 <= x < 2 ^ 63)%Z -> (- 2 ^ 63 <= y < 2 ^ 63)%Z ->
        exists c, bstep_e (pr p) (cenv p) (M.set sa (ivl x) (M.set (Pos.succ sa) (ivl y) rho0)) e (vbool fT tT (Z.eqb x y)) c.
      Proof.
        intros Hi Hmk Hs Rx Ry. start Hi Hmk.
        icase0 x; rename n into a; icase0 y; rename n into b.
        - replace (Z.eqb (Z.of_N a) (Z.of_N b)) with (N.eqb a b) by bsolve. eexists. run.
        - replace (Z.eqb (Z.of_N a) (- Z.of_N b - 1)) with false by bsolve. eexists. run.
        - replace (Z.eqb (- Z.of_N a - 1) (Z.of_N b)) with false by bsolve. eexists. run.
        - replace (Z.eqb (- Z.of_N a - 1) (- Z.of_N b - 1)) with (N.eqb a b) by bsolve. eexists. run.
      Qed.

      Lemma body_decLt mk s e s' x y :
        int_builtin G L "Int.decLt" = Some (2, mk) -> mk [sa; Pos.succ sa] s = inr (e, s') -> (Pos.succ sa < s)%positive ->
        (- 2 ^ 63 <= x < 2 ^ 63)%Z -> (- 2 ^ 63 <= y < 2 ^ 63)%Z ->
        exists c, bstep_e (pr p) (cenv p) (M.set sa (ivl x) (M.set (Pos.succ sa) (ivl y) rho0)) e (vbool fT tT (Z.ltb x y)) c.
      Proof.
        intros Hi Hmk Hs Rx Ry. start Hi Hmk.
        icase0 x; rename n into a; icase0 y; rename n into b.
        - replace (Z.ltb (Z.of_N a) (Z.of_N b)) with (N.ltb a b) by bsolve. eexists. run.
        - replace (Z.ltb (Z.of_N a) (- Z.of_N b - 1)) with false by bsolve. eexists. run.
        - replace (Z.ltb (- Z.of_N a - 1) (Z.of_N b)) with true by bsolve. eexists. run.
        - replace (Z.ltb (- Z.of_N a - 1) (- Z.of_N b - 1)) with (N.ltb b a) by bsolve. eexists. run.
      Qed.

      Lemma body_decLe mk s e s' x y :
        int_builtin G L "Int.decLe" = Some (2, mk) -> mk [sa; Pos.succ sa] s = inr (e, s') -> (Pos.succ sa < s)%positive ->
        (- 2 ^ 63 <= x < 2 ^ 63)%Z -> (- 2 ^ 63 <= y < 2 ^ 63)%Z ->
        exists c, bstep_e (pr p) (cenv p) (M.set sa (ivl x) (M.set (Pos.succ sa) (ivl y) rho0)) e (vbool fT tT (Z.leb x y)) c.
      Proof.
        intros Hi Hmk Hs Rx Ry. start Hi Hmk.
        icase0 x; rename n into a; icase0 y; rename n into b.
        - replace (Z.leb (Z.of_N a) (Z.of_N b)) with (N.leb a b) by bsolve. eexists. run.
        - replace (Z.leb (Z.of_N a) (- Z.of_N b - 1)) with false by bsolve. eexists. run.
        - replace (Z.leb (- Z.of_N a - 1) (Z.of_N b)) with true by bsolve. eexists. run.
        - replace (Z.leb (- Z.of_N a - 1) (- Z.of_N b - 1)) with (N.leb b a) by bsolve. eexists. run.
      Qed.

      Lemma body_ediv mk s e s' x y :
        int_builtin G L "Int.ediv" = Some (2, mk) -> mk [sa; Pos.succ sa] s = inr (e, s') -> (Pos.succ sa < s)%positive ->
        (- 2 ^ 63 < x < 2 ^ 63)%Z -> (- 2 ^ 63 < y < 2 ^ 63)%Z -> (- 2 ^ 63 < zediv x y < 2 ^ 63)%Z ->
        exists c, bstep_e (pr p) (cenv p) (M.set sa (ivl x) (M.set (Pos.succ sa) (ivl y) rho0)) e (ivl (zediv x y)) c.
      Proof.
        intros Hi Hmk Hs Rx Ry Rq. destruct Hlt as (L1 & L2 & L3). start Hi Hmk.
        icase x; rename n into a; icase y; rename n into b.
        - replace (zediv (Z.of_N a) (Z.of_N b)) with (Z.of_N (a / b)).
          + rewrite ivl_of. eexists. run.
          + destruct (N.eqb_spec b 0) as [-> | Hb].
            * rewrite N.div_0_r. reflexivity.
            * rewrite zediv_pos by lia. apply N2Z.inj_div.
        - assert (Hq : (a / (b + 1) < 2 ^ 63)%N) by (pose proof (ndiv_le a (b + 1)); lia).
          destruct (Hen (a / (b + 1))) as (c0 & Hc0); [exact Hq |].
          replace (zediv (Z.of_N a) (- Z.of_N b - 1)) with (- Z.of_N (a / (b + 1)))%Z.
          + eexists. run. callf Hc0. run.
          + rewrite zediv_neg by lia. rewrite N2Z.inj_div. f_equal. f_equal. lia.
        - destruct (N.eqb b 0) eqn:Eb; pose proof Eb as Eb'.
          + apply N.eqb_eq in Eb'. subst b.
            replace (zediv (- Z.of_N a - 1) (Z.of_N 0)) with (Z.of_N 0) by reflexivity.
            rewrite ivl_of. eexists. run.
          + apply N.eqb_neq in Eb'.
            replace (zediv (- Z.of_N a - 1) (Z.of_N b)) with (- Z.of_N (a / b) - 1)%Z.
            * rewrite ivl_neg. eexists. run.
            * rewrite zediv_pos by lia. rewrite zdiv_negsucc by lia. rewrite N2Z.inj_div. reflexivity.
        - assert (Hq : (a / (b + 1) < 2 ^ 63 - 1)%N) by (pose proof (ndiv_le a (b + 1)); lia).
          replace (zediv (- Z.of_N a - 1) (- Z.of_N b - 1)) with (Z.of_N (a / (b + 1) + 1)).
          + rewrite ivl_of. eexists. run.
          + rewrite zediv_neg by lia. replace (- (- Z.of_N b - 1))%Z with (Z.of_N b + 1)%Z by lia.
            rewrite zdiv_negsucc by lia. rewrite N2Z.inj_add, N2Z.inj_div. cbn. f_equal. lia.
      Qed.

      Lemma body_emod mk s e s' x y :
        int_builtin G L "Int.emod" = Some (2, mk) -> mk [sa; Pos.succ sa] s = inr (e, s') -> (Pos.succ sa < s)%positive ->
        (- 2 ^ 63 < x < 2 ^ 63)%Z -> (- 2 ^ 63 < y < 2 ^ 63)%Z -> (- 2 ^ 63 < zemod x y < 2 ^ 63)%Z ->
        exists c, bstep_e (pr p) (cenv p) (M.set sa (ivl x) (M.set (Pos.succ sa) (ivl y) rho0)) e (ivl (zemod x y)) c.
      Proof.
        intros Hi Hmk Hs Rx Ry Rq. destruct Hlt as (L1 & L2 & L3). start Hi Hmk.
        icase y; rename n into b; icase x; rename n into a.
        - replace (zemod (Z.of_N a) (Z.of_N b)) with (Z.of_N (a mod b)).
          + rewrite ivl_of. eexists. run.
          + destruct (N.eqb_spec b 0) as [-> | Hb].
            * rewrite N.mod_0_r. reflexivity.
            * rewrite zemod_nz by lia. rewrite Z.abs_eq by lia. apply N2Z.inj_mod.
        - assert (Hr : (a mod b < 2 ^ 63)%N) by (apply (N.le_lt_trans _ a); [apply N.Div0.mod_le | lia]).
          destruct (N.eqb_spec b 0) as [-> | Hb].
          + pose proof (N.mod_0_r a) as Hm0.
            destruct (Hei 0 (a mod 0 + 1)) as (c0 & Hc0); [lia | lia |].
            replace (zemod (- Z.of_N a - 1) (Z.of_N 0)) with (Z.of_N 0 - Z.of_N (a mod 0 + 1))%Z
              by (rewrite N.mod_0_r; cbn; lia).
            eexists. run. callf Hc0. run.
          + assert (Hr' : (a mod b < b)%N) by (apply N.mod_lt; exact Hb).
            destruct (Hei b (a mod b + 1)) as (c0 & Hc0); [lia | lia |].
            replace (zemod (- Z.of_N a - 1) (Z.of_N b)) with (Z.of_N b - Z.of_N (a mod b + 1))%Z.
            * eexists. run. callf Hc0. run.
            * rewrite zemod_nz by lia. rewrite Z.abs_eq by lia. rewrite zmod_negsucc by lia.
              rewrite N2Z.inj_add, N2Z.inj_mod. lia.
        - replace (zemod (Z.of_N a) (- Z.of_N b - 1)) with (Z.of_N (a mod (b + 1))).
          + rewrite ivl_of. eexists. run.
          + rewrite zemod_nz by lia. rewrite Z.abs_neq by lia.
            replace (- (- Z.of_N b - 1))%Z with (Z.of_N (b + 1)) by lia. apply N2Z.inj_mod.
        - assert (Hr' : (a mod (b + 1) < b + 1)%N) by (apply N.mod_lt; lia).
          destruct (Hei (b + 1) (a mod (b + 1) + 1)) as (c0 & Hc0); [lia | lia |].
          replace (zemod (- Z.of_N a - 1) (- Z.of_N b - 1)) with (Z.of_N (b + 1) - Z.of_N (a mod (b + 1) + 1))%Z.
          + eexists. run. callf Hc0. run.
          + rewrite zemod_nz by lia. rewrite Z.abs_neq by lia.
            replace (- (- Z.of_N b - 1))%Z with (Z.of_N b + 1)%Z by lia.
            rewrite zmod_negsucc by lia. rewrite !N2Z.inj_add, N2Z.inj_mod. cbn. lia.
      Qed.

      Lemma body_ofNat mk s e s' n :
        int_builtin G L "Int.ofNat" = Some (1, mk) -> mk [sa] s = inr (e, s') -> (sa < s)%positive ->
        exists c, bstep_e (pr p) (cenv p) (M.set sa (num_val n) rho0) e (ivl (Z.of_N n)) c.
      Proof. intros Hi Hmk Hs. start Hi Hmk. rewrite ivl_of. eexists. run. Qed.

      Lemma body_negSucc mk s e s' n :
        int_builtin G L "Int.negSucc" = Some (1, mk) -> mk [sa] s = inr (e, s') -> (sa < s)%positive ->
        exists c, bstep_e (pr p) (cenv p) (M.set sa (num_val n) rho0) e (ivl (- Z.of_N n - 1)) c.
      Proof. intros Hi Hmk Hs. start Hi Hmk. rewrite ivl_neg. eexists. run. Qed.
    End Bodies.
  End Block.
End Ints.
