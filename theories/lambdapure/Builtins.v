(** * Builtins: a fuel-free specification, and the binary [Nat] builtins

    [H_builtins] (of [Correct.v]) is implied by [builtin_spec] for every
    builtin: a statement on the λANF function of one builtin, without fuel
    and without the induction hypothesis [Sim] ([H_builtins_of_spec]).

    [builtin_spec] is proved, for every program, for the binary [Nat]
    builtins implemented by one primitive operation ([Nat.add], [Nat.mul],
    [Nat.div], [Nat.mod], [Nat.beq]/[Nat.decEq], [Nat.blt]/[Nat.decLt],
    [Nat.ble]/[Nat.decLe]) and for [Nat.sub], from the shape of the body of
    their function in the block (the output of [binop] and [nat_sub] of
    [ToANF.v]). That the translation produces these bodies is a fact about
    the translation, as [tr_facts]. *)

From Stdlib Require Import List NArith ZArith Bool Lia.
From Stdlib Require Import Uint63.
From MetaRocq.Utils Require Import bytestring.
From CertiRocq.Common Require Import exceptionMonad.
From CertiRocq.LambdaANF Require Import term eval term_util.
From Peregrine.lambdapure Require Import Syntax Eval ToANF CEval Correct.

Import ListNotations.
Local Open Scope bs_scope.

(** ** 63-bit arithmetic on numbers below [2^63] *)

Lemma N63 : (2 ^ 63 = 9223372036854775808)%N.
Proof. reflexivity. Qed.

Lemma wB63 : Uint63Axioms.wB = 9223372036854775808%Z.
Proof. reflexivity. Qed.

Lemma of_N_spec (x : N) : (x < 2 ^ 63)%N -> to_Z (of_Z (Z.of_N x)) = Z.of_N x.
Proof. intros H. rewrite of_Z_spec, wB63. rewrite N63 in H. apply Z.mod_small. lia. Qed.

Lemma of_Z_add x y : (x + y < 2 ^ 63)%N ->
  PrimInt63.add (of_Z (Z.of_N x)) (of_Z (Z.of_N y)) = of_Z (Z.of_N (x + y)).
Proof.
  intros H. apply to_Z_inj. rewrite Uint63Axioms.add_spec, !of_N_spec by (rewrite N63 in *; lia).
  rewrite wB63. rewrite N63 in H. rewrite N2Z.inj_add. apply Z.mod_small. lia.
Qed.

Lemma of_Z_sub x y : (x < 2 ^ 63)%N -> (y <= x)%N ->
  PrimInt63.sub (of_Z (Z.of_N x)) (of_Z (Z.of_N y)) = of_Z (Z.of_N (x - y)).
Proof.
  intros H Hle. apply to_Z_inj. rewrite Uint63Axioms.sub_spec, !of_N_spec by (rewrite N63 in *; lia).
  rewrite wB63. rewrite N63 in H. rewrite N2Z.inj_sub by exact Hle. apply Z.mod_small. lia.
Qed.

Lemma of_Z_mul x y : (x < 2 ^ 63)%N -> (y < 2 ^ 63)%N -> (x * y < 2 ^ 63)%N ->
  PrimInt63.mul (of_Z (Z.of_N x)) (of_Z (Z.of_N y)) = of_Z (Z.of_N (x * y)).
Proof.
  intros Hx Hy H. apply to_Z_inj. rewrite Uint63Axioms.mul_spec, !of_N_spec by assumption.
  rewrite wB63. rewrite N63 in H. rewrite N2Z.inj_mul. apply Z.mod_small. lia.
Qed.

Lemma of_Z_div x y : (x < 2 ^ 63)%N -> (y < 2 ^ 63)%N -> (x / y < 2 ^ 63)%N ->
  PrimInt63.div (of_Z (Z.of_N x)) (of_Z (Z.of_N y)) = of_Z (Z.of_N (x / y)).
Proof.
  intros Hx Hy H. apply to_Z_inj. rewrite Uint63Axioms.div_spec, !of_N_spec by assumption.
  rewrite N2Z.inj_div. reflexivity.
Qed.

Lemma of_Z_mod x y : (x < 2 ^ 63)%N -> (y < 2 ^ 63)%N -> (N.modulo x y < 2 ^ 63)%N ->
  PrimInt63.mod (of_Z (Z.of_N x)) (of_Z (Z.of_N y)) = of_Z (Z.of_N (N.modulo x y)).
Proof.
  intros Hx Hy H. apply to_Z_inj. rewrite Uint63Axioms.mod_spec, !of_N_spec by assumption.
  rewrite N2Z.inj_mod. reflexivity.
Qed.

Lemma of_Z_eqb x y : (x < 2 ^ 63)%N -> (y < 2 ^ 63)%N ->
  PrimInt63.eqb (of_Z (Z.of_N x)) (of_Z (Z.of_N y)) = N.eqb x y.
Proof.
  intros Hx Hy. destruct (N.eqb x y) eqn:E.
  - apply N.eqb_eq in E. subst. apply eqb_spec. reflexivity.
  - apply Bool.not_true_iff_false. rewrite eqb_spec. intros He.
    apply (f_equal to_Z) in He. rewrite !of_N_spec in He by assumption.
    apply N.eqb_neq in E. lia.
Qed.

Lemma of_Z_leb x y : (x < 2 ^ 63)%N -> (y < 2 ^ 63)%N ->
  PrimInt63.leb (of_Z (Z.of_N x)) (of_Z (Z.of_N y)) = N.leb x y.
Proof.
  intros Hx Hy. destruct (N.leb x y) eqn:E.
  - apply leb_spec. rewrite !of_N_spec by assumption. apply N.leb_le in E. lia.
  - apply Bool.not_true_iff_false. rewrite leb_spec. rewrite !of_N_spec by assumption.
    apply N.leb_gt in E. lia.
Qed.

Lemma of_Z_ltb x y : (x < 2 ^ 63)%N -> (y < 2 ^ 63)%N ->
  PrimInt63.ltb (of_Z (Z.of_N x)) (of_Z (Z.of_N y)) = N.ltb x y.
Proof.
  intros Hx Hy. destruct (N.ltb x y) eqn:E.
  - apply ltb_spec. rewrite !of_N_spec by assumption. apply N.ltb_lt in E. lia.
  - apply Bool.not_true_iff_false. rewrite ltb_spec. rewrite !of_N_spec by assumption.
    apply N.ltb_ge in E. lia.
Qed.

Lemma of_Z_land x y : (x < 2 ^ 63)%N -> (y < 2 ^ 63)%N -> (N.land x y < 2 ^ 63)%N ->
  PrimInt63.land (of_Z (Z.of_N x)) (of_Z (Z.of_N y)) = of_Z (Z.of_N (N.land x y)).
Proof.
  intros Hx Hy H. apply to_Z_inj. rewrite land_spec', !of_N_spec by assumption.
  symmetry. apply N2Z.inj_land.
Qed.

Lemma of_Z_lor x y : (x < 2 ^ 63)%N -> (y < 2 ^ 63)%N -> (N.lor x y < 2 ^ 63)%N ->
  PrimInt63.lor (of_Z (Z.of_N x)) (of_Z (Z.of_N y)) = of_Z (Z.of_N (N.lor x y)).
Proof.
  intros Hx Hy H. apply to_Z_inj. rewrite lor_spec', !of_N_spec by assumption.
  symmetry. apply N2Z.inj_lor.
Qed.

Lemma of_Z_lxor x y : (x < 2 ^ 63)%N -> (y < 2 ^ 63)%N -> (N.lxor x y < 2 ^ 63)%N ->
  PrimInt63.lxor (of_Z (Z.of_N x)) (of_Z (Z.of_N y)) = of_Z (Z.of_N (N.lxor x y)).
Proof.
  intros Hx Hy H. apply to_Z_inj. rewrite lxor_spec', !of_N_spec by assumption.
  symmetry. apply N2Z.inj_lxor.
Qed.

Lemma of_Z_lsl x y : (x < 2 ^ 63)%N -> (y < 2 ^ 63)%N -> (N.shiftl x y < 2 ^ 63)%N ->
  PrimInt63.lsl (of_Z (Z.of_N x)) (of_Z (Z.of_N y)) = of_Z (Z.of_N (N.shiftl x y)).
Proof.
  intros Hx Hy H. apply to_Z_inj. rewrite Uint63Axioms.lsl_spec, !of_N_spec by assumption.
  rewrite N2Z.inj_shiftl, Z.shiftl_mul_pow2 by lia. apply Z.mod_small. split.
  - apply Z.mul_nonneg_nonneg; [lia | apply Z.pow_nonneg; lia].
  - rewrite wB63. apply N2Z.inj_lt in H. rewrite N2Z.inj_shiftl, Z.shiftl_mul_pow2 in H by lia.
    rewrite N63 in H. exact H.
Qed.

Lemma of_Z_lsr x y : (x < 2 ^ 63)%N -> (y < 2 ^ 63)%N -> (N.shiftr x y < 2 ^ 63)%N ->
  PrimInt63.lsr (of_Z (Z.of_N x)) (of_Z (Z.of_N y)) = of_Z (Z.of_N (N.shiftr x y)).
Proof.
  intros Hx Hy H. apply to_Z_inj. rewrite Uint63Axioms.lsr_spec, !of_N_spec by assumption.
  rewrite N2Z.inj_shiftr, Z.shiftr_div_pow2 by lia. reflexivity.
Qed.

(** ** Facts on values and on the checked interpreter *)

(** [Nat.sub] by the primitive operations of [inline_ctx] ([nsub63]). *)
Lemma nsub63_spec x y : (x < 2 ^ 63)%N -> (y < 2 ^ 63)%N ->
  nsub63 (of_Z (Z.of_N x)) (of_Z (Z.of_N y)) = of_Z (Z.of_N (x - y)).
Proof.
  intros Hx Hy. apply to_Z_inj. unfold nsub63. cbv zeta.
  rewrite (of_N_spec (x - y)) by (rewrite N63 in *; lia).
  repeat first [rewrite Uint63Axioms.mul_spec | rewrite Uint63Axioms.sub_spec
               | rewrite Uint63Axioms.lsr_spec | rewrite Uint63Axioms.mod_spec].
  rewrite !of_N_spec by assumption.
  rewrite !of_Z_spec, wB63.
  rewrite N63 in Hx, Hy.
  set (W := 9223372036854775808%Z).
  change (1 mod W)%Z with 1%Z. change (2 mod W)%Z with 2%Z. change (62 mod W)%Z with 62%Z.
  change (2 ^ 62)%Z with 4611686018427387904%Z. change (2 ^ 1)%Z with 2%Z.
  rewrite N2Z.inj_sub_max.
  set (X := Z.of_N x) in *. set (Y := Z.of_N y) in *.
  assert (HX : (0 <= X < W)%Z) by (unfold X, W; lia).
  assert (HY : (0 <= Y < W)%Z) by (unfold Y, W; lia).
  clearbody X Y. clear Hx Hy.
  pose proof (Z.div_mod X 2 ltac:(lia)) as DX. pose proof (Z.mod_pos_bound X 2 ltac:(lia)) as MX.
  pose proof (Z.div_mod Y 2 ltac:(lia)) as DY. pose proof (Z.mod_pos_bound Y 2 ltac:(lia)) as MY.
  set (ha := (X / 2)%Z) in *. set (hb := (Y / 2)%Z) in *.
  set (a0 := (X mod 2)%Z) in *. set (b0 := (Y mod 2)%Z) in *.
  clearbody ha hb a0 b0.
  assert (Hc : ((b0 * ((1 - a0) mod W)) mod W = b0 * (1 - a0) /\ (b0 * (1 - a0) = 0 \/ b0 * (1 - a0) = 1))%Z).
  { assert (a0 = 0 \/ a0 = 1)%Z as [-> | ->] by lia; assert (b0 = 0 \/ b0 = 1)%Z as [-> | ->] by lia;
      unfold W; split; first [reflexivity | lia]. }
  destruct Hc as [-> Hc01].
  rewrite Zminus_mod_idemp_l.
  set (T := (ha - hb - b0 * (1 - a0))%Z).
  assert (HT : (-4611686018427387904 <= T < 4611686018427387904)%Z) by (unfold T, W in *; lia).
  assert (Hsign : (T < 0 <-> X < Y)%Z) by (unfold T; destruct Hc01 as [E | E]; rewrite E in *; nia).
  destruct (Z.ltb_spec X Y) as [Hlt | Hge].
  - assert (Ht : (T mod W = T + W)%Z).
    { rewrite <- (Z.mod_add T 1 W) by (unfold W; lia). apply Z.mod_small. unfold W in *; lia. }
    rewrite Ht.
    assert (Hd : ((T + W) / 4611686018427387904 = 1)%Z).
    { symmetry; apply (Z.div_unique _ _ _ (T + W - 4611686018427387904)); unfold W in *; lia. }
    rewrite Hd. change ((1 - 1) mod W)%Z with 0%Z. rewrite Z.mul_0_r. rewrite Z.mod_0_l by (unfold W; lia).
    lia.
  - assert (Ht : (T mod W = T)%Z) by (apply Z.mod_small; unfold W in *; lia).
    rewrite Ht. rewrite (Z.div_small T) by lia. change ((1 - 0) mod W)%Z with 1%Z.
    rewrite Z.mul_1_r. rewrite Z.mod_mod by (unfold W; lia).
    rewrite Z.mod_small by lia. lia.
Qed.

Lemma V_KNum_inv cdx G B x w : V cdx G B (KNum x) w -> w = num_val x /\ small x = true.
Proof. intros H. inversion H; subst. auto. Qed.

Lemma Forall2_2 {A C} (R : A -> C -> Prop) a b c d : Forall2 R [a; b] [c; d] -> R a c /\ R b d.
Proof.
  intros H. inversion H; subst.
  match goal with H' : Forall2 _ _ _ |- _ => inversion H'; subst end. auto.
Qed.

(** A [Nat] builtin of two arguments, in the checked interpreter. *)
Lemma kprim_nat2 f F g a b r :
  impurePrims f = Some (nat2 F) -> kprim f = Some (2, g) -> g [a; b] = Some r ->
  exists x y, a = KNum x /\ b = KNum y /\ CEval.small x = true /\ CEval.small y = true /\
    (if bool_builtin f then
       match F x y with INum m => if N.ltb m 2 then Some (KEnum "Bool" m) else None | _ => None end
     else rekind (F x y)) = Some r.
Proof.
  intros Himp Hk Hg. unfold kprim in Hk. rewrite Himp in Hk.
  pose proof (f_equal (fun o : option (nat * (list kval -> option kval)) =>
                         match o with Some q => snd q | None => fun _ => None end) Hk) as Hg2.
  cbv beta iota delta [snd] in Hg2. subst g.
  cbv beta in Hg.
  destruct (kguard _ _ _); [| discriminate Hg].
  destruct (forallb plain_data [a; b]) eqn:Hpd; [| discriminate Hg].
  destruct a as [| x | ia xa | | | |]; cbn [map erase] in Hg; try discriminate Hg;
  destruct b as [| y | ib yb | | | |]; cbn [map erase] in Hg; try discriminate Hg;
  cbn [forallb plain_data] in Hpd; try discriminate Hpd;
  try (rewrite ?andb_false_r in Hpd; discriminate Hpd).
  apply andb_prop in Hpd as [Hx Hy]. apply andb_prop in Hy as [Hy _].
  exists x, y. split; [reflexivity |]. split; [reflexivity |]. split; [exact Hx |]. split; [exact Hy |].
  destruct (F x y); try exact Hg; destruct (bool_builtin f); try exact Hg; discriminate Hg.
Qed.

(** The call of a builtin. (For an abstract program, so that the kernel does
    not evaluate [ip_decl] on a concrete program.) *)
Lemma ccall_builtin q cdq n f vs r :
  ip_decl (CEval.P q) f = None -> ccall q cdq (S n) f vs = Ok r ->
  exists g, kprim f = Some (length vs, g) /\ g vs = Some r.
Proof.
  intros Hn H. cbn [ccall] in H. rewrite Hn in H.
  destruct (kprim f) as [[ar g] |]; [| discriminate H].
  destruct (Nat.eqb ar (length vs)) eqn:E; [| discriminate H].
  apply Nat.eqb_eq in E. subst ar. unfold of_option in H.
  destruct (g vs) eqn:Eg; [injection H as <-; eauto | discriminate H].
Qed.

Ltac getset := repeat (rewrite M.gss || rewrite M.gso by congruence).

(** ** The specification of one builtin *)

Section Spec.
  Variables (p : program) (G : genv) (B : fundefs).

  (** The function of the builtin [f] in the block computes [f] on related
      arguments. *)
  Definition builtin_spec (f : string) : Prop :=
    forall fv ar w vs ws r g,
      lookup (g_globals G) f = Some (GFun fv ar w) ->
      kprim f = Some (ar, g) ->
      Forall2 (V (cd p) G B) vs ws -> length vs = ar -> g vs = Some r ->
      exists xs body rho'' r' k,
        find_def fv B = Some (ft ar, xs, body) /\
        set_lists xs ws (def_funs B B (M.empty _) (M.empty _)) = Some rho'' /\
        bstep_e (pr p) (cenv p) rho'' body r' k /\ V (cd p) G B r r'.

  (** The primitive operation [o] in the primitive environment of [p]. *)
  Lemma pr_get o :
    (forall fT tT, M.get (pop o) (lp_prims fT tT) = Some (prim_impl fT tT o)) ->
    M.get (pop o) (pr p) =
      Some (prim_impl (fst (cd_bool_tags (cd p))) (snd (cd_bool_tags (cd p))) o).
  Proof.
    intros H. unfold pr, prims_of. destruct (cd_bool_tags (cd p)) as [fT tT]. apply H.
  Qed.

  (** A binary [Nat] builtin with a number result, implemented by one
      primitive operation ([binop] of [ToANF.v]). *)
  Lemma spec_nat_arith f o (opN : N -> N -> N) (op63 : PrimInt63.int -> PrimInt63.int -> PrimInt63.int)
        fv w x y r0 :
    impurePrims f = Some (nat2 (fun a b => INum (opN a b))) ->
    bool_builtin f = false ->
    (forall fT tT, M.get (pop o) (lp_prims fT tT) = Some (prim_impl fT tT o)) ->
    (forall fT tT, prim_impl fT tT o = prim_bin (fun a b => vint (op63 a b))) ->
    (forall a b, (a < 2 ^ 63)%N -> (b < 2 ^ 63)%N -> (opN a b < 2 ^ 63)%N ->
       op63 (of_Z (Z.of_N a)) (of_Z (Z.of_N b)) = of_Z (Z.of_N (opN a b))) ->
    lookup (g_globals G) f = Some (GFun fv 2 w) ->
    find_def fv B = Some (ft 2, [x; y], Eprim r0 (pop o) [x; y] (Ehalt r0)) ->
    x <> y ->
    builtin_spec f.
  Proof.
    intros Himp Hbb Hget Himpl Hop Hglob Hfd Hxy fv' ar w' vs ws r g Hg Hk HF Hl Hgv.
    rewrite Hglob in Hg. injection Hg as <- <- <-.
    destruct vs as [| a [| b [|]]]; try (simpl in Hl; discriminate Hl).
    destruct ws as [| wa [| wb [|]]]; try (apply Forall2_length' in HF; discriminate HF).
    apply Forall2_2 in HF as [Ha Hb].
    destruct (kprim_nat2 _ _ _ _ _ _ Himp Hk Hgv) as (xa & ya & -> & -> & Hxa & Hya & Hr).
    rewrite Hbb in Hr.
    change ((if N.ltb (opN xa ya) (2 ^ 63) then Some (KNum (opN xa ya)) else None) = Some r) in Hr.
    destruct (N.ltb (opN xa ya) (2 ^ 63)) eqn:Es; [| discriminate Hr].
    injection Hr as <-.
    apply V_KNum_inv in Ha as [-> _]. apply V_KNum_inv in Hb as [-> _].
    unfold CEval.small in Hxa, Hya. apply N.ltb_lt in Hxa, Hya.
    exists [x; y], (Eprim r0 (pop o) [x; y] (Ehalt r0)).
    eexists. exists (num_val (opN xa ya)). eexists.
    split; [exact Hfd |]. split; [reflexivity |]. split.
    - eapply BStep_prim; [| apply (pr_get o Hget) | | reflexivity | apply BStep_halt; apply M.gss].
      + cbn [get_list]. getset. reflexivity.
      + rewrite Himpl. unfold num_val, prim_int. cbn.
        rewrite Hop by (try assumption; apply N.ltb_lt; exact Es). reflexivity.
    - apply V_num. exact Es.
  Qed.

  (** The tags of [Bool]: [cd_bool_tags] reads them from the [inductives]. *)
  Definition bool_ok (fT tT : ctor_tag) : Prop :=
    exists tags, lookup (cd_inds (cd p)) "Bool" = Some tags /\
                 lookupN tags 0 = Some fT /\ lookupN tags 1 = Some tT.

  Lemma bool_ok_tags fT tT : bool_ok fT tT -> cd_bool_tags (cd p) = (fT, tT).
  Proof.
    intros (tags & Hl & H0 & H1). unfold cd_bool_tags. rewrite Hl, H0, H1. reflexivity.
  Qed.

  (** A binary [Nat] comparison, implemented by one primitive comparison. *)
  Lemma spec_nat_cmp f o (cmpN : N -> N -> bool) (cmp63 : PrimInt63.int -> PrimInt63.int -> bool)
        fT tT fv w x y r0 :
    impurePrims f = Some (nat2 (fun a b => boolI (cmpN a b))) ->
    bool_builtin f = true ->
    bool_ok fT tT ->
    (forall fT tT, M.get (pop o) (lp_prims fT tT) = Some (prim_impl fT tT o)) ->
    (forall fT tT, prim_impl fT tT o = prim_bin (fun a b => vbool fT tT (cmp63 a b))) ->
    (forall a b, (a < 2 ^ 63)%N -> (b < 2 ^ 63)%N ->
       cmp63 (of_Z (Z.of_N a)) (of_Z (Z.of_N b)) = cmpN a b) ->
    lookup (g_globals G) f = Some (GFun fv 2 w) ->
    find_def fv B = Some (ft 2, [x; y], Eprim r0 (pop o) [x; y] (Ehalt r0)) ->
    x <> y ->
    builtin_spec f.
  Proof.
    intros Himp Hbb Hbool Hget Himpl Hop Hglob Hfd Hxy fv' ar w' vs ws r g Hg Hk HF Hl Hgv.
    rewrite Hglob in Hg. injection Hg as <- <- <-.
    destruct vs as [| a [| b [|]]]; try (simpl in Hl; discriminate Hl).
    destruct ws as [| wa [| wb [|]]]; try (apply Forall2_length' in HF; discriminate HF).
    apply Forall2_2 in HF as [Ha Hb].
    destruct (kprim_nat2 _ _ _ _ _ _ Himp Hk Hgv) as (xa & ya & -> & -> & Hxa & Hya & Hr).
    rewrite Hbb in Hr.
    change ((if N.ltb (if cmpN xa ya then 1 else 0)%N 2
             then Some (KEnum "Bool" (if cmpN xa ya then 1 else 0)%N) else None) = Some r) in Hr.
    apply V_KNum_inv in Ha as [-> _]. apply V_KNum_inv in Hb as [-> _].
    unfold CEval.small in Hxa, Hya. apply N.ltb_lt in Hxa, Hya.
    pose proof (bool_ok_tags _ _ Hbool) as Htags.
    destruct Hbool as (tags & Hlk & H0 & H1).
    exists [x; y], (Eprim r0 (pop o) [x; y] (Ehalt r0)).
    eexists. exists (vbool fT tT (cmpN xa ya)). eexists.
    split; [exact Hfd |]. split; [reflexivity |]. split.
    - eapply BStep_prim; [| apply (pr_get o Hget) | | reflexivity | apply BStep_halt; apply M.gss].
      + cbn [get_list]. getset. reflexivity.
      + rewrite Htags. cbn [fst snd]. rewrite Himpl. unfold num_val, prim_int. cbn.
        rewrite Hop by assumption. reflexivity.
    - unfold vbool. destruct (cmpN xa ya); injection Hr as <-.
      + eapply V_enum; [exact Hlk | exact H1].
      + eapply V_enum; [exact Hlk | exact H0].
  Qed.
End Spec.

(** ** The binary [Nat] builtins *)

Section NatBuiltins.
  Variables (p : program) (G : genv) (B : fundefs).

  Lemma spec_Nat_add fv w x y r0 :
    lookup (g_globals G) "Nat.add" = Some (GFun fv 2 w) ->
    find_def fv B = Some (ft 2, [x; y], Eprim r0 (pop "add") [x; y] (Ehalt r0)) -> x <> y ->
    builtin_spec p G B "Nat.add".
  Proof.
    intros. eapply spec_nat_arith with (o := "add") (op63 := PrimInt63.add) (opN := N.add);
      [reflexivity | reflexivity | reflexivity | reflexivity | | eassumption | eassumption | assumption].
    intros a b _ _ Hs. apply of_Z_add. exact Hs.
  Qed.

  Lemma spec_Nat_mul fv w x y r0 :
    lookup (g_globals G) "Nat.mul" = Some (GFun fv 2 w) ->
    find_def fv B = Some (ft 2, [x; y], Eprim r0 (pop "mul") [x; y] (Ehalt r0)) -> x <> y ->
    builtin_spec p G B "Nat.mul".
  Proof.
    intros. eapply spec_nat_arith with (o := "mul") (op63 := PrimInt63.mul) (opN := N.mul);
      [reflexivity | reflexivity | reflexivity | reflexivity | | eassumption | eassumption | assumption].
    intros a b Ha Hb Hs. apply of_Z_mul; assumption.
  Qed.

  Lemma spec_Nat_div fv w x y r0 :
    lookup (g_globals G) "Nat.div" = Some (GFun fv 2 w) ->
    find_def fv B = Some (ft 2, [x; y], Eprim r0 (pop "div") [x; y] (Ehalt r0)) -> x <> y ->
    builtin_spec p G B "Nat.div".
  Proof.
    intros. eapply spec_nat_arith with (o := "div") (op63 := PrimInt63.div) (opN := N.div);
      [reflexivity | reflexivity | reflexivity | reflexivity | | eassumption | eassumption | assumption].
    intros a b Ha Hb Hs. apply of_Z_div; assumption.
  Qed.

  Lemma spec_Nat_mod fv w x y r0 :
    lookup (g_globals G) "Nat.mod" = Some (GFun fv 2 w) ->
    find_def fv B = Some (ft 2, [x; y], Eprim r0 (pop "mod") [x; y] (Ehalt r0)) -> x <> y ->
    builtin_spec p G B "Nat.mod".
  Proof.
    intros. eapply spec_nat_arith with (o := "mod") (op63 := PrimInt63.mod) (opN := N.modulo);
      [reflexivity | reflexivity | reflexivity | reflexivity | | eassumption | eassumption | assumption].
    intros a b Ha Hb Hs. apply of_Z_mod; assumption.
  Qed.

  Lemma spec_Nat_eq f fT tT fv w x y r0 :
    f = "Nat.beq" \/ f = "Nat.decEq" -> bool_ok p fT tT ->
    lookup (g_globals G) f = Some (GFun fv 2 w) ->
    find_def fv B = Some (ft 2, [x; y], Eprim r0 (pop "eqb") [x; y] (Ehalt r0)) -> x <> y ->
    builtin_spec p G B f.
  Proof.
    intros Hf. intros.
    eapply spec_nat_cmp with (o := "eqb") (cmp63 := PrimInt63.eqb) (cmpN := N.eqb);
      [| | eassumption | reflexivity | reflexivity | | eassumption | eassumption | assumption].
    - destruct Hf as [-> | ->]; reflexivity.
    - destruct Hf as [-> | ->]; reflexivity.
    - intros a b Ha Hb. apply of_Z_eqb; assumption.
  Qed.

  Lemma spec_Nat_le f fT tT fv w x y r0 :
    f = "Nat.ble" \/ f = "Nat.decLe" -> bool_ok p fT tT ->
    lookup (g_globals G) f = Some (GFun fv 2 w) ->
    find_def fv B = Some (ft 2, [x; y], Eprim r0 (pop "leb") [x; y] (Ehalt r0)) -> x <> y ->
    builtin_spec p G B f.
  Proof.
    intros Hf. intros.
    eapply spec_nat_cmp with (o := "leb") (cmp63 := PrimInt63.leb) (cmpN := N.leb);
      [| | eassumption | reflexivity | reflexivity | | eassumption | eassumption | assumption].
    - destruct Hf as [-> | ->]; reflexivity.
    - destruct Hf as [-> | ->]; reflexivity.
    - intros a b Ha Hb. apply of_Z_leb; assumption.
  Qed.

  Lemma spec_Nat_lt f fT tT fv w x y r0 :
    f = "Nat.blt" \/ f = "Nat.decLt" -> bool_ok p fT tT ->
    lookup (g_globals G) f = Some (GFun fv 2 w) ->
    find_def fv B = Some (ft 2, [x; y], Eprim r0 (pop "ltb") [x; y] (Ehalt r0)) -> x <> y ->
    builtin_spec p G B f.
  Proof.
    intros Hf. intros.
    eapply spec_nat_cmp with (o := "ltb") (cmp63 := PrimInt63.ltb) (cmpN := N.ltb);
      [| | eassumption | reflexivity | reflexivity | | eassumption | eassumption | assumption].
    - destruct Hf as [-> | ->]; reflexivity.
    - destruct Hf as [-> | ->]; reflexivity.
    - intros a b Ha Hb. apply of_Z_ltb; assumption.
  Qed.

  Lemma spec_Nat_land fv w x y r0 :
    lookup (g_globals G) "Nat.land" = Some (GFun fv 2 w) ->
    find_def fv B = Some (ft 2, [x; y], Eprim r0 (pop "land") [x; y] (Ehalt r0)) -> x <> y ->
    builtin_spec p G B "Nat.land".
  Proof.
    intros. eapply spec_nat_arith with (o := "land") (op63 := PrimInt63.land) (opN := N.land);
      [reflexivity | reflexivity | reflexivity | reflexivity | | eassumption | eassumption | assumption].
    intros a b Ha Hb Hs. apply of_Z_land; assumption.
  Qed.

  Lemma spec_Nat_lor fv w x y r0 :
    lookup (g_globals G) "Nat.lor" = Some (GFun fv 2 w) ->
    find_def fv B = Some (ft 2, [x; y], Eprim r0 (pop "lor") [x; y] (Ehalt r0)) -> x <> y ->
    builtin_spec p G B "Nat.lor".
  Proof.
    intros. eapply spec_nat_arith with (o := "lor") (op63 := PrimInt63.lor) (opN := N.lor);
      [reflexivity | reflexivity | reflexivity | reflexivity | | eassumption | eassumption | assumption].
    intros a b Ha Hb Hs. apply of_Z_lor; assumption.
  Qed.

  Lemma spec_Nat_xor fv w x y r0 :
    lookup (g_globals G) "Nat.xor" = Some (GFun fv 2 w) ->
    find_def fv B = Some (ft 2, [x; y], Eprim r0 (pop "lxor") [x; y] (Ehalt r0)) -> x <> y ->
    builtin_spec p G B "Nat.xor".
  Proof.
    intros. eapply spec_nat_arith with (o := "lxor") (op63 := PrimInt63.lxor) (opN := N.lxor);
      [reflexivity | reflexivity | reflexivity | reflexivity | | eassumption | eassumption | assumption].
    intros a b Ha Hb Hs. apply of_Z_lxor; assumption.
  Qed.

  Lemma spec_Nat_shiftLeft fv w x y r0 :
    lookup (g_globals G) "Nat.shiftLeft" = Some (GFun fv 2 w) ->
    find_def fv B = Some (ft 2, [x; y], Eprim r0 (pop "lsl") [x; y] (Ehalt r0)) -> x <> y ->
    builtin_spec p G B "Nat.shiftLeft".
  Proof.
    intros. eapply spec_nat_arith with (o := "lsl") (op63 := PrimInt63.lsl) (opN := N.shiftl);
      [reflexivity | reflexivity | reflexivity | reflexivity | | eassumption | eassumption | assumption].
    intros a b Ha Hb Hs. apply of_Z_lsl; assumption.
  Qed.

  Lemma spec_Nat_shiftRight fv w x y r0 :
    lookup (g_globals G) "Nat.shiftRight" = Some (GFun fv 2 w) ->
    find_def fv B = Some (ft 2, [x; y], Eprim r0 (pop "lsr") [x; y] (Ehalt r0)) -> x <> y ->
    builtin_spec p G B "Nat.shiftRight".
  Proof.
    intros. eapply spec_nat_arith with (o := "lsr") (op63 := PrimInt63.lsr) (opN := N.shiftr);
      [reflexivity | reflexivity | reflexivity | reflexivity | | eassumption | eassumption | assumption].
    intros a b Ha Hb Hs. apply of_Z_lsr; assumption.
  Qed.

  (** [Nat.sub], truncated ([nat_sub] of [ToANF.v]): a comparison, a [case]
      on its [Bool] result, and the subtraction or [0]. *)
  Lemma spec_Nat_sub fT tT i1 i2 fv w x y c r0 z :
    bool_ok p fT tT -> fT <> tT ->
    M.get fT (cenv p) = Some i1 -> M.get tT (cenv p) = Some i2 -> ctor_ind_tag i1 = ctor_ind_tag i2 ->
    lookup (g_globals G) "Nat.sub" = Some (GFun fv 2 w) ->
    find_def fv B = Some (ft 2, [x; y],
      Eprim c (pop "leb") [y; x]
        (Ecase c [(tT, Eprim r0 (pop "sub") [x; y] (Ehalt r0));
                  (fT, Eprim_val z (prim_int 0) (Ehalt z))])) ->
    x <> y -> c <> x -> c <> y ->
    builtin_spec p G B "Nat.sub".
  Proof.
    intros Hbool Hft Hi1 Hi2 Hind Hglob Hfd Hxy Hcx Hcy fv' ar w' vs ws r g Hg Hk HF Hl Hgv.
    rewrite Hglob in Hg. injection Hg as <- <- <-.
    destruct vs as [| a [| b [|]]]; try (simpl in Hl; discriminate Hl).
    destruct ws as [| wa [| wb [|]]]; try (apply Forall2_length' in HF; discriminate HF).
    apply Forall2_2 in HF as [Ha Hb].
    assert (Himp : impurePrims "Nat.sub" = Some (nat2 (fun a b => INum (a - b)))) by reflexivity.
    destruct (kprim_nat2 _ _ _ _ _ _ Himp Hk Hgv) as (xa & ya & -> & -> & Hxa & Hya & Hr).
    change ((if N.ltb (xa - ya) (2 ^ 63) then Some (KNum (xa - ya)) else None) = Some r) in Hr.
    destruct (N.ltb (xa - ya) (2 ^ 63)) eqn:Es; [| discriminate Hr].
    injection Hr as <-.
    apply V_KNum_inv in Ha as [-> _]. apply V_KNum_inv in Hb as [-> _].
    unfold CEval.small in Hxa, Hya. apply N.ltb_lt in Hxa, Hya.
    pose proof (bool_ok_tags _ _ _ Hbool) as Htags.
    assert (Hcc : forall t, t = fT \/ t = tT ->
              caseConsistent (cenv p)
                [(tT, Eprim r0 (pop "sub") [x; y] (Ehalt r0));
                 (fT, Eprim_val z (prim_int 0) (Ehalt z))] t).
    { intros t [-> | ->].
      - econstructor; [exact Hi1 | exact Hi2 | congruence |].
        econstructor; [exact Hi1 | exact Hi1 | reflexivity | constructor].
      - econstructor; [exact Hi2 | exact Hi2 | reflexivity |].
        econstructor; [exact Hi2 | exact Hi1 | congruence | constructor]. }
    eexists [x; y], _. eexists. exists (num_val (xa - ya)). eexists.
    split; [exact Hfd |]. split; [reflexivity |]. split.
    - eapply BStep_prim; [| apply (pr_get p "leb" (fun _ _ => eq_refl)) | | reflexivity |].
      + cbn [get_list]. getset. reflexivity.
      + rewrite Htags. cbn [fst snd]. unfold num_val, prim_int. cbn. reflexivity.
      + unfold vbool. rewrite of_Z_leb by assumption.
        destruct (N.leb ya xa) eqn:Eyx.
        * eapply BStep_case; [rewrite M.gss; reflexivity | apply Hcc; auto | |].
          { cbn [findtag]. destruct (M.elt_eq tT tT); [reflexivity | congruence]. }
          eapply BStep_prim; [| apply (pr_get p "sub" (fun _ _ => eq_refl)) | | reflexivity |
                              apply BStep_halt; apply M.gss].
          -- cbn [get_list]. getset. reflexivity.
          -- unfold num_val, prim_int. cbn. apply N.leb_le in Eyx.
             rewrite of_Z_sub by assumption. reflexivity.
        * eapply BStep_case; [rewrite M.gss; reflexivity | apply Hcc; auto | |].
          { cbn [findtag]. destruct (M.elt_eq tT fT); [congruence |].
            destruct (M.elt_eq fT fT); [reflexivity | congruence]. }
          apply N.leb_gt in Eyx. replace (xa - ya)%N with 0%N by lia.
          eapply BStep_prim_val; [reflexivity | apply BStep_halt; rewrite M.gss; reflexivity].
    - apply V_num. exact Es.
  Qed.
End NatBuiltins.

(** ** Fixed-width builtins: [UIntN.add], [sub], [mul], and [ofNat] *)

Lemma kprim_nat1 f F g a r :
  impurePrims f = Some (nat1 F) -> kprim f = Some (1, g) -> g [a] = Some r ->
  exists x, a = KNum x /\ CEval.small x = true /\
    (if bool_builtin f then
       match F x with INum m => if N.ltb m 2 then Some (KEnum "Bool" m) else None | _ => None end
     else rekind (F x)) = Some r.
Proof.
  intros Himp Hk Hg. unfold kprim in Hk. rewrite Himp in Hk.
  pose proof (f_equal (fun o : option (nat * (list kval -> option kval)) =>
                         match o with Some q => snd q | None => fun _ => None end) Hk) as Hg2.
  cbv beta iota delta [snd] in Hg2. subst g.
  cbv beta in Hg.
  destruct (kguard _ _ _); [| discriminate Hg].
  destruct (forallb plain_data [a]) eqn:Hpd; [| discriminate Hg].
  destruct a as [| x | ia xa | | | |]; cbn [map erase] in Hg; try discriminate Hg;
  cbn [forallb plain_data] in Hpd; try discriminate Hpd;
  try (rewrite ?andb_false_r in Hpd; discriminate Hpd).
  apply andb_prop in Hpd as [Hx _].
  exists x. split; [reflexivity |]. split; [exact Hx |].
  destruct (F x); try exact Hg; destruct (bool_builtin f); try exact Hg; discriminate Hg.
Qed.

Lemma pow2_lt63 (w : N) : (w < 63)%N -> (2 ^ w < 2 ^ 63)%N.
Proof. intros H. apply N.pow_lt_mono_r; lia. Qed.

Lemma Zpow2_pos (w : N) : (0 < 2 ^ Z.of_N w)%Z.
Proof. apply Z.pow_pos_nonneg; lia. Qed.

(** The mask of [masked] and [mask1]. *)
Lemma land_mask (i : PrimInt63.int) (w : N) : (w < 63)%N ->
  to_Z (PrimInt63.land i (of_Z (Z.of_N (2 ^ w - 1)))) = (to_Z i mod 2 ^ Z.of_N w)%Z.
Proof.
  intros Hw. pose proof (pow2_lt63 w Hw) as Hp.
  assert (H1 : (1 <= 2 ^ w)%N).
  { pose proof (N.pow_nonzero 2 w ltac:(discriminate)). lia. }
  rewrite land_spec', of_N_spec by lia.
  rewrite N2Z.inj_sub by exact H1. rewrite N2Z.inj_pow.
  replace (Z.of_N 2 ^ Z.of_N w - Z.of_N 1)%Z with (Z.ones (Z.of_N w)).
  - apply Z.land_ones. lia.
  - rewrite Z.ones_equiv. simpl. lia.
Qed.

(** The value of a number modulo [2^w], below [2^63]. *)
Lemma of_Z_mod_pow (i : PrimInt63.int) (n w : N) :
  (n mod 2 ^ w < 2 ^ 63)%N ->
  (to_Z i mod 2 ^ Z.of_N w = Z.of_N n mod 2 ^ Z.of_N w)%Z ->
  (w < 63)%N ->
  PrimInt63.land i (of_Z (Z.of_N (2 ^ w - 1))) = of_Z (Z.of_N (n mod 2 ^ w)).
Proof.
  intros Hs Hm Hw. apply to_Z_inj. rewrite land_mask by exact Hw. rewrite of_N_spec by exact Hs.
  rewrite Hm. rewrite N2Z.inj_mod, N2Z.inj_pow. reflexivity.
Qed.

Section UInt.
  Variables (p : program) (G : genv) (B : fundefs).

  (** A binary fixed-width builtin of width [w < 63]: the operation, then
      the mask ([masked] of [ToANF.v]). *)
  Lemma spec_uint_masked f o w (opN : N -> N -> N) (op63 : PrimInt63.int -> PrimInt63.int -> PrimInt63.int)
        fv w' x y t m r0 :
    impurePrims f = Some (u2 w opN) ->
    bool_builtin f = false -> (w < 63)%N ->
    (forall fT tT, M.get (pop o) (lp_prims fT tT) = Some (prim_impl fT tT o)) ->
    (forall fT tT, prim_impl fT tT o = prim_bin (fun a b => vint (op63 a b))) ->
    (forall a b, (a < 2 ^ 63)%N -> (b < 2 ^ 63)%N ->
       (to_Z (op63 (of_Z (Z.of_N a)) (of_Z (Z.of_N b))) mod 2 ^ Z.of_N w =
        Z.of_N (opN a b) mod 2 ^ Z.of_N w)%Z) ->
    lookup (g_globals G) f = Some (GFun fv 2 w') ->
    find_def fv B = Some (ft 2, [x; y],
      Eprim t (pop o) [x; y]
        (Eprim_val m (prim_int (Z.of_N (2 ^ w - 1))) (Eprim r0 (pop "land") [t; m] (Ehalt r0)))) ->
    x <> y -> t <> m ->
    builtin_spec p G B f.
  Proof.
    intros Himp Hbb Hw Hget Himpl Hop Hglob Hfd Hxy Htm fv' ar w'' vs ws r g Hg Hk HF Hl Hgv.
    rewrite Hglob in Hg. injection Hg as <- <- <-.
    destruct vs as [| a [| b [|]]]; try (simpl in Hl; discriminate Hl).
    destruct ws as [| wa [| wb [|]]]; try (apply Forall2_length' in HF; discriminate HF).
    apply Forall2_2 in HF as [Ha Hb].
    destruct (kprim_nat2 _ _ _ _ _ _ Himp Hk Hgv) as (xa & ya & -> & -> & Hxa & Hya & Hr).
    rewrite Hbb in Hr.
    change ((if N.ltb (opN xa ya mod 2 ^ w) (2 ^ 63) then Some (KNum (opN xa ya mod 2 ^ w)) else None)
            = Some r) in Hr.
    destruct (N.ltb (opN xa ya mod 2 ^ w) (2 ^ 63)) eqn:Es; [| discriminate Hr].
    injection Hr as <-.
    apply V_KNum_inv in Ha as [-> _]. apply V_KNum_inv in Hb as [-> _].
    unfold CEval.small in Hxa, Hya. apply N.ltb_lt in Hxa, Hya.
    pose proof Es as Es'. apply N.ltb_lt in Es'.
    eexists [x; y], _. eexists. exists (num_val (opN xa ya mod 2 ^ w)). eexists.
    split; [exact Hfd |]. split; [reflexivity |]. split.
    - eapply BStep_prim; [| apply (pr_get p o Hget) | | reflexivity |].
      + cbn [get_list]. getset. reflexivity.
      + rewrite Himpl. unfold num_val, prim_int. cbn. reflexivity.
      + eapply BStep_prim_val; [reflexivity |].
        eapply BStep_prim with (v := num_val (opN xa ya mod 2 ^ w));
          [| apply (pr_get p "land" (fun _ _ => eq_refl)) | | reflexivity | apply BStep_halt; apply M.gss].
        * cbn [get_list]. getset. reflexivity.
        * cbn [prim_impl]. unfold num_val, prim_int. cbn.
          rewrite (of_Z_mod_pow _ _ _ Es' (Hop _ _ Hxa Hya) Hw). reflexivity.
    - apply V_num. exact Es.
  Qed.

  (** A binary fixed-width builtin of width [w >= 63]: the operation, with
      no mask ([masked] for [w >= 63] is [binop]). *)
  Lemma spec_uint_wide f o w (opN : N -> N -> N) (op63 : PrimInt63.int -> PrimInt63.int -> PrimInt63.int)
        fv w' x y r0 :
    impurePrims f = Some (u2 w opN) ->
    bool_builtin f = false -> (63 <= w)%N ->
    (forall fT tT, M.get (pop o) (lp_prims fT tT) = Some (prim_impl fT tT o)) ->
    (forall fT tT, prim_impl fT tT o = prim_bin (fun a b => vint (op63 a b))) ->
    (forall a b, (a < 2 ^ 63)%N -> (b < 2 ^ 63)%N ->
       to_Z (op63 (of_Z (Z.of_N a)) (of_Z (Z.of_N b))) = (Z.of_N (opN a b) mod Uint63Axioms.wB)%Z) ->
    lookup (g_globals G) f = Some (GFun fv 2 w') ->
    find_def fv B = Some (ft 2, [x; y], Eprim r0 (pop o) [x; y] (Ehalt r0)) ->
    x <> y ->
    builtin_spec p G B f.
  Proof.
    intros Himp Hbb Hw Hget Himpl Hop Hglob Hfd Hxy.
    eapply (spec_nat_arith p G B f o (fun a b => opN a b mod 2 ^ w)%N op63);
      [exact Himp | exact Hbb | exact Hget | exact Himpl | | exact Hglob | exact Hfd | exact Hxy].
    intros a b Ha Hb Hs. apply to_Z_inj. rewrite Hop by assumption. rewrite of_N_spec by exact Hs.
    rewrite wB63. rewrite N2Z.inj_mod, N2Z.inj_pow. simpl (Z.of_N 2).
    assert (Hdiv : (9223372036854775808 | 2 ^ Z.of_N w)%Z).
    { exists (2 ^ (Z.of_N w - 63))%Z. rewrite <- (Z.pow_add_r 2 _ 63) by lia.
      change 9223372036854775808%Z with (2 ^ 63)%Z. f_equal. lia. }
    rewrite <- (Z.mod_mod_divide _ _ _ Hdiv). apply Z.mod_small.
    apply N2Z.inj_lt in Hs. rewrite N2Z.inj_mod, N2Z.inj_pow in Hs. rewrite N63 in Hs. simpl (Z.of_N 2) in Hs.
    split; [apply Z.mod_pos_bound; apply Zpow2_pos | exact Hs].
  Qed.
  (** [UIntN.ofNat], [Nat.toUIntN] for [w < 63]: the mask ([mask1]). *)
  Lemma spec_uint_ofNat_masked f w fv w' x m r0 :
    impurePrims f = Some (u1 w id) -> bool_builtin f = false -> (w < 63)%N ->
    lookup (g_globals G) f = Some (GFun fv 1 w') ->
    find_def fv B = Some (ft 1, [x],
      Eprim_val m (prim_int (Z.of_N (2 ^ w - 1))) (Eprim r0 (pop "land") [x; m] (Ehalt r0))) ->
    x <> m ->
    builtin_spec p G B f.
  Proof.
    intros Himp Hbb Hw Hglob Hfd Hxm fv' ar w'' vs ws r g Hg Hk HF Hl Hgv.
    rewrite Hglob in Hg. injection Hg as <- <- <-.
    destruct vs as [| a [|]]; try (simpl in Hl; discriminate Hl).
    destruct ws as [| wa [|]]; try (apply Forall2_length' in HF; discriminate HF).
    inversion HF as [| ? ? ? ? Ha _]; subst.
    destruct (kprim_nat1 _ _ _ _ _ Himp Hk Hgv) as (xa & -> & Hxa & Hr).
    rewrite Hbb in Hr.
    change ((if N.ltb (xa mod 2 ^ w) (2 ^ 63) then Some (KNum (xa mod 2 ^ w)) else None) = Some r) in Hr.
    destruct (N.ltb (xa mod 2 ^ w) (2 ^ 63)) eqn:Es; [| discriminate Hr].
    injection Hr as <-.
    apply V_KNum_inv in Ha as [-> _].
    unfold CEval.small in Hxa. apply N.ltb_lt in Hxa.
    pose proof Es as Es'. apply N.ltb_lt in Es'.
    eexists [x], _. eexists. exists (num_val (xa mod 2 ^ w)). eexists.
    split; [exact Hfd |]. split; [reflexivity |]. split.
    - eapply BStep_prim_val; [reflexivity |].
      eapply BStep_prim with (v := num_val (xa mod 2 ^ w));
        [| apply (pr_get p "land" (fun _ _ => eq_refl)) | | reflexivity | apply BStep_halt; apply M.gss].
      + cbn [get_list]. getset. reflexivity.
      + cbn [prim_impl]. unfold num_val, prim_int. cbn.
        rewrite (of_Z_mod_pow _ xa _ Es'); [reflexivity | | exact Hw].
        rewrite of_N_spec by exact Hxa. reflexivity.
    - apply V_num. exact Es.
  Qed.

  (** [UIntN.ofNat], [Nat.toUIntN] for [w >= 63]: the identity. *)
  Lemma spec_uint_ofNat_wide f w fv w' x :
    impurePrims f = Some (u1 w id) -> bool_builtin f = false -> (63 <= w)%N ->
    lookup (g_globals G) f = Some (GFun fv 1 w') ->
    find_def fv B = Some (ft 1, [x], Ehalt x) ->
    builtin_spec p G B f.
  Proof.
    intros Himp Hbb Hw Hglob Hfd fv' ar w'' vs ws r g Hg Hk HF Hl Hgv.
    rewrite Hglob in Hg. injection Hg as <- <- <-.
    destruct vs as [| a [|]]; try (simpl in Hl; discriminate Hl).
    destruct ws as [| wa [|]]; try (apply Forall2_length' in HF; discriminate HF).
    inversion HF as [| ? ? ? ? Ha _]; subst.
    destruct (kprim_nat1 _ _ _ _ _ Himp Hk Hgv) as (xa & -> & Hxa & Hr).
    rewrite Hbb in Hr.
    change ((if N.ltb (xa mod 2 ^ w) (2 ^ 63) then Some (KNum (xa mod 2 ^ w)) else None) = Some r) in Hr.
    destruct (N.ltb (xa mod 2 ^ w) (2 ^ 63)) eqn:Es; [| discriminate Hr].
    injection Hr as <-.
    apply V_KNum_inv in Ha as [-> _].
    unfold CEval.small in Hxa. apply N.ltb_lt in Hxa.
    assert (Hm : (xa mod 2 ^ w = xa)%N).
    { apply N.mod_small. eapply N.lt_le_trans; [exact Hxa |]. apply N.pow_le_mono_r; lia. }
    exists [x], (Ehalt x), (M.set x (num_val xa) (def_funs B B (M.empty _) (M.empty _))),
      (num_val xa), 0.
    split; [exact Hfd |]. split; [reflexivity |]. split.
    - apply BStep_halt. apply M.gss.
    - rewrite <- Hm at 2. apply V_num. exact Es.
  Qed.
End UInt.

Lemma pow2_divide63 (w : N) : (w < 63)%N -> (2 ^ Z.of_N w | 9223372036854775808)%Z.
Proof.
  intros Hw. exists (2 ^ (63 - Z.of_N w))%Z. rewrite <- Z.pow_add_r by lia.
  change 9223372036854775808%Z with (2 ^ 63)%Z. f_equal. lia.
Qed.

Lemma hop_add_masked w : (w < 63)%N -> forall a b, (a < 2 ^ 63)%N -> (b < 2 ^ 63)%N ->
  (to_Z (PrimInt63.add (of_Z (Z.of_N a)) (of_Z (Z.of_N b))) mod 2 ^ Z.of_N w =
   Z.of_N (a + b) mod 2 ^ Z.of_N w)%Z.
Proof.
  intros Hw a b Ha Hb. rewrite Uint63Axioms.add_spec, !of_N_spec by assumption.
  rewrite wB63, N2Z.inj_add. apply Z.mod_mod_divide, pow2_divide63, Hw.
Qed.

Lemma hop_mul_masked w : (w < 63)%N -> forall a b, (a < 2 ^ 63)%N -> (b < 2 ^ 63)%N ->
  (to_Z (PrimInt63.mul (of_Z (Z.of_N a)) (of_Z (Z.of_N b))) mod 2 ^ Z.of_N w =
   Z.of_N (a * b) mod 2 ^ Z.of_N w)%Z.
Proof.
  intros Hw a b Ha Hb. rewrite Uint63Axioms.mul_spec, !of_N_spec by assumption.
  rewrite wB63, N2Z.inj_mul. apply Z.mod_mod_divide, pow2_divide63, Hw.
Qed.

Lemma hop_add_wide : forall a b, (a < 2 ^ 63)%N -> (b < 2 ^ 63)%N ->
  to_Z (PrimInt63.add (of_Z (Z.of_N a)) (of_Z (Z.of_N b))) = (Z.of_N (a + b) mod Uint63Axioms.wB)%Z.
Proof. intros a b Ha Hb. rewrite Uint63Axioms.add_spec, !of_N_spec by assumption. rewrite N2Z.inj_add. reflexivity. Qed.

Lemma hop_mul_wide : forall a b, (a < 2 ^ 63)%N -> (b < 2 ^ 63)%N ->
  to_Z (PrimInt63.mul (of_Z (Z.of_N a)) (of_Z (Z.of_N b))) = (Z.of_N (a * b) mod Uint63Axioms.wB)%Z.
Proof. intros a b Ha Hb. rewrite Uint63Axioms.mul_spec, !of_N_spec by assumption. rewrite N2Z.inj_mul. reflexivity. Qed.

(** ** The builtins translated to primitive operations at their calls *)

Lemma as_int_num n : as_int (num_val n) = Some (of_Z (Z.of_N n)).
Proof. reflexivity. Qed.

Section Inline.
  Variables (p : program) (G : genv) (B : fundefs).
  Notation V := (V (cd p) G B).

  Lemma kprim_nat2_len f F (vs : list kval) g : impurePrims f = Some (nat2 F) -> kprim f = Some (length vs, g) -> length vs = 2.
  Proof.
    intros Himp Hk.
    assert (E : option_map fst (kprim f) = option_map fst (impurePrims f)).
    { unfold kprim. destruct (impurePrims f) as [[a b] |]; reflexivity. }
    rewrite Hk, Himp in E. unfold nat2 in E. cbn [option_map fst] in E. injection E as E. exact E.
  Qed.

  Lemma inline_nat_arith f o (opN : N -> N -> N) (op63 : PrimInt63.int -> PrimInt63.int -> PrimInt63.int)
        vs ws r g :
    impurePrims f = Some (nat2 (fun a b => INum (opN a b))) ->
    bool_builtin f = false ->
    (forall fT tT, M.get (pop o) (lp_prims fT tT) = Some (prim_impl fT tT o)) ->
    (forall fT tT, prim_impl fT tT o = prim_bin (fun a b => vint (op63 a b))) ->
    (forall a b, (a < 2 ^ 63)%N -> (b < 2 ^ 63)%N -> (opN a b < 2 ^ 63)%N ->
       op63 (of_Z (Z.of_N a)) (of_Z (Z.of_N b)) = of_Z (Z.of_N (opN a b))) ->
    kprim f = Some (length vs, g) -> Forall2 V vs ws -> g vs = Some r ->
    exists v, inline_sem (pr p) (IOp o) ws = Some v /\ V r v.
  Proof.
    intros Himp Hbb Hget Himpl Hop Hk HF Hgv.
    pose proof (kprim_nat2_len _ _ _ _ Himp Hk) as Hl. rewrite Hl in Hk.
    destruct vs as [| a [| b [|]]]; try (simpl in Hl; discriminate Hl).
    destruct ws as [| wa [| wb [|]]]; try (apply Forall2_length' in HF; discriminate HF).
    apply Forall2_2 in HF as [Ha Hb].
    destruct (kprim_nat2 _ _ _ _ _ _ Himp Hk Hgv) as (xa & ya & -> & -> & Hxa & Hya & Hr).
    rewrite Hbb in Hr.
    change ((if N.ltb (opN xa ya) (2 ^ 63) then Some (KNum (opN xa ya)) else None) = Some r) in Hr.
    destruct (N.ltb (opN xa ya) (2 ^ 63)) eqn:Es; [| discriminate Hr].
    injection Hr as <-.
    apply V_KNum_inv in Ha as [-> _]. apply V_KNum_inv in Hb as [-> _].
    unfold CEval.small in Hxa, Hya. apply N.ltb_lt in Hxa, Hya.
    exists (num_val (opN xa ya)). split.
    - cbn [inline_sem]. rewrite (pr_get p o Hget). rewrite Himpl. unfold num_val, prim_int. cbn.
      rewrite Hop by (try assumption; apply N.ltb_lt; exact Es). reflexivity.
    - apply V_num. exact Es.
  Qed.

  Lemma inline_nat_cmp f o (cmpN : N -> N -> bool) (cmp63 : PrimInt63.int -> PrimInt63.int -> bool)
        vs ws r g :
    impurePrims f = Some (nat2 (fun a b => boolI (cmpN a b))) ->
    bool_builtin f = true ->
    bool_tags_ok (cd p) ->
    (forall fT tT, M.get (pop o) (lp_prims fT tT) = Some (prim_impl fT tT o)) ->
    (forall fT tT, prim_impl fT tT o = prim_bin (fun a b => vbool fT tT (cmp63 a b))) ->
    (forall a b, (a < 2 ^ 63)%N -> (b < 2 ^ 63)%N ->
       cmp63 (of_Z (Z.of_N a)) (of_Z (Z.of_N b)) = cmpN a b) ->
    kprim f = Some (length vs, g) -> Forall2 V vs ws -> g vs = Some r ->
    exists v, inline_sem (pr p) (IOp o) ws = Some v /\ V r v.
  Proof.
    intros Himp Hbb Hbool Hget Himpl Hop Hk HF Hgv.
    pose proof (kprim_nat2_len _ _ _ _ Himp Hk) as Hl. rewrite Hl in Hk.
    destruct vs as [| a [| b [|]]]; try (simpl in Hl; discriminate Hl).
    destruct ws as [| wa [| wb [|]]]; try (apply Forall2_length' in HF; discriminate HF).
    apply Forall2_2 in HF as [Ha Hb].
    destruct (kprim_nat2 _ _ _ _ _ _ Himp Hk Hgv) as (xa & ya & -> & -> & Hxa & Hya & Hr).
    rewrite Hbb in Hr.
    change ((if N.ltb (if cmpN xa ya then 1 else 0)%N 2
             then Some (KEnum "Bool" (if cmpN xa ya then 1 else 0)%N) else None) = Some r) in Hr.
    apply V_KNum_inv in Ha as [-> _]. apply V_KNum_inv in Hb as [-> _].
    unfold CEval.small in Hxa, Hya. apply N.ltb_lt in Hxa, Hya.
    destruct Hbool as (tags & fT & tT & Hlk & H0 & H1).
    assert (Htags : cd_bool_tags (cd p) = (fT, tT))
      by (unfold cd_bool_tags; rewrite Hlk, H0, H1; reflexivity).
    exists (vbool fT tT (cmpN xa ya)). split.
    - cbn [inline_sem]. rewrite (pr_get p o Hget). rewrite Htags. cbn [fst snd]. rewrite Himpl.
      unfold num_val, prim_int. cbn. rewrite Hop by assumption. reflexivity.
    - unfold vbool. destruct (cmpN xa ya); injection Hr as <-.
      + eapply V_enum; [exact Hlk | exact H1].
      + eapply V_enum; [exact Hlk | exact H0].
  Qed.

  Lemma inline_nat_sub vs ws r g :
    kprim "Nat.sub" = Some (length vs, g) -> Forall2 V vs ws -> g vs = Some r ->
    exists v, inline_sem (pr p) ISub ws = Some v /\ V r v.
  Proof.
    intros Hk HF Hgv.
    assert (Himp : impurePrims "Nat.sub" = Some (nat2 (fun a b => INum (a - b)))) by reflexivity.
    pose proof (kprim_nat2_len _ _ _ _ Himp Hk) as Hl. rewrite Hl in Hk.
    destruct vs as [| a [| b [|]]]; try (simpl in Hl; discriminate Hl).
    destruct ws as [| wa [| wb [|]]]; try (apply Forall2_length' in HF; discriminate HF).
    apply Forall2_2 in HF as [Ha Hb].
    destruct (kprim_nat2 _ _ _ _ _ _ Himp Hk Hgv) as (xa & ya & -> & -> & Hxa & Hya & Hr).
    change ((if N.ltb (xa - ya) (2 ^ 63) then Some (KNum (xa - ya)) else None) = Some r) in Hr.
    destruct (N.ltb (xa - ya) (2 ^ 63)) eqn:Es; [| discriminate Hr].
    injection Hr as <-.
    apply V_KNum_inv in Ha as [-> _]. apply V_KNum_inv in Hb as [-> _].
    unfold CEval.small in Hxa, Hya. apply N.ltb_lt in Hxa, Hya.
    exists (num_val (xa - ya)). split.
    - cbn [inline_sem]. rewrite !as_int_num. rewrite nsub63_spec by assumption. reflexivity.
    - apply V_num. exact Es.
  Qed.

  Lemma inline_uint_wide f o w (opN : N -> N -> N) (op63 : PrimInt63.int -> PrimInt63.int -> PrimInt63.int)
        vs ws r g :
    impurePrims f = Some (u2 w opN) ->
    bool_builtin f = false -> (63 <= w)%N ->
    (forall fT tT, M.get (pop o) (lp_prims fT tT) = Some (prim_impl fT tT o)) ->
    (forall fT tT, prim_impl fT tT o = prim_bin (fun a b => vint (op63 a b))) ->
    (forall a b, (a < 2 ^ 63)%N -> (b < 2 ^ 63)%N ->
       to_Z (op63 (of_Z (Z.of_N a)) (of_Z (Z.of_N b))) = (Z.of_N (opN a b) mod Uint63Axioms.wB)%Z) ->
    kprim f = Some (length vs, g) -> Forall2 V vs ws -> g vs = Some r ->
    exists v, inline_sem (pr p) (IOp o) ws = Some v /\ V r v.
  Proof.
    intros Himp Hbb Hw Hget Himpl Hop.
    eapply (inline_nat_arith f o (fun a b => opN a b mod 2 ^ w)%N op63);
      [exact Himp | exact Hbb | exact Hget | exact Himpl |].
    intros a b Ha Hb Hs. apply to_Z_inj. rewrite Hop by assumption. rewrite of_N_spec by exact Hs.
    rewrite wB63. rewrite N2Z.inj_mod, N2Z.inj_pow. simpl (Z.of_N 2).
    assert (Hdiv : (9223372036854775808 | 2 ^ Z.of_N w)%Z).
    { exists (2 ^ (Z.of_N w - 63))%Z. rewrite <- (Z.pow_add_r 2 _ 63) by lia.
      change 9223372036854775808%Z with (2 ^ 63)%Z. f_equal. lia. }
    rewrite <- (Z.mod_mod_divide _ _ _ Hdiv). apply Z.mod_small.
    apply N2Z.inj_lt in Hs. rewrite N2Z.inj_mod, N2Z.inj_pow in Hs. rewrite N63 in Hs. simpl (Z.of_N 2) in Hs.
    split; [apply Z.mod_pos_bound; apply Zpow2_pos | exact Hs].
  Qed.

  Lemma inline_uint_masked f o w (opN : N -> N -> N) (op63 : PrimInt63.int -> PrimInt63.int -> PrimInt63.int)
        vs ws r g :
    impurePrims f = Some (u2 w opN) ->
    bool_builtin f = false -> (w < 63)%N ->
    (forall fT tT, M.get (pop o) (lp_prims fT tT) = Some (prim_impl fT tT o)) ->
    (forall fT tT, prim_impl fT tT o = prim_bin (fun a b => vint (op63 a b))) ->
    (forall a b, (a < 2 ^ 63)%N -> (b < 2 ^ 63)%N ->
       (to_Z (op63 (of_Z (Z.of_N a)) (of_Z (Z.of_N b))) mod 2 ^ Z.of_N w =
        Z.of_N (opN a b) mod 2 ^ Z.of_N w)%Z) ->
    kprim f = Some (length vs, g) -> Forall2 V vs ws -> g vs = Some r ->
    exists v, inline_sem (pr p) (IMask o w) ws = Some v /\ V r v.
  Proof.
    intros Himp Hbb Hw Hget Himpl Hop Hk HF Hgv.
    pose proof (kprim_nat2_len _ _ _ _ Himp Hk) as Hl. rewrite Hl in Hk.
    destruct vs as [| a [| b [|]]]; try (simpl in Hl; discriminate Hl).
    destruct ws as [| wa [| wb [|]]]; try (apply Forall2_length' in HF; discriminate HF).
    apply Forall2_2 in HF as [Ha Hb].
    destruct (kprim_nat2 _ _ _ _ _ _ Himp Hk Hgv) as (xa & ya & -> & -> & Hxa & Hya & Hr).
    rewrite Hbb in Hr.
    change ((if N.ltb (opN xa ya mod 2 ^ w) (2 ^ 63) then Some (KNum (opN xa ya mod 2 ^ w)) else None)
            = Some r) in Hr.
    destruct (N.ltb (opN xa ya mod 2 ^ w) (2 ^ 63)) eqn:Es; [| discriminate Hr].
    injection Hr as <-.
    apply V_KNum_inv in Ha as [-> _]. apply V_KNum_inv in Hb as [-> _].
    unfold CEval.small in Hxa, Hya. apply N.ltb_lt in Hxa, Hya.
    pose proof Es as Es'. apply N.ltb_lt in Es'.
    exists (num_val (opN xa ya mod 2 ^ w)). split.
    - cbn [inline_sem]. rewrite (pr_get p o Hget). rewrite Himpl. unfold num_val, prim_int. cbn.
      rewrite (of_Z_mod_pow _ _ _ Es' (Hop _ _ Hxa Hya) Hw). reflexivity.
    - apply V_num. exact Es.
  Qed.

  Ltac wide f o opN op63 lem :=
    eapply (inline_uint_wide f o 64 opN op63);
      [reflexivity | reflexivity | discriminate | reflexivity | reflexivity | exact lem
      | eassumption | eassumption | eassumption].

  Ltac mask f o w opN op63 lem :=
    eapply (inline_uint_masked f o w opN op63);
      [reflexivity | reflexivity | reflexivity | reflexivity | reflexivity | apply lem; reflexivity
      | eassumption | eassumption | eassumption].

  Ltac arith f o opN op63 lem :=
    eapply (inline_nat_arith f o opN op63);
      [reflexivity | reflexivity | reflexivity | reflexivity | intros ? ? ? ? ?; apply lem; assumption
      | eassumption | eassumption | eassumption].

  Ltac cmp f o cmpN cmp63 lem :=
    eapply (inline_nat_cmp f o cmpN cmp63);
      [reflexivity | reflexivity | assumption | reflexivity | reflexivity | intros ? ? ? ?; apply lem; assumption
      | eassumption | eassumption | eassumption].

  (** Every builtin of [inline_ops], for every program. *)
  Theorem inline_spec_all : inline_spec p G B.
  Proof.
    intros f k vs ws r g Hbool Hk Hkp HF Hgv.
    unfold inline_op, inline_ops in Hk. cbn [lookup] in Hk.
    repeat (let E := fresh "E" in destruct (f =? _) eqn:E; [apply bs_eqb_eq in E; subst f; injection Hk as <- | clear E]).
    all: try discriminate Hk.
    all: lazymatch goal with
    | _ : kprim "Nat.sub" = _ |- _ => eapply inline_nat_sub; eassumption
    | _ : kprim ?f = _ |- context [IOp "eqb"] => cmp f "eqb" N.eqb PrimInt63.eqb of_Z_eqb
    | _ : kprim ?f = _ |- context [IOp "ltb"] => cmp f "ltb" N.ltb PrimInt63.ltb of_Z_ltb
    | _ : kprim ?f = _ |- context [IOp "leb"] => cmp f "leb" N.leb PrimInt63.leb of_Z_leb
    | _ : kprim "Nat.add" = _ |- _ => arith "Nat.add" "add" N.add PrimInt63.add of_Z_add
    | _ : kprim "Nat.mul" = _ |- _ => arith "Nat.mul" "mul" N.mul PrimInt63.mul of_Z_mul
    | _ : kprim ?f = _ |- context [IOp "add"] => wide f "add" N.add PrimInt63.add hop_add_wide
    | _ : kprim ?f = _ |- context [IOp "mul"] => wide f "mul" N.mul PrimInt63.mul hop_mul_wide
    | _ : kprim ?f = _ |- context [IMask "add" ?w] => mask f "add" w N.add PrimInt63.add hop_add_masked
    | _ : kprim ?f = _ |- context [IMask "mul" ?w] => mask f "mul" w N.mul PrimInt63.mul hop_mul_masked
    | _ : kprim "Nat.div" = _ |- _ => arith "Nat.div" "div" N.div PrimInt63.div of_Z_div
    | _ : kprim "Nat.mod" = _ |- _ => arith "Nat.mod" "mod" N.modulo PrimInt63.mod of_Z_mod
    | _ : kprim "Nat.land" = _ |- _ => arith "Nat.land" "land" N.land PrimInt63.land of_Z_land
    | _ : kprim "Nat.lor" = _ |- _ => arith "Nat.lor" "lor" N.lor PrimInt63.lor of_Z_lor
    | _ : kprim "Nat.xor" = _ |- _ => arith "Nat.xor" "lxor" N.lxor PrimInt63.lxor of_Z_lxor
    | _ : kprim "Nat.shiftLeft" = _ |- _ => arith "Nat.shiftLeft" "lsl" N.shiftl PrimInt63.lsl of_Z_lsl
    | _ : kprim "Nat.shiftRight" = _ |- _ => arith "Nat.shiftRight" "lsr" N.shiftr PrimInt63.lsr of_Z_lsr
    end.
  Qed.
End Inline.

Lemma H_builtins_of_spec p G B fuel :
  (forall f, ip_decl (CEval.P p) f = None -> builtin_spec p G B f) -> H_builtins p fuel G B.
Proof.
  intros Hspec. unfold H_builtins. split; [| apply inline_spec_all].
  intros n f Hnone _ fv ar w vs ws r Hg HF Hl Hev.
  destruct (ccall_builtin _ _ _ _ _ _ Hnone Hev) as (g & Ek & Eg).
  rewrite Hl in Ek. eapply Hspec; eauto.
Qed.


(** ** The main theorem with the specification of each builtin *)

Theorem lambdapure_to_anf_correct_spec (p : program) (G : genv) (B : fundefs) env e prs main fuel v :
  wf_prog p = true ->
  to_anf p = inr ((env, e), prs) ->
  e = Efun B main ->
  tr_facts p G B main ->
  (forall f, ip_decl (CEval.P p) f = None -> builtin_spec p G B f) ->
  ceval_prog fuel p = Ok v ->
  exists v' k, bstep_e (pr p) (cenv p) (M.empty _) e v' k /\ V (cd p) G B v v'.
Proof.
  intros Hwf Hto He Htf Hspec Hrun.
  exact (lambdapure_to_anf_correct p G B env e prs main fuel v Hwf Hto He Htf
           (H_builtins_of_spec p G B fuel Hspec) Hrun).
Qed.



(** ** The builtin functions that the translation emits

    [builtin_facts]: the function of each builtin global is the output of
    [builtin_impl] ([bdecls] in [to_anf_tm]), on parameters that are distinct
    and allocated before the body. As [tr_facts], a fact about the output of
    the translation. *)

Definition builtin_facts (p : program) (G : genv) (B : fundefs) : Prop :=
  forall f fv ar w,
    lookup (g_globals G) f = Some (GFun fv ar w) -> ip_decl (CEval.P p) f = None ->
    exists L ar' mk ps b s1 s2,
      builtin_impl G L f = Some (ar', mk) /\
      find_def fv B = Some (ft ar, ps, b) /\ length ps = ar /\
      NoDup ps /\ Forall (fun x => (x < s1)%positive) ps /\
      mk ps s1 = inr (b, s2).

(** The [Nat] builtins whose specification is proved. *)
Definition nat_builtins : list string :=
  ["Nat.add"; "Nat.sub"; "Nat.mul"; "Nat.div"; "Nat.mod";
   "Nat.beq"; "Nat.decEq"; "Nat.ble"; "Nat.decLe"; "Nat.blt"; "Nat.decLt";
   "Nat.land"; "Nat.lor"; "Nat.xor"; "Nat.shiftLeft"; "Nat.shiftRight"].

Lemma lookupN_In {A} (l : list (N * A)) k a : lookupN l k = Some a -> In (k, a) l.
Proof.
  induction l as [| [k' a'] l IH]; simpl; [discriminate |].
  destruct (N.eqb k k') eqn:E; intros H.
  - injection H as <-. apply N.eqb_eq in E. subst. auto.
  - auto.
Qed.

Lemma pos_nodup_In (l : list (N * positive)) k1 k2 t :
  pos_nodup (map snd l) = true -> In (k1, t) l -> In (k2, t) l -> k1 = k2.
Proof.
  induction l as [| [k t'] l IH]; simpl; [tauto |].
  intros H. apply andb_prop in H as [Hn Hnd].
  assert (Hnot : ~ In t' (map snd l)).
  { intros Hin. apply negb_true_iff in Hn. rewrite (proj2 (existsb_exists _ _)) in Hn; [discriminate |].
    exists t'. split; [exact Hin | apply Pos.eqb_refl]. }
  intros [E1 | H1] [E2 | H2].
  - congruence.
  - injection E1 as <- <-. exfalso. apply Hnot. apply in_map_iff. exists (k2, t'). auto.
  - injection E2 as <- <-. exfalso. apply Hnot. apply in_map_iff. exists (k1, t'). auto.
  - eauto.
Qed.

Section FromTranslation.
  Variables (p : program) (G : genv) (B : fundefs).
  Hypothesis Hcd : g_cd G = cd p.
  Hypothesis Hinds : inds_ok (cd p) = true.
  Hypothesis Hbf : builtin_facts p G B.

  Lemma builtin_impl_scalar L f b : scalar_builtin G f = Some b -> builtin_impl G L f = Some b.
  Proof. intros H. unfold builtin_impl. rewrite H. reflexivity. Qed.

  (** The body of a binary builtin implemented by [binop]. *)
  Lemma binop_body f o fv ar w :
    scalar_builtin G f =
      Some (2, fun ps => match ps with [x; y] => binop o [x; y] | _ => tfail "arity" end) ->
    lookup (g_globals G) f = Some (GFun fv ar w) -> ip_decl (CEval.P p) f = None ->
    ar = 2 /\ exists x y r0,
      find_def fv B = Some (ft 2, [x; y], Eprim r0 (pop o) [x; y] (Ehalt r0)) /\ x <> y.
  Proof.
    intros Himpl Hg Hn.
    destruct (Hbf _ _ _ _ Hg Hn) as (L & ar' & mk & ps & b & s1 & s2 & Hbi & Hfd & Hlen & Hnd & Hlt & Hmk).
    rewrite (builtin_impl_scalar L _ _ Himpl) in Hbi. injection Hbi as <- <-.
    destruct ps as [| x [| y [|]]]; try discriminate Hmk.
    simpl in Hlen. subst ar.
    unfold binop, tbind, fresh, tret in Hmk. injection Hmk as <- _.
    split; [reflexivity |]. exists x, y, s1. split; [exact Hfd |].
    inversion Hnd; subst. intros ->. simpl in *. tauto.
  Qed.

  (** The body of [Nat.sub] ([nat_sub]). *)
  Lemma nat_sub_body fv ar w :
    lookup (g_globals G) "Nat.sub" = Some (GFun fv ar w) -> ip_decl (CEval.P p) "Nat.sub" = None ->
    ar = 2 /\ exists fT tT x y c r0 z,
      bool_ok p fT tT /\
      find_def fv B = Some (ft 2, [x; y],
        Eprim c (pop "leb") [y; x]
          (Ecase c [(tT, Eprim r0 (pop "sub") [x; y] (Ehalt r0));
                    (fT, Eprim_val z (prim_int 0) (Ehalt z))])) /\
      x <> y /\ c <> x /\ c <> y.
  Proof.
    intros Hg Hn.
    destruct (Hbf _ _ _ _ Hg Hn) as (L & ar' & mk & ps & b & s1 & s2 & Hbi & Hfd & Hlen & Hnd & Hlt & Hmk).
    rewrite (builtin_impl_scalar L "Nat.sub"
               (2, fun ps => match ps with [x; y] => nat_sub G x y | _ => tfail "arity" end) eq_refl) in Hbi.
    injection Hbi as <- <-.
    destruct ps as [| x [| y [|]]]; try discriminate Hmk.
    simpl in Hlen. subst ar. split; [reflexivity |].
    unfold nat_sub, bool_tags, enum_tag, tbind, tret, fresh in Hmk. rewrite Hcd in Hmk.
    destruct (lookup (cd_inds (cd p)) "Bool") as [tags |] eqn:Hl; [| discriminate Hmk].
    unfold opt_to_tm in Hmk.
    destruct (lookupN tags 0) as [fT |] eqn:H0; [| discriminate Hmk].
    destruct (lookupN tags 1) as [tT |] eqn:H1; [| discriminate Hmk].
    injection Hmk as <- _.
    exists fT, tT, x, y, s1, (Pos.succ s1), (Pos.succ (Pos.succ s1)).
    split; [exists tags; auto |]. split; [exact Hfd |].
    inversion Hlt as [| ? ? Hx Hlt']; subst. inversion Hlt' as [| ? ? Hy _]; subst.
    inversion Hnd as [| ? ? Hnx _]; subst.
    split; [intros ->; simpl in Hnx; tauto |]. split; intros ->; lia.
  Qed.

  (** The [Bool] tags are distinct, and are constructors of one inductive. *)
  Lemma bool_ok_cenv fT tT :
    bool_ok p fT tT ->
    fT <> tT /\ exists i1 i2, M.get fT (cenv p) = Some i1 /\ M.get tT (cenv p) = Some i2 /\
                             ctor_ind_tag i1 = ctor_ind_tag i2.
  Proof.
    intros (tags & Hl & H0 & H1).
    destruct (inds_ok_tags p _ _ Hinds Hl) as [Hnd Hcc].
    apply lookupN_In in H0, H1. split.
    - intros <-. pose proof (pos_nodup_In _ _ _ _ Hnd H0 H1). discriminate.
    - assert (Hc : caseConsistent (cenv p) [(tT, Ehalt 1%positive)] fT).
      { apply Hcc.
        - apply in_map_iff. exists (0%N, fT). auto.
        - constructor; [apply in_map_iff; exists (1%N, tT); auto | constructor]. }
      inversion Hc; subst. eauto.
  Qed.

  (** The bodies of the fixed-width builtins, from [builtin_facts]. *)
  Lemma spec_tr_masked f o w opN op63 :
    impurePrims f = Some (u2 w opN) -> bool_builtin f = false -> (w < 63)%N ->
    (forall fT tT, M.get (pop o) (lp_prims fT tT) = Some (prim_impl fT tT o)) ->
    (forall fT tT, prim_impl fT tT o = prim_bin (fun a b => vint (op63 a b))) ->
    (forall a b, (a < 2 ^ 63)%N -> (b < 2 ^ 63)%N ->
       (to_Z (op63 (of_Z (Z.of_N a)) (of_Z (Z.of_N b))) mod 2 ^ Z.of_N w =
        Z.of_N (opN a b) mod 2 ^ Z.of_N w)%Z) ->
    scalar_builtin G f =
      Some (2, fun ps => match ps with [x; y] => masked o w [x; y] | _ => tfail "arity" end) ->
    ip_decl (CEval.P p) f = None ->
    builtin_spec p G B f.
  Proof.
    intros Himp Hbb Hw Hget Himpl Hop Hsb Hn fv ar w' vs ws r g Hg.
    destruct (Hbf _ _ _ _ Hg Hn) as (L & ar' & mk & ps & b & s1 & s2 & Hbi & Hfd & Hlen & Hnd & Hlt & Hmk).
    rewrite (builtin_impl_scalar L _ _ Hsb) in Hbi. injection Hbi as <- <-.
    destruct ps as [| x [| y [|]]]; try discriminate Hmk.
    simpl in Hlen. subst ar.
    unfold masked in Hmk. rewrite (proj2 (N.ltb_lt _ _) Hw) in Hmk.
    unfold tbind, fresh, tret in Hmk. injection Hmk as <- _.
    inversion Hnd as [| ? ? Hnx _]; subst.
    eapply (spec_uint_masked p G B f o w opN op63 fv w' x y s1 (Pos.succ s1) (Pos.succ (Pos.succ s1)));
      try eassumption.
    - intros ->. simpl in Hnx. tauto.
    - lia.
  Qed.

  Lemma spec_tr_wide f o w opN op63 :
    impurePrims f = Some (u2 w opN) -> bool_builtin f = false -> (63 <= w)%N ->
    (forall fT tT, M.get (pop o) (lp_prims fT tT) = Some (prim_impl fT tT o)) ->
    (forall fT tT, prim_impl fT tT o = prim_bin (fun a b => vint (op63 a b))) ->
    (forall a b, (a < 2 ^ 63)%N -> (b < 2 ^ 63)%N ->
       to_Z (op63 (of_Z (Z.of_N a)) (of_Z (Z.of_N b))) = (Z.of_N (opN a b) mod Uint63Axioms.wB)%Z) ->
    scalar_builtin G f =
      Some (2, fun ps => match ps with [x; y] => binop o [x; y] | _ => tfail "arity" end) ->
    ip_decl (CEval.P p) f = None ->
    builtin_spec p G B f.
  Proof.
    intros Himp Hbb Hw Hget Himpl Hop Hsb Hn fv ar w' vs ws r g Hg.
    destruct (binop_body f o fv ar w' Hsb Hg Hn) as [-> (x & y & r0 & Hfd & Hxy)].
    exact (spec_uint_wide p G B f o w opN op63 fv w' x y r0 Himp Hbb Hw Hget Himpl Hop Hg Hfd Hxy
             fv 2 w' vs ws r g Hg).
  Qed.

  Lemma spec_tr_ofNat_masked f w :
    impurePrims f = Some (u1 w id) -> bool_builtin f = false -> (w < 63)%N ->
    scalar_builtin G f = Some (1, fun ps => match ps with [x] => mask1 w x | _ => tfail "arity" end) ->
    ip_decl (CEval.P p) f = None ->
    builtin_spec p G B f.
  Proof.
    intros Himp Hbb Hw Hsb Hn fv ar w' vs ws r g Hg.
    destruct (Hbf _ _ _ _ Hg Hn) as (L & ar' & mk & ps & b & s1 & s2 & Hbi & Hfd & Hlen & Hnd & Hlt & Hmk).
    rewrite (builtin_impl_scalar L _ _ Hsb) in Hbi. injection Hbi as <- <-.
    destruct ps as [| x [|]]; try discriminate Hmk.
    simpl in Hlen. subst ar.
    unfold mask1 in Hmk. rewrite (proj2 (N.ltb_lt _ _) Hw) in Hmk.
    unfold tbind, fresh, tret in Hmk. injection Hmk as <- _.
    inversion Hlt as [| ? ? Hx _]; subst.
    eapply (spec_uint_ofNat_masked p G B f w fv w' x s1 (Pos.succ s1)); try eassumption.
    lia.
  Qed.

  Lemma spec_tr_ofNat_wide f w :
    impurePrims f = Some (u1 w id) -> bool_builtin f = false -> (63 <= w)%N ->
    scalar_builtin G f = Some (1, fun ps => match ps with [x] => tret (Ehalt x) | _ => tfail "arity" end) ->
    ip_decl (CEval.P p) f = None ->
    builtin_spec p G B f.
  Proof.
    intros Himp Hbb Hw Hsb Hn fv ar w' vs ws r g Hg.
    destruct (Hbf _ _ _ _ Hg Hn) as (L & ar' & mk & ps & b & s1 & s2 & Hbi & Hfd & Hlen & Hnd & Hlt & Hmk).
    rewrite (builtin_impl_scalar L _ _ Hsb) in Hbi. injection Hbi as <- <-.
    destruct ps as [| x [|]]; try discriminate Hmk.
    simpl in Hlen. subst ar.
    unfold tret in Hmk. injection Hmk as <- _.
    exact (spec_uint_ofNat_wide p G B f w fv w' x Himp Hbb Hw Hg Hfd fv 1 w' vs ws r g Hg).
  Qed.

  (** A comparison implemented by one primitive comparison ([binop]), from
      [builtin_facts]. *)
  Lemma spec_tr_cmp f o (cmpN : N -> N -> bool) (cmp63 : PrimInt63.int -> PrimInt63.int -> bool) :
    impurePrims f = Some (nat2 (fun a b => boolI (cmpN a b))) ->
    bool_builtin f = true ->
    (forall fT tT, M.get (pop o) (lp_prims fT tT) = Some (prim_impl fT tT o)) ->
    (forall fT tT, prim_impl fT tT o = prim_bin (fun a b => vbool fT tT (cmp63 a b))) ->
    (forall a b, (a < 2 ^ 63)%N -> (b < 2 ^ 63)%N ->
       cmp63 (of_Z (Z.of_N a)) (of_Z (Z.of_N b)) = cmpN a b) ->
    scalar_builtin G f =
      Some (2, fun ps => match ps with [x; y] => binop o [x; y] | _ => tfail "arity" end) ->
    ip_decl (CEval.P p) f = None ->
    (exists fT tT, bool_ok p fT tT) ->
    builtin_spec p G B f.
  Proof.
    intros Himp Hbb Hget Himpl Hop Hsb Hn (fT & tT & Hb) fv ar w' vs ws r g Hg.
    destruct (binop_body f o fv ar w' Hsb Hg Hn) as [-> (x & y & r0 & Hfd & Hxy)].
    exact (spec_nat_cmp p G B f o cmpN cmp63 fT tT fv w' x y r0 Himp Hbb Hb Hget Himpl Hop Hg Hfd Hxy
             fv 2 w' vs ws r g Hg).
  Qed.

  (** Every builtin of [nat_builtins] meets its specification. *)
  Lemma nat_builtin_spec_In :
    (exists fT tT, bool_ok p fT tT) ->
    forall f, In f nat_builtins -> ip_decl (CEval.P p) f = None -> builtin_spec p G B f.
  Proof.
    intros (fT & tT & Hbool) f Hf Hn fv ar w vs ws r g Hg.
    unfold nat_builtins in Hf.
    repeat (destruct Hf as [Hf | Hf]; [subst f |]); [.. | destruct Hf].
    - destruct (binop_body "Nat.add" "add" fv ar w eq_refl Hg Hn) as [-> (x & y & r0 & Hfd & Hxy)].
      exact (spec_Nat_add p G B fv w x y r0 Hg Hfd Hxy fv 2 w vs ws r g Hg).
    - destruct (nat_sub_body fv ar w Hg Hn) as [-> (fT' & tT' & x & y & c & r0 & z & Hb & Hfd & Hxy & Hcx & Hcy)].
      destruct (bool_ok_cenv _ _ Hb) as [Hne (i1 & i2 & Hi1 & Hi2 & Hind)].
      exact (spec_Nat_sub p G B fT' tT' i1 i2 fv w x y c r0 z Hb Hne Hi1 Hi2 Hind Hg Hfd Hxy Hcx Hcy
               fv 2 w vs ws r g Hg).
    - destruct (binop_body "Nat.mul" "mul" fv ar w eq_refl Hg Hn) as [-> (x & y & r0 & Hfd & Hxy)].
      exact (spec_Nat_mul p G B fv w x y r0 Hg Hfd Hxy fv 2 w vs ws r g Hg).
    - destruct (binop_body "Nat.div" "div" fv ar w eq_refl Hg Hn) as [-> (x & y & r0 & Hfd & Hxy)].
      exact (spec_Nat_div p G B fv w x y r0 Hg Hfd Hxy fv 2 w vs ws r g Hg).
    - destruct (binop_body "Nat.mod" "mod" fv ar w eq_refl Hg Hn) as [-> (x & y & r0 & Hfd & Hxy)].
      exact (spec_Nat_mod p G B fv w x y r0 Hg Hfd Hxy fv 2 w vs ws r g Hg).
    - destruct (binop_body "Nat.beq" "eqb" fv ar w eq_refl Hg Hn) as [-> (x & y & r0 & Hfd & Hxy)].
      exact (spec_Nat_eq p G B _ fT tT fv w x y r0 (or_introl eq_refl) Hbool Hg Hfd Hxy fv 2 w vs ws r g Hg).
    - destruct (binop_body "Nat.decEq" "eqb" fv ar w eq_refl Hg Hn) as [-> (x & y & r0 & Hfd & Hxy)].
      exact (spec_Nat_eq p G B _ fT tT fv w x y r0 (or_intror eq_refl) Hbool Hg Hfd Hxy fv 2 w vs ws r g Hg).
    - destruct (binop_body "Nat.ble" "leb" fv ar w eq_refl Hg Hn) as [-> (x & y & r0 & Hfd & Hxy)].
      exact (spec_Nat_le p G B _ fT tT fv w x y r0 (or_introl eq_refl) Hbool Hg Hfd Hxy fv 2 w vs ws r g Hg).
    - destruct (binop_body "Nat.decLe" "leb" fv ar w eq_refl Hg Hn) as [-> (x & y & r0 & Hfd & Hxy)].
      exact (spec_Nat_le p G B _ fT tT fv w x y r0 (or_intror eq_refl) Hbool Hg Hfd Hxy fv 2 w vs ws r g Hg).
    - destruct (binop_body "Nat.blt" "ltb" fv ar w eq_refl Hg Hn) as [-> (x & y & r0 & Hfd & Hxy)].
      exact (spec_Nat_lt p G B _ fT tT fv w x y r0 (or_introl eq_refl) Hbool Hg Hfd Hxy fv 2 w vs ws r g Hg).
    - destruct (binop_body "Nat.decLt" "ltb" fv ar w eq_refl Hg Hn) as [-> (x & y & r0 & Hfd & Hxy)].
      exact (spec_Nat_lt p G B _ fT tT fv w x y r0 (or_intror eq_refl) Hbool Hg Hfd Hxy fv 2 w vs ws r g Hg).
    - destruct (binop_body "Nat.land" "land" fv ar w eq_refl Hg Hn) as [-> (x & y & r0 & Hfd & Hxy)].
      exact (spec_Nat_land p G B fv w x y r0 Hg Hfd Hxy fv 2 w vs ws r g Hg).
    - destruct (binop_body "Nat.lor" "lor" fv ar w eq_refl Hg Hn) as [-> (x & y & r0 & Hfd & Hxy)].
      exact (spec_Nat_lor p G B fv w x y r0 Hg Hfd Hxy fv 2 w vs ws r g Hg).
    - destruct (binop_body "Nat.xor" "lxor" fv ar w eq_refl Hg Hn) as [-> (x & y & r0 & Hfd & Hxy)].
      exact (spec_Nat_xor p G B fv w x y r0 Hg Hfd Hxy fv 2 w vs ws r g Hg).
    - destruct (binop_body "Nat.shiftLeft" "lsl" fv ar w eq_refl Hg Hn) as [-> (x & y & r0 & Hfd & Hxy)].
      exact (spec_Nat_shiftLeft p G B fv w x y r0 Hg Hfd Hxy fv 2 w vs ws r g Hg).
    - destruct (binop_body "Nat.shiftRight" "lsr" fv ar w eq_refl Hg Hn) as [-> (x & y & r0 & Hfd & Hxy)].
      exact (spec_Nat_shiftRight p G B fv w x y r0 Hg Hfd Hxy fv 2 w vs ws r g Hg).
  Qed.

  Theorem nat_builtins_spec :
    (exists fT tT, bool_ok p fT tT) ->
    (forall f fv ar w, lookup (g_globals G) f = Some (GFun fv ar w) ->
                       ip_decl (CEval.P p) f = None -> In f nat_builtins) ->
    forall f, ip_decl (CEval.P p) f = None -> builtin_spec p G B f.
  Proof.
    intros Hbool Hin f Hn fv ar w vs ws r g Hg.
    exact (nat_builtin_spec_In Hbool f (Hin _ _ _ _ Hg Hn) Hn fv ar w vs ws r g Hg).
  Qed.

  (** The fixed-width builtins whose specification is proved: [add], [mul],
      the conversions from [Nat], and the comparisons. *)
  Definition uint_builtins : list string :=
    ["UInt8.add"; "UInt8.mul"; "UInt8.ofNat"; "UInt8.ofNatLCNF"; "UInt8.ofNatTruncate"; "Nat.toUInt8"; "UInt16.add"; "UInt16.mul"; "UInt16.ofNat"; "UInt16.ofNatLCNF"; "UInt16.ofNatTruncate"; "Nat.toUInt16"; "UInt32.add"; "UInt32.mul"; "UInt32.ofNat"; "UInt32.ofNatLCNF"; "UInt32.ofNatTruncate"; "Nat.toUInt32"; "UInt64.add"; "UInt64.mul"; "UInt64.ofNat"; "UInt64.ofNatLCNF"; "UInt64.ofNatTruncate"; "Nat.toUInt64"; "USize.add"; "USize.mul"; "USize.ofNat"; "USize.ofNatLCNF"; "USize.ofNatTruncate"; "Nat.toUSize"; "UInt8.decEq"; "UInt8.beq"; "UInt8.decLt"; "UInt8.blt"; "UInt8.decLe"; "UInt8.ble"; "UInt16.decEq"; "UInt16.beq"; "UInt16.decLt"; "UInt16.blt"; "UInt16.decLe"; "UInt16.ble"; "UInt32.decEq"; "UInt32.beq"; "UInt32.decLt"; "UInt32.blt"; "UInt32.decLe"; "UInt32.ble"; "UInt64.decEq"; "UInt64.beq"; "UInt64.decLt"; "UInt64.blt"; "UInt64.decLe"; "UInt64.ble"; "USize.decEq"; "USize.beq"; "USize.decLt"; "USize.blt"; "USize.decLe"; "USize.ble"].

  Definition proved_builtins : list string := nat_builtins ++ uint_builtins.

  Lemma builtin_spec_In :
    (exists fT tT, bool_ok p fT tT) ->
    forall f, In f proved_builtins -> ip_decl (CEval.P p) f = None -> builtin_spec p G B f.
  Proof.
    intros Hbool f Hf Hn. apply in_app_or in Hf as [Hf | Hf].
    - exact (nat_builtin_spec_In Hbool f Hf Hn).
    - unfold uint_builtins in Hf.
      repeat (destruct Hf as [Hf | Hf]; [subst f |]); [.. | destruct Hf].
      + apply (spec_tr_masked "UInt8.add" "add" 8 N.add PrimInt63.add);
          [reflexivity | reflexivity | reflexivity | reflexivity | reflexivity |
           apply hop_add_masked; reflexivity | reflexivity | exact Hn].
      + apply (spec_tr_masked "UInt8.mul" "mul" 8 N.mul PrimInt63.mul);
          [reflexivity | reflexivity | reflexivity | reflexivity | reflexivity |
           apply hop_mul_masked; reflexivity | reflexivity | exact Hn].
      + apply (spec_tr_ofNat_masked "UInt8.ofNat" 8);
          [reflexivity | reflexivity | reflexivity | reflexivity | exact Hn].
      + apply (spec_tr_ofNat_masked "UInt8.ofNatLCNF" 8);
          [reflexivity | reflexivity | reflexivity | reflexivity | exact Hn].
      + apply (spec_tr_ofNat_masked "UInt8.ofNatTruncate" 8);
          [reflexivity | reflexivity | reflexivity | reflexivity | exact Hn].
      + apply (spec_tr_ofNat_masked "Nat.toUInt8" 8);
          [reflexivity | reflexivity | reflexivity | reflexivity | exact Hn].
      + apply (spec_tr_masked "UInt16.add" "add" 16 N.add PrimInt63.add);
          [reflexivity | reflexivity | reflexivity | reflexivity | reflexivity |
           apply hop_add_masked; reflexivity | reflexivity | exact Hn].
      + apply (spec_tr_masked "UInt16.mul" "mul" 16 N.mul PrimInt63.mul);
          [reflexivity | reflexivity | reflexivity | reflexivity | reflexivity |
           apply hop_mul_masked; reflexivity | reflexivity | exact Hn].
      + apply (spec_tr_ofNat_masked "UInt16.ofNat" 16);
          [reflexivity | reflexivity | reflexivity | reflexivity | exact Hn].
      + apply (spec_tr_ofNat_masked "UInt16.ofNatLCNF" 16);
          [reflexivity | reflexivity | reflexivity | reflexivity | exact Hn].
      + apply (spec_tr_ofNat_masked "UInt16.ofNatTruncate" 16);
          [reflexivity | reflexivity | reflexivity | reflexivity | exact Hn].
      + apply (spec_tr_ofNat_masked "Nat.toUInt16" 16);
          [reflexivity | reflexivity | reflexivity | reflexivity | exact Hn].
      + apply (spec_tr_masked "UInt32.add" "add" 32 N.add PrimInt63.add);
          [reflexivity | reflexivity | reflexivity | reflexivity | reflexivity |
           apply hop_add_masked; reflexivity | reflexivity | exact Hn].
      + apply (spec_tr_masked "UInt32.mul" "mul" 32 N.mul PrimInt63.mul);
          [reflexivity | reflexivity | reflexivity | reflexivity | reflexivity |
           apply hop_mul_masked; reflexivity | reflexivity | exact Hn].
      + apply (spec_tr_ofNat_masked "UInt32.ofNat" 32);
          [reflexivity | reflexivity | reflexivity | reflexivity | exact Hn].
      + apply (spec_tr_ofNat_masked "UInt32.ofNatLCNF" 32);
          [reflexivity | reflexivity | reflexivity | reflexivity | exact Hn].
      + apply (spec_tr_ofNat_masked "UInt32.ofNatTruncate" 32);
          [reflexivity | reflexivity | reflexivity | reflexivity | exact Hn].
      + apply (spec_tr_ofNat_masked "Nat.toUInt32" 32);
          [reflexivity | reflexivity | reflexivity | reflexivity | exact Hn].
      + apply (spec_tr_wide "UInt64.add" "add" 64 N.add PrimInt63.add);
          [reflexivity | reflexivity | discriminate | reflexivity | reflexivity |
           exact hop_add_wide | reflexivity | exact Hn].
      + apply (spec_tr_wide "UInt64.mul" "mul" 64 N.mul PrimInt63.mul);
          [reflexivity | reflexivity | discriminate | reflexivity | reflexivity |
           exact hop_mul_wide | reflexivity | exact Hn].
      + apply (spec_tr_ofNat_wide "UInt64.ofNat" 64);
          [reflexivity | reflexivity | discriminate | reflexivity | exact Hn].
      + apply (spec_tr_ofNat_wide "UInt64.ofNatLCNF" 64);
          [reflexivity | reflexivity | discriminate | reflexivity | exact Hn].
      + apply (spec_tr_ofNat_wide "UInt64.ofNatTruncate" 64);
          [reflexivity | reflexivity | discriminate | reflexivity | exact Hn].
      + apply (spec_tr_ofNat_wide "Nat.toUInt64" 64);
          [reflexivity | reflexivity | discriminate | reflexivity | exact Hn].
      + apply (spec_tr_wide "USize.add" "add" 64 N.add PrimInt63.add);
          [reflexivity | reflexivity | discriminate | reflexivity | reflexivity |
           exact hop_add_wide | reflexivity | exact Hn].
      + apply (spec_tr_wide "USize.mul" "mul" 64 N.mul PrimInt63.mul);
          [reflexivity | reflexivity | discriminate | reflexivity | reflexivity |
           exact hop_mul_wide | reflexivity | exact Hn].
      + apply (spec_tr_ofNat_wide "USize.ofNat" 64);
          [reflexivity | reflexivity | discriminate | reflexivity | exact Hn].
      + apply (spec_tr_ofNat_wide "USize.ofNatLCNF" 64);
          [reflexivity | reflexivity | discriminate | reflexivity | exact Hn].
      + apply (spec_tr_ofNat_wide "USize.ofNatTruncate" 64);
          [reflexivity | reflexivity | discriminate | reflexivity | exact Hn].
      + apply (spec_tr_ofNat_wide "Nat.toUSize" 64);
          [reflexivity | reflexivity | discriminate | reflexivity | exact Hn].
      + apply (spec_tr_cmp "UInt8.decEq" "eqb" N.eqb PrimInt63.eqb);
          [reflexivity | reflexivity | reflexivity | reflexivity | exact of_Z_eqb | reflexivity | exact Hn | exact Hbool].
      + apply (spec_tr_cmp "UInt8.beq" "eqb" N.eqb PrimInt63.eqb);
          [reflexivity | reflexivity | reflexivity | reflexivity | exact of_Z_eqb | reflexivity | exact Hn | exact Hbool].
      + apply (spec_tr_cmp "UInt8.decLt" "ltb" N.ltb PrimInt63.ltb);
          [reflexivity | reflexivity | reflexivity | reflexivity | exact of_Z_ltb | reflexivity | exact Hn | exact Hbool].
      + apply (spec_tr_cmp "UInt8.blt" "ltb" N.ltb PrimInt63.ltb);
          [reflexivity | reflexivity | reflexivity | reflexivity | exact of_Z_ltb | reflexivity | exact Hn | exact Hbool].
      + apply (spec_tr_cmp "UInt8.decLe" "leb" N.leb PrimInt63.leb);
          [reflexivity | reflexivity | reflexivity | reflexivity | exact of_Z_leb | reflexivity | exact Hn | exact Hbool].
      + apply (spec_tr_cmp "UInt8.ble" "leb" N.leb PrimInt63.leb);
          [reflexivity | reflexivity | reflexivity | reflexivity | exact of_Z_leb | reflexivity | exact Hn | exact Hbool].
      + apply (spec_tr_cmp "UInt16.decEq" "eqb" N.eqb PrimInt63.eqb);
          [reflexivity | reflexivity | reflexivity | reflexivity | exact of_Z_eqb | reflexivity | exact Hn | exact Hbool].
      + apply (spec_tr_cmp "UInt16.beq" "eqb" N.eqb PrimInt63.eqb);
          [reflexivity | reflexivity | reflexivity | reflexivity | exact of_Z_eqb | reflexivity | exact Hn | exact Hbool].
      + apply (spec_tr_cmp "UInt16.decLt" "ltb" N.ltb PrimInt63.ltb);
          [reflexivity | reflexivity | reflexivity | reflexivity | exact of_Z_ltb | reflexivity | exact Hn | exact Hbool].
      + apply (spec_tr_cmp "UInt16.blt" "ltb" N.ltb PrimInt63.ltb);
          [reflexivity | reflexivity | reflexivity | reflexivity | exact of_Z_ltb | reflexivity | exact Hn | exact Hbool].
      + apply (spec_tr_cmp "UInt16.decLe" "leb" N.leb PrimInt63.leb);
          [reflexivity | reflexivity | reflexivity | reflexivity | exact of_Z_leb | reflexivity | exact Hn | exact Hbool].
      + apply (spec_tr_cmp "UInt16.ble" "leb" N.leb PrimInt63.leb);
          [reflexivity | reflexivity | reflexivity | reflexivity | exact of_Z_leb | reflexivity | exact Hn | exact Hbool].
      + apply (spec_tr_cmp "UInt32.decEq" "eqb" N.eqb PrimInt63.eqb);
          [reflexivity | reflexivity | reflexivity | reflexivity | exact of_Z_eqb | reflexivity | exact Hn | exact Hbool].
      + apply (spec_tr_cmp "UInt32.beq" "eqb" N.eqb PrimInt63.eqb);
          [reflexivity | reflexivity | reflexivity | reflexivity | exact of_Z_eqb | reflexivity | exact Hn | exact Hbool].
      + apply (spec_tr_cmp "UInt32.decLt" "ltb" N.ltb PrimInt63.ltb);
          [reflexivity | reflexivity | reflexivity | reflexivity | exact of_Z_ltb | reflexivity | exact Hn | exact Hbool].
      + apply (spec_tr_cmp "UInt32.blt" "ltb" N.ltb PrimInt63.ltb);
          [reflexivity | reflexivity | reflexivity | reflexivity | exact of_Z_ltb | reflexivity | exact Hn | exact Hbool].
      + apply (spec_tr_cmp "UInt32.decLe" "leb" N.leb PrimInt63.leb);
          [reflexivity | reflexivity | reflexivity | reflexivity | exact of_Z_leb | reflexivity | exact Hn | exact Hbool].
      + apply (spec_tr_cmp "UInt32.ble" "leb" N.leb PrimInt63.leb);
          [reflexivity | reflexivity | reflexivity | reflexivity | exact of_Z_leb | reflexivity | exact Hn | exact Hbool].
      + apply (spec_tr_cmp "UInt64.decEq" "eqb" N.eqb PrimInt63.eqb);
          [reflexivity | reflexivity | reflexivity | reflexivity | exact of_Z_eqb | reflexivity | exact Hn | exact Hbool].
      + apply (spec_tr_cmp "UInt64.beq" "eqb" N.eqb PrimInt63.eqb);
          [reflexivity | reflexivity | reflexivity | reflexivity | exact of_Z_eqb | reflexivity | exact Hn | exact Hbool].
      + apply (spec_tr_cmp "UInt64.decLt" "ltb" N.ltb PrimInt63.ltb);
          [reflexivity | reflexivity | reflexivity | reflexivity | exact of_Z_ltb | reflexivity | exact Hn | exact Hbool].
      + apply (spec_tr_cmp "UInt64.blt" "ltb" N.ltb PrimInt63.ltb);
          [reflexivity | reflexivity | reflexivity | reflexivity | exact of_Z_ltb | reflexivity | exact Hn | exact Hbool].
      + apply (spec_tr_cmp "UInt64.decLe" "leb" N.leb PrimInt63.leb);
          [reflexivity | reflexivity | reflexivity | reflexivity | exact of_Z_leb | reflexivity | exact Hn | exact Hbool].
      + apply (spec_tr_cmp "UInt64.ble" "leb" N.leb PrimInt63.leb);
          [reflexivity | reflexivity | reflexivity | reflexivity | exact of_Z_leb | reflexivity | exact Hn | exact Hbool].
      + apply (spec_tr_cmp "USize.decEq" "eqb" N.eqb PrimInt63.eqb);
          [reflexivity | reflexivity | reflexivity | reflexivity | exact of_Z_eqb | reflexivity | exact Hn | exact Hbool].
      + apply (spec_tr_cmp "USize.beq" "eqb" N.eqb PrimInt63.eqb);
          [reflexivity | reflexivity | reflexivity | reflexivity | exact of_Z_eqb | reflexivity | exact Hn | exact Hbool].
      + apply (spec_tr_cmp "USize.decLt" "ltb" N.ltb PrimInt63.ltb);
          [reflexivity | reflexivity | reflexivity | reflexivity | exact of_Z_ltb | reflexivity | exact Hn | exact Hbool].
      + apply (spec_tr_cmp "USize.blt" "ltb" N.ltb PrimInt63.ltb);
          [reflexivity | reflexivity | reflexivity | reflexivity | exact of_Z_ltb | reflexivity | exact Hn | exact Hbool].
      + apply (spec_tr_cmp "USize.decLe" "leb" N.leb PrimInt63.leb);
          [reflexivity | reflexivity | reflexivity | reflexivity | exact of_Z_leb | reflexivity | exact Hn | exact Hbool].
      + apply (spec_tr_cmp "USize.ble" "leb" N.leb PrimInt63.leb);
          [reflexivity | reflexivity | reflexivity | reflexivity | exact of_Z_leb | reflexivity | exact Hn | exact Hbool].
  Qed.

  Theorem proved_builtins_spec :
    (exists fT tT, bool_ok p fT tT) ->
    (forall f fv ar w, lookup (g_globals G) f = Some (GFun fv ar w) ->
                       ip_decl (CEval.P p) f = None -> In f proved_builtins) ->
    forall f, ip_decl (CEval.P p) f = None -> builtin_spec p G B f.
  Proof.
    intros Hbool Hin f Hn fv ar w vs ws r g Hg.
    exact (builtin_spec_In Hbool f (Hin _ _ _ _ Hg Hn) Hn fv ar w vs ws r g Hg).
  Qed.
End FromTranslation.

(** ** The main theorem for programs whose builtins are [Nat] builtins

    [H_builtins] is replaced by [builtin_facts] (a fact about the output of
    the translation, as [tr_facts]), the presence of the [Bool] tags, and the
    condition that every builtin called is one of [nat_builtins]. *)

Theorem lambdapure_to_anf_correct_nat (p : program) (G : genv) (B : fundefs) env e prs main fuel v :
  wf_prog p = true ->
  to_anf p = inr ((env, e), prs) ->
  e = Efun B main ->
  tr_facts p G B main ->
  builtin_facts p G B ->
  (exists fT tT, bool_ok p fT tT) ->
  (forall f fv ar w, lookup (g_globals G) f = Some (GFun fv ar w) ->
                     ip_decl (CEval.P p) f = None -> In f nat_builtins) ->
  ceval_prog fuel p = Ok v ->
  exists v' k, bstep_e (pr p) (cenv p) (M.empty _) e v' k /\ V (cd p) G B v v'.
Proof.
  intros Hwf Hto He Htf Hbf Hbool Hin Hrun.
  assert (Hinds : inds_ok (cd p) = true).
  { unfold wf_prog in Hwf. apply andb_prop in Hwf as [_ Hwf]. exact Hwf. }
  pose proof (proj1 Htf) as Hcd.
  exact (lambdapure_to_anf_correct_spec p G B env e prs main fuel v Hwf Hto He Htf
           (nat_builtins_spec p G B Hcd Hinds Hbf Hbool Hin) Hrun).
Qed.

Theorem lambdapure_to_anf_correct_builtins (p : program) (G : genv) (B : fundefs) env e prs main fuel v :
  wf_prog p = true ->
  to_anf p = inr ((env, e), prs) ->
  e = Efun B main ->
  tr_facts p G B main ->
  builtin_facts p G B ->
  (exists fT tT, bool_ok p fT tT) ->
  (forall f fv ar w, lookup (g_globals G) f = Some (GFun fv ar w) ->
                     ip_decl (CEval.P p) f = None -> In f proved_builtins) ->
  ceval_prog fuel p = Ok v ->
  exists v' k, bstep_e (pr p) (cenv p) (M.empty _) e v' k /\ V (cd p) G B v v'.
Proof.
  intros Hwf Hto He Htf Hbf Hbool Hin Hrun.
  assert (Hinds : inds_ok (cd p) = true).
  { unfold wf_prog in Hwf. apply andb_prop in Hwf as [_ Hwf]. exact Hwf. }
  pose proof (proj1 Htf) as Hcd.
  exact (lambdapure_to_anf_correct_spec p G B env e prs main fuel v Hwf Hto He Htf
           (proved_builtins_spec p G B Hcd Hinds Hbf Hbool Hin) Hrun).
Qed.
