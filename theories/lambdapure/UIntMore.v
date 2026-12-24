(** * Fixed-width builtins with the range condition
    [builtin_spec] for [UInt8.sub], [UInt8.div], [UInt8.xor],
    [UInt8/16/32.toNat] (which need the arguments below [2^w]: [kguard] of
    the checked interpreter), [USize.sub] and [UInt64.shiftLeft] (which do
    not). *)
From Stdlib Require Import List NArith ZArith Bool Lia Uint63.
From MetaRocq.Utils Require Import bytestring.
From CertiRocq.LambdaANF Require Import term eval.
From Peregrine.lambdapure Require Import Syntax Eval ToANF CEval Correct Builtins BuiltinsMore.

Import ListNotations.
Local Open Scope bs_scope.

(** ** The range condition *)

Lemma kprim_guard f ar gi g vs r :
  impurePrims f = Some (ar, gi) -> kprim f = Some (ar, g) -> g vs = Some r ->
  kguard f vs (gi (map erase vs)) = true.
Proof.
  intros Himp Hk Hg. unfold kprim in Hk. rewrite Himp in Hk.
  pose proof (f_equal (fun o : option (nat * (list kval -> option kval)) =>
                         match o with Some q => snd q | None => fun _ => None end) Hk) as Hg2.
  cbv beta iota delta [snd] in Hg2. subst g. cbv beta in Hg.
  destruct (kguard f vs (gi (map erase vs))); [reflexivity | discriminate Hg].
Qed.

Lemma kguard_uint f w vs r :
  uint_arg_width f = Some w -> kguard f vs r = true -> forallb (below_w w) vs = true.
Proof. intros Hw H. unfold kguard in H. rewrite Hw in H. apply andb_prop in H as [_ H]. exact H. Qed.

(** [kprim_nat2] with the range condition. *)
Lemma kprim_nat2_g f F w g a b r :
  uint_arg_width f = Some w ->
  impurePrims f = Some (nat2 F) -> kprim f = Some (2, g) -> g [a; b] = Some r ->
  exists x y, a = KNum x /\ b = KNum y /\ CEval.small x = true /\ CEval.small y = true /\
    (x < 2 ^ w)%N /\ (y < 2 ^ w)%N /\
    (if bool_builtin f then
       match F x y with INum m => if N.ltb m 2 then Some (KEnum "Bool" m) else None | _ => None end
     else rekind (F x y)) = Some r.
Proof.
  intros Hw Himp Hk Hg.
  pose proof (kprim_guard _ _ _ _ _ _ Himp Hk Hg) as Hgd. apply (kguard_uint _ _ _ _ Hw) in Hgd.
  destruct (kprim_nat2 _ _ _ _ _ _ Himp Hk Hg) as (x & y & -> & -> & Hx & Hy & Hr).
  cbn [forallb below_w] in Hgd. apply andb_prop in Hgd as [Hx' Hgd]. apply andb_prop in Hgd as [Hy' _].
  apply N.ltb_lt in Hx', Hy'. exists x, y. auto 10.
Qed.

Lemma kprim_nat1_g f F w g a r :
  uint_arg_width f = Some w ->
  impurePrims f = Some (nat1 F) -> kprim f = Some (1, g) -> g [a] = Some r ->
  exists x, a = KNum x /\ CEval.small x = true /\ (x < 2 ^ w)%N /\
    (if bool_builtin f then
       match F x with INum m => if N.ltb m 2 then Some (KEnum "Bool" m) else None | _ => None end
     else rekind (F x)) = Some r.
Proof.
  intros Hw Himp Hk Hg.
  pose proof (kprim_guard _ _ _ _ _ _ Himp Hk Hg) as Hgd. apply (kguard_uint _ _ _ _ Hw) in Hgd.
  destruct (kprim_nat1 _ _ _ _ _ Himp Hk Hg) as (x & -> & Hx & Hr).
  cbn [forallb below_w] in Hgd. apply andb_prop in Hgd as [Hx' _].
  apply N.ltb_lt in Hx'. exists x. auto.
Qed.

(** ** Arithmetic *)

Lemma ndiv_le' a b : (a / b <= a)%N.
Proof.
  destruct (N.eq_dec b 0) as [-> | Hb]; [rewrite N.div_0_r; lia |].
  apply N.Div0.div_le_upper_bound. nia.
Qed.

Lemma pow2_63_divides w : (63 <= w)%N -> (2 ^ 63 | 2 ^ Z.of_N w)%Z.
Proof.
  intros Hw. exists (2 ^ (Z.of_N w - 63))%Z. rewrite <- Z.pow_add_r by lia. f_equal. lia.
Qed.

Lemma pow2_w_divides w : (w < 63)%N -> (2 ^ Z.of_N w | 2 ^ 63)%Z.
Proof.
  intros Hw. exists (2 ^ (63 - Z.of_N w))%Z. rewrite <- Z.pow_add_r by lia. f_equal. lia.
Qed.

(** [UIntN.sub] for [w < 63]: [a + (2^w - b)] modulo [2^w], for [b <= 2^w]. *)
Lemma hop_sub_masked w a b : (w < 63)%N -> (a < 2 ^ 63)%N -> (b < 2 ^ 63)%N -> (b <= 2 ^ w)%N ->
  (to_Z (PrimInt63.sub (of_Z (Z.of_N a)) (of_Z (Z.of_N b))) mod 2 ^ Z.of_N w =
   Z.of_N (a + (2 ^ w - b)) mod 2 ^ Z.of_N w)%Z.
Proof.
  intros Hw Ha Hb Hbw. rewrite Uint63Axioms.sub_spec, !of_N_spec by assumption. rewrite wB63.
  change 9223372036854775808%Z with (2 ^ 63)%Z.
  rewrite (Z.mod_mod_divide _ _ _ (pow2_w_divides w Hw)).
  rewrite N2Z.inj_add, N2Z.inj_sub by exact Hbw. rewrite N2Z.inj_pow. cbn [Z.of_N Pos.of_succ_nat].
  replace (Z.of_N a + (2 ^ Z.of_N w - Z.of_N b))%Z with (Z.of_N a - Z.of_N b + 1 * 2 ^ Z.of_N w)%Z by ring.
  rewrite Z.mod_add by (apply Z.pow_nonzero; lia). reflexivity.
Qed.

(** [USize.sub]: [a + (2^64 - b)] modulo [2^63], for [b < 2^63]. *)
Lemma hop_sub_wide : forall a b, (a < 2 ^ 63)%N -> (b < 2 ^ 63)%N ->
  to_Z (PrimInt63.sub (of_Z (Z.of_N a)) (of_Z (Z.of_N b))) =
  (Z.of_N (a + (2 ^ 64 - b)) mod Uint63Axioms.wB)%Z.
Proof.
  intros a b Ha Hb. rewrite Uint63Axioms.sub_spec, !of_N_spec by assumption. rewrite wB63.
  assert (E : Z.of_N (a + (2 ^ 64 - b)) = (Z.of_N a - Z.of_N b + 2 * 9223372036854775808)%Z).
  { change (2 ^ 64)%N with 18446744073709551616%N. rewrite N63 in Hb. lia. }
  rewrite E. rewrite Z.mod_add by lia. reflexivity.
Qed.

Lemma lxor_lt w a b : (a < 2 ^ w)%N -> (b < 2 ^ w)%N -> (N.lxor a b < 2 ^ w)%N.
Proof.
  intros Ha Hb.
  assert (E : (N.lxor a b = N.lxor a b mod 2 ^ w)%N).
  { rewrite <- N.land_ones. apply N.bits_inj. intros i.
    rewrite N.land_spec, N.lxor_spec.
    destruct (N.lt_ge_cases i w) as [Hi | Hi].
    - rewrite N.ones_spec_low by exact Hi. rewrite andb_true_r. reflexivity.
    - rewrite N.ones_spec_high by exact Hi. rewrite andb_false_r.
      rewrite <- (N.mod_small a (2 ^ w)) by exact Ha. rewrite <- (N.mod_small b (2 ^ w)) by exact Hb.
      rewrite !N.mod_pow2_bits_high by exact Hi. reflexivity. }
  rewrite E. apply N.mod_lt. apply N.pow_nonzero. lia.
Qed.

(** ** Specifications *)

Section UIntG.
  Variables (p : program) (G : genv) (B : fundefs).

  (** A binary fixed-width builtin implemented by one primitive operation,
      with arguments below [2^w]. *)
  Lemma spec_uint_bin_g f o w (opN : N -> N -> N) (op63 : PrimInt63.int -> PrimInt63.int -> PrimInt63.int)
        fv w' x y r0 :
    impurePrims f = Some (u2 w opN) -> bool_builtin f = false -> uint_arg_width f = Some w ->
    (forall fT tT, M.get (pop o) (lp_prims fT tT) = Some (prim_impl fT tT o)) ->
    (forall fT tT, prim_impl fT tT o = prim_bin (fun a b => vint (op63 a b))) ->
    (forall a b, (a < 2 ^ 63)%N -> (b < 2 ^ 63)%N -> (a < 2 ^ w)%N -> (b < 2 ^ w)%N ->
       (opN a b mod 2 ^ w < 2 ^ 63)%N ->
       op63 (of_Z (Z.of_N a)) (of_Z (Z.of_N b)) = of_Z (Z.of_N (opN a b mod 2 ^ w))) ->
    lookup (g_globals G) f = Some (GFun fv 2 w') ->
    find_def fv B = Some (ft 2, [x; y], Eprim r0 (pop o) [x; y] (Ehalt r0)) ->
    x <> y ->
    builtin_spec p G B f.
  Proof.
    intros Himp Hbb Hw Hget Himpl Hop Hglob Hfd Hxy fv' ar w'' vs ws r g Hg Hk HF Hl Hgv.
    rewrite Hglob in Hg. injection Hg as <- <- <-.
    destruct vs as [| a [| b [|]]]; try (simpl in Hl; discriminate Hl).
    destruct ws as [| wa [| wb [|]]]; try (apply Forall2_length' in HF; discriminate HF).
    apply Forall2_2 in HF as [Ha Hb].
    destruct (kprim_nat2_g _ _ _ _ _ _ _ Hw Himp Hk Hgv) as (xa & ya & -> & -> & Hxa & Hya & Hxw & Hyw & Hr).
    rewrite Hbb in Hr.
    change ((if N.ltb (opN xa ya mod 2 ^ w) (2 ^ 63) then Some (KNum (opN xa ya mod 2 ^ w)) else None)
            = Some r) in Hr.
    destruct (N.ltb (opN xa ya mod 2 ^ w) (2 ^ 63)) eqn:Es; [| discriminate Hr].
    injection Hr as <-.
    apply V_KNum_inv in Ha as [-> _]. apply V_KNum_inv in Hb as [-> _].
    unfold CEval.small in Hxa, Hya. apply N.ltb_lt in Hxa, Hya.
    exists [x; y], (Eprim r0 (pop o) [x; y] (Ehalt r0)).
    eexists. exists (num_val (opN xa ya mod 2 ^ w)). eexists.
    split; [exact Hfd |]. split; [reflexivity |]. split.
    - eapply BStep_prim; [| apply (pr_get p o Hget) | | reflexivity | apply BStep_halt; apply M.gss].
      + cbn [get_list]. getset. reflexivity.
      + rewrite Himpl. unfold num_val, prim_int. cbn.
        rewrite Hop by (try assumption; apply N.ltb_lt; exact Es). reflexivity.
    - apply V_num. exact Es.
  Qed.

  (** A binary fixed-width builtin of width [w < 63] ([masked]), with
      arguments below [2^w]. *)
  Lemma spec_uint_masked_g f o w (opN : N -> N -> N) (op63 : PrimInt63.int -> PrimInt63.int -> PrimInt63.int)
        fv w' x y t m r0 :
    impurePrims f = Some (u2 w opN) ->
    bool_builtin f = false -> (w < 63)%N -> uint_arg_width f = Some w ->
    (forall fT tT, M.get (pop o) (lp_prims fT tT) = Some (prim_impl fT tT o)) ->
    (forall fT tT, prim_impl fT tT o = prim_bin (fun a b => vint (op63 a b))) ->
    (forall a b, (a < 2 ^ 63)%N -> (b < 2 ^ 63)%N -> (a < 2 ^ w)%N -> (b < 2 ^ w)%N ->
       (to_Z (op63 (of_Z (Z.of_N a)) (of_Z (Z.of_N b))) mod 2 ^ Z.of_N w =
        Z.of_N (opN a b) mod 2 ^ Z.of_N w)%Z) ->
    lookup (g_globals G) f = Some (GFun fv 2 w') ->
    find_def fv B = Some (ft 2, [x; y],
      Eprim t (pop o) [x; y]
        (Eprim_val m (prim_int (Z.of_N (2 ^ w - 1))) (Eprim r0 (pop "land") [t; m] (Ehalt r0)))) ->
    x <> y -> t <> m ->
    builtin_spec p G B f.
  Proof.
    intros Himp Hbb Hw Hww Hget Himpl Hop Hglob Hfd Hxy Htm fv' ar w'' vs ws r g Hg Hk HF Hl Hgv.
    rewrite Hglob in Hg. injection Hg as <- <- <-.
    destruct vs as [| a [| b [|]]]; try (simpl in Hl; discriminate Hl).
    destruct ws as [| wa [| wb [|]]]; try (apply Forall2_length' in HF; discriminate HF).
    apply Forall2_2 in HF as [Ha Hb].
    destruct (kprim_nat2_g _ _ _ _ _ _ _ Hww Himp Hk Hgv) as (xa & ya & -> & -> & Hxa & Hya & Hxw & Hyw & Hr).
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
          rewrite (of_Z_mod_pow _ _ _ Es' (Hop _ _ Hxa Hya Hxw Hyw) Hw). reflexivity.
    - apply V_num. exact Es.
  Qed.

  (** [UIntN.toNat]: the identity, with the argument below [2^w]. *)
  Lemma spec_toNat_g f w fv w' x :
    impurePrims f = Some (u1 w id) -> bool_builtin f = false -> uint_arg_width f = Some w ->
    lookup (g_globals G) f = Some (GFun fv 1 w') ->
    find_def fv B = Some (ft 1, [x], Ehalt x) ->
    builtin_spec p G B f.
  Proof.
    intros Himp Hbb Hw Hglob Hfd fv' ar w'' vs ws r g Hg Hk HF Hl Hgv.
    rewrite Hglob in Hg. injection Hg as <- <- <-.
    destruct vs as [| a [|]]; try (simpl in Hl; discriminate Hl).
    destruct ws as [| wa [|]]; try (apply Forall2_length' in HF; discriminate HF).
    inversion HF as [| ? ? ? ? Ha _]; subst.
    destruct (kprim_nat1_g _ _ _ _ _ _ Hw Himp Hk Hgv) as (xa & -> & Hxa & Hxw & Hr).
    rewrite Hbb in Hr. unfold id in Hr. rewrite N.mod_small in Hr by exact Hxw.
    change (rekind (INum xa)) with (if N.ltb xa (2 ^ 63) then Some (KNum xa) else None) in Hr.
    unfold CEval.small in Hxa. rewrite Hxa in Hr. injection Hr as <-.
    exists [x], (Ehalt x), (M.set x wa (def_funs B B (M.empty _) (M.empty _))), wa, 0.
    split; [exact Hfd |]. split; [reflexivity |]. split.
    - apply BStep_halt. apply M.gss.
    - exact Ha.
  Qed.
End UIntG.

(** [UInt64.shiftLeft]: [lsl] in 63 bits computes the shift modulo [2^64]
    when the result is below [2^63]. *)
Lemma hop_lsl a k : (a < 2 ^ 63)%N -> (k < 2 ^ 63)%N -> (N.shiftl a k mod 2 ^ 64 < 2 ^ 63)%N ->
  PrimInt63.lsl (of_Z (Z.of_N a)) (of_Z (Z.of_N k)) = of_Z (Z.of_N (N.shiftl a k mod 2 ^ 64)).
Proof.
  intros Ha Hk H. apply to_Z_inj. rewrite Uint63Axioms.lsl_spec, !of_N_spec by assumption.
  rewrite wB63. change 9223372036854775808%Z with (2 ^ 63)%Z.
  rewrite N.shiftl_mul_pow2 in *. rewrite N2Z.inj_mod, N2Z.inj_mul, !N2Z.inj_pow.
  rewrite N63 in H. apply N2Z.inj_lt in H. rewrite N2Z.inj_mod, N2Z.inj_mul, !N2Z.inj_pow in H.
  cbn [Z.of_N Pos.of_succ_nat] in *.
  assert (Hd : (2 ^ 63 | 2 ^ 64)%Z) by (exists 2%Z; reflexivity).
  rewrite <- (Z.mod_mod_divide _ _ _ Hd).
  apply Z.mod_small. split; [apply Z.mod_pos_bound; lia | lia].
Qed.

Section UIntShift.
  Variables (p : program) (G : genv) (B : fundefs).

  Lemma spec_shiftLeft64 fv w' x y wv b r0 :
    lookup (g_globals G) "UInt64.shiftLeft" = Some (GFun fv 2 w') ->
    find_def fv B = Some (ft 2, [x; y],
      Eprim_val wv (prim_int 64) (Eprim b (pop "mod") [y; wv] (Eprim r0 (pop "lsl") [x; b] (Ehalt r0)))) ->
    x <> y -> wv <> y -> wv <> x -> b <> x ->
    builtin_spec p G B "UInt64.shiftLeft".
  Proof.
    intros Hglob Hfd Hxy Hwy Hwx Hbx fv' ar w'' vs ws r g Hg Hk HF Hl Hgv.
    rewrite Hglob in Hg. injection Hg as <- <- <-.
    destruct vs as [| a [| c [|]]]; try (simpl in Hl; discriminate Hl).
    destruct ws as [| wa [| wc [|]]]; try (apply Forall2_length' in HF; discriminate HF).
    apply Forall2_2 in HF as [Ha Hc].
    assert (Himp : impurePrims "UInt64.shiftLeft" = Some (u2 64 (fun a b => N.shiftl a (N.modulo b 64)))) by reflexivity.
    destruct (kprim_nat2 _ _ _ _ _ _ Himp Hk Hgv) as (xa & ya & -> & -> & Hxa & Hya & Hr).
    cbn [bool_builtin] in Hr.
    change ((if N.ltb (N.shiftl xa (ya mod 64) mod 2 ^ 64) (2 ^ 63)
             then Some (KNum (N.shiftl xa (ya mod 64) mod 2 ^ 64)) else None) = Some r) in Hr.
    destruct (N.ltb (N.shiftl xa (ya mod 64) mod 2 ^ 64) (2 ^ 63)) eqn:Es; [| discriminate Hr].
    injection Hr as <-.
    apply V_KNum_inv in Ha as [-> _]. apply V_KNum_inv in Hc as [-> _].
    unfold CEval.small in Hxa, Hya. apply N.ltb_lt in Hxa, Hya.
    pose proof Es as Es'. apply N.ltb_lt in Es'.
    assert (Hm : (ya mod 64 < 64)%N) by (apply N.mod_lt; lia).
    eexists [x; y], _. eexists. exists (num_val (N.shiftl xa (ya mod 64) mod 2 ^ 64)). eexists.
    split; [exact Hfd |]. split; [reflexivity |]. split.
    - eapply BStep_prim_val; [reflexivity |].
      eapply BStep_prim with (v := num_val (ya mod 64));
        [| apply (pr_get p "mod" (fun _ _ => eq_refl)) | | reflexivity |].
      + cbn [get_list]. getset. reflexivity.
      + change (Vprim (prim_int 64)) with (num_val 64). unfold num_val, prim_int. cbn -[of_Z Z.of_N].
        rewrite of_Z_mod by lia. reflexivity.
      + eapply BStep_prim with (v := num_val (N.shiftl xa (ya mod 64) mod 2 ^ 64));
          [| apply (pr_get p "lsl" (fun _ _ => eq_refl)) | | reflexivity | apply BStep_halt; apply M.gss].
        * cbn [get_list]. getset. reflexivity.
        * cbn [prim_impl]. unfold num_val, prim_int. cbn.
          rewrite hop_lsl by lia. reflexivity.
    - apply V_num. exact Es.
  Qed.
End UIntShift.

(** ** From the translation *)

Section UIntFromTranslation.
  Variables (p : program) (G : genv) (B : fundefs).
  Hypothesis Hcd : g_cd G = cd p.
  Hypothesis Hinds : inds_ok (cd p) = true.
  Hypothesis Hbf : builtin_facts p G B.

  Lemma spec_tr_masked_g f o w opN op63 :
    impurePrims f = Some (u2 w opN) -> bool_builtin f = false -> (w < 63)%N -> uint_arg_width f = Some w ->
    (forall fT tT, M.get (pop o) (lp_prims fT tT) = Some (prim_impl fT tT o)) ->
    (forall fT tT, prim_impl fT tT o = prim_bin (fun a b => vint (op63 a b))) ->
    (forall a b, (a < 2 ^ 63)%N -> (b < 2 ^ 63)%N -> (a < 2 ^ w)%N -> (b < 2 ^ w)%N ->
       (to_Z (op63 (of_Z (Z.of_N a)) (of_Z (Z.of_N b))) mod 2 ^ Z.of_N w =
        Z.of_N (opN a b) mod 2 ^ Z.of_N w)%Z) ->
    scalar_builtin G f =
      Some (2, fun ps => match ps with [x; y] => masked o w [x; y] | _ => tfail "arity" end) ->
    ip_decl (CEval.P p) f = None ->
    builtin_spec p G B f.
  Proof.
    intros Himp Hbb Hw Hww Hget Himpl Hop Hsb Hn fv ar w' vs ws r g Hg.
    destruct (Hbf _ _ _ _ Hg Hn) as (L & ar' & mk & ps & b & s1 & s2 & Hbi & Hfd & Hlen & Hnd & Hlt & Hmk).
    rewrite (builtin_impl_scalar G L _ _ Hsb) in Hbi. injection Hbi as <- <-.
    destruct ps as [| x [| y [|]]]; try discriminate Hmk.
    simpl in Hlen. subst ar.
    unfold masked in Hmk. rewrite (proj2 (N.ltb_lt _ _) Hw) in Hmk.
    unfold tbind, fresh, tret in Hmk. injection Hmk as <- _.
    inversion Hnd as [| ? ? Hnx _]; subst.
    eapply (spec_uint_masked_g p G B f o w opN op63 fv w' x y s1 (Pos.succ s1) (Pos.succ (Pos.succ s1)));
      try eassumption.
    - intros ->. simpl in Hnx. tauto.
    - lia.
  Qed.

  Lemma spec_tr_bin_g f o w opN op63 :
    impurePrims f = Some (u2 w opN) -> bool_builtin f = false -> uint_arg_width f = Some w ->
    (forall fT tT, M.get (pop o) (lp_prims fT tT) = Some (prim_impl fT tT o)) ->
    (forall fT tT, prim_impl fT tT o = prim_bin (fun a b => vint (op63 a b))) ->
    (forall a b, (a < 2 ^ 63)%N -> (b < 2 ^ 63)%N -> (a < 2 ^ w)%N -> (b < 2 ^ w)%N ->
       (opN a b mod 2 ^ w < 2 ^ 63)%N ->
       op63 (of_Z (Z.of_N a)) (of_Z (Z.of_N b)) = of_Z (Z.of_N (opN a b mod 2 ^ w))) ->
    scalar_builtin G f =
      Some (2, fun ps => match ps with [x; y] => binop o [x; y] | _ => tfail "arity" end) ->
    ip_decl (CEval.P p) f = None ->
    builtin_spec p G B f.
  Proof.
    intros Himp Hbb Hw Hget Himpl Hop Hsb Hn fv ar w' vs ws r g Hg.
    destruct (binop_body p G B Hbf f o fv ar w' Hsb Hg Hn) as [-> (x & y & r0 & Hfd & Hxy)].
    exact (spec_uint_bin_g p G B f o w opN op63 fv w' x y r0 Himp Hbb Hw Hget Himpl Hop Hg Hfd Hxy
             fv 2 w' vs ws r g Hg).
  Qed.

  Lemma spec_tr_toNat_g f w :
    impurePrims f = Some (u1 w id) -> bool_builtin f = false -> uint_arg_width f = Some w ->
    scalar_builtin G f = Some (1, fun ps => match ps with [x] => tret (Ehalt x) | _ => tfail "arity" end) ->
    ip_decl (CEval.P p) f = None ->
    builtin_spec p G B f.
  Proof.
    intros Himp Hbb Hw Hsb Hn fv ar w' vs ws r g Hg.
    destruct (Hbf _ _ _ _ Hg Hn) as (L & ar' & mk & ps & b & s1 & s2 & Hbi & Hfd & Hlen & Hnd & Hlt & Hmk).
    rewrite (builtin_impl_scalar G L _ _ Hsb) in Hbi. injection Hbi as <- <-.
    destruct ps as [| x [|]]; try discriminate Hmk.
    simpl in Hlen. subst ar.
    unfold tret in Hmk. injection Hmk as <- _.
    exact (spec_toNat_g p G B f w fv w' x Himp Hbb Hw Hg Hfd fv 1 w' vs ws r g Hg).
  Qed.

  Lemma spec_tr_shiftLeft64 :
    ip_decl (CEval.P p) "UInt64.shiftLeft" = None -> builtin_spec p G B "UInt64.shiftLeft".
  Proof.
    intros Hn fv ar w' vs ws r g Hg.
    destruct (Hbf _ _ _ _ Hg Hn) as (L & ar' & mk & ps & b & s1 & s2 & Hbi & Hfd & Hlen & Hnd & Hlt & Hmk).
    assert (Hbi' : builtin_impl G L "UInt64.shiftLeft" = scalar_builtin G "UInt64.shiftLeft") by reflexivity.
    rewrite Hbi' in Hbi. cbn in Hbi. injection Hbi as <- <-.
    destruct ps as [| x [| y [|]]]; try discriminate Hmk.
    simpl in Hlen. subst ar.
    unfold masked, binop, tbind, fresh, tret in Hmk. cbn in Hmk. injection Hmk as <- _.
    inversion Hnd as [| ? ? Hnx Hnd']; subst. inversion Hlt as [| ? ? Hx Hlt']; subst.
    inversion Hlt' as [| ? ? Hy _]; subst.
    eapply (spec_shiftLeft64 p G B fv w' x y s1 (Pos.succ s1) (Pos.succ (Pos.succ s1))); try eassumption;
      try lia. intros ->. simpl in Hnx. tauto.
  Qed.

  (** The builtins of this file. *)
  Definition uint_more_builtins : list string :=
    ["UInt8.sub"; "UInt16.sub"; "UInt32.sub"; "UInt64.sub"; "USize.sub";
     "UInt8.div"; "UInt16.div"; "UInt32.div";
     "UInt8.xor"; "UInt16.xor"; "UInt32.xor";
     "UInt8.toNat"; "UInt16.toNat"; "UInt32.toNat";
     "UInt64.shiftLeft"].

  Lemma hop_div w a b : (a < 2 ^ 63)%N -> (b < 2 ^ 63)%N -> (a < 2 ^ w)%N -> (b < 2 ^ w)%N ->
    (N.div a b mod 2 ^ w < 2 ^ 63)%N ->
    PrimInt63.div (of_Z (Z.of_N a)) (of_Z (Z.of_N b)) = of_Z (Z.of_N (N.div a b mod 2 ^ w)).
  Proof.
    intros Ha Hb Haw Hbw _. pose proof (ndiv_le' a b) as Hle.
    rewrite N.mod_small by lia. apply of_Z_div; lia.
  Qed.

  Lemma hop_xor w a b : (a < 2 ^ 63)%N -> (b < 2 ^ 63)%N -> (a < 2 ^ w)%N -> (b < 2 ^ w)%N ->
    (N.lxor a b mod 2 ^ w < 2 ^ 63)%N ->
    PrimInt63.lxor (of_Z (Z.of_N a)) (of_Z (Z.of_N b)) = of_Z (Z.of_N (N.lxor a b mod 2 ^ w)).
  Proof.
    intros Ha Hb Haw Hbw H. rewrite N.mod_small in * by (apply lxor_lt; assumption).
    apply of_Z_lxor; assumption.
  Qed.

  Lemma uint_more_builtin_spec_In f :
    In f uint_more_builtins -> ip_decl (CEval.P p) f = None -> builtin_spec p G B f.
  Proof.
    intros Hf Hn. unfold uint_more_builtins in Hf.
    repeat (destruct Hf as [Hf | Hf]; [subst f |]); [.. | destruct Hf].
    - eapply spec_tr_masked_g with (o := "sub") (w := 8%N) (op63 := PrimInt63.sub);
        first [exact Hn | reflexivity | lia | intros; reflexivity | intros; apply hop_sub_masked; lia].
    - eapply spec_tr_masked_g with (o := "sub") (w := 16%N) (op63 := PrimInt63.sub);
        first [exact Hn | reflexivity | lia | intros; reflexivity | intros; apply hop_sub_masked; lia].
    - eapply spec_tr_masked_g with (o := "sub") (w := 32%N) (op63 := PrimInt63.sub);
        first [exact Hn | reflexivity | lia | intros; reflexivity | intros; apply hop_sub_masked; lia].
    - eapply spec_tr_wide with (o := "sub") (w := 64%N) (op63 := PrimInt63.sub);
        first [exact Hn | eassumption | reflexivity | lia | intros; reflexivity | exact hop_sub_wide].
    - eapply spec_tr_wide with (o := "sub") (w := 64%N) (op63 := PrimInt63.sub);
        first [exact Hn | eassumption | reflexivity | lia | intros; reflexivity | exact hop_sub_wide].
    - eapply spec_tr_bin_g with (o := "div") (w := 8%N) (op63 := PrimInt63.div);
        first [exact Hn | reflexivity | intros; reflexivity | intros; apply hop_div; assumption].
    - eapply spec_tr_bin_g with (o := "div") (w := 16%N) (op63 := PrimInt63.div);
        first [exact Hn | reflexivity | intros; reflexivity | intros; apply hop_div; assumption].
    - eapply spec_tr_bin_g with (o := "div") (w := 32%N) (op63 := PrimInt63.div);
        first [exact Hn | reflexivity | intros; reflexivity | intros; apply hop_div; assumption].
    - eapply spec_tr_bin_g with (o := "lxor") (w := 8%N) (op63 := PrimInt63.lxor);
        first [exact Hn | reflexivity | intros; reflexivity | intros; apply hop_xor; assumption].
    - eapply spec_tr_bin_g with (o := "lxor") (w := 16%N) (op63 := PrimInt63.lxor);
        first [exact Hn | reflexivity | intros; reflexivity | intros; apply hop_xor; assumption].
    - eapply spec_tr_bin_g with (o := "lxor") (w := 32%N) (op63 := PrimInt63.lxor);
        first [exact Hn | reflexivity | intros; reflexivity | intros; apply hop_xor; assumption].
    - eapply spec_tr_toNat_g with (w := 8%N); first [exact Hn | reflexivity].
    - eapply spec_tr_toNat_g with (w := 16%N); first [exact Hn | reflexivity].
    - eapply spec_tr_toNat_g with (w := 32%N); first [exact Hn | reflexivity].
    - apply spec_tr_shiftLeft64. exact Hn.
  Qed.
End UIntFromTranslation.
