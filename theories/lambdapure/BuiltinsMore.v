(** * More builtins

    [builtin_spec] for builtins of the exported corpus that are not in
    [proved_builtins] ([Builtins.v]) and whose λANF implementation computes
    the builtin of [Eval.v] on the values that the checked interpreter
    admits:
    * [UInt64.toNat], [USize.toNat]: the identity; [Eval.v] reduces modulo
      [2^64], which does not change a value below [2^63];
    * [UInt64.mod], [USize.mod]: the primitive [mod], as [UInt64.add];
    * [UInt8.ofBitVec] ... [USize.ofBitVec]: the identity on both sides;
    * [Char.ofNatAux]: the first argument, on both sides. *)

From Stdlib Require Import List NArith ZArith Bool Lia Uint63.
From MetaRocq.Utils Require Import bytestring.
From CertiRocq.LambdaANF Require Import term eval.
From Peregrine.lambdapure Require Import Syntax Eval ToANF CEval Correct Builtins.

Import ListNotations.
Local Open Scope bs_scope.

Lemma hop_mod_wide : forall a b, (a < 2 ^ 63)%N -> (b < 2 ^ 63)%N ->
  to_Z (PrimInt63.mod (of_Z (Z.of_N a)) (of_Z (Z.of_N b))) = (Z.of_N (N.modulo a b) mod Uint63Axioms.wB)%Z.
Proof.
  intros a b Ha Hb.
  assert (Hle : (N.modulo a b <= a)%N).
  { apply N.Div0.mod_le. }
  rewrite of_Z_mod by (try assumption; lia).
  rewrite of_N_spec by lia. rewrite wB63. rewrite N63 in Ha. apply eq_sym, Z.mod_small. lia.
Qed.

Section More.
  Variables (p : program) (G : genv) (B : fundefs).

  (** A builtin of one argument that is the identity in [Eval.v] and whose
      body is [Ehalt x]. *)
  Lemma spec_id1 f fv w' x :
    impurePrims f = Some (nat1 (fun a => INum a)) -> bool_builtin f = false ->
    lookup (g_globals G) f = Some (GFun fv 1 w') ->
    find_def fv B = Some (ft 1, [x], Ehalt x) ->
    builtin_spec p G B f.
  Proof.
    intros Himp Hbb Hglob Hfd fv' ar w'' vs ws r g Hg Hk HF Hl Hgv.
    rewrite Hglob in Hg. injection Hg as <- <- <-.
    destruct vs as [| a [|]]; try (simpl in Hl; discriminate Hl).
    destruct ws as [| wa [|]]; try (apply Forall2_length' in HF; discriminate HF).
    inversion HF as [| ? ? ? ? Ha _]; subst.
    destruct (kprim_nat1 _ _ _ _ _ Himp Hk Hgv) as (xa & -> & Hxa & Hr).
    rewrite Hbb in Hr.
    change ((if N.ltb xa (2 ^ 63) then Some (KNum xa) else None) = Some r) in Hr.
    destruct (N.ltb xa (2 ^ 63)) eqn:Es; [| discriminate Hr].
    injection Hr as <-.
    apply V_KNum_inv in Ha as [-> _].
    exists [x], (Ehalt x), (M.set x (num_val xa) (def_funs B B (M.empty _) (M.empty _))),
      (num_val xa), 0.
    split; [exact Hfd |]. split; [reflexivity |]. split.
    - apply BStep_halt. apply M.gss.
    - apply V_num. exact Es.
  Qed.

  Definition char_prim : builtin :=
    (2, fun vs => match vs with [INum n; _] => Some (INum n) | _ => None end).

  Lemma spec_char_ofNatAux fv w' x y :
    lookup (g_globals G) "Char.ofNatAux" = Some (GFun fv 2 w') ->
    find_def fv B = Some (ft 2, [x; y], Ehalt x) -> x <> y ->
    builtin_spec p G B "Char.ofNatAux".
  Proof.
    intros Hglob Hfd Hxy fv' ar w'' vs ws r g Hg Hk HF Hl Hgv.
    rewrite Hglob in Hg. injection Hg as <- <- <-.
    destruct vs as [| a [| b [|]]]; try (simpl in Hl; discriminate Hl).
    destruct ws as [| wa [| wb [|]]]; try (apply Forall2_length' in HF; discriminate HF).
    apply Forall2_2 in HF as [Ha Hb].
    assert (Himp : impurePrims "Char.ofNatAux" = Some char_prim) by reflexivity.
    assert (Hbb : bool_builtin "Char.ofNatAux" = false) by reflexivity.
    unfold kprim in Hk. rewrite Himp in Hk.
    pose proof (f_equal (fun o : option (nat * (list kval -> option kval)) =>
                           match o with Some q => snd q | None => fun _ => None end) Hk) as Hg2.
    cbv beta iota delta [snd] in Hg2. subst g. cbv beta in Hgv. rewrite Hbb in Hgv.
    destruct (kguard _ _ _); [| discriminate Hgv].
    destruct (forallb plain_data [a; b]) eqn:Hpd; [| discriminate Hgv].
    destruct a as [| xa | ia na | sa | cia oa sca | fa aa | ea ka pa ba]; cbn [map erase] in Hgv;
      try discriminate Hgv; cbn [forallb plain_data] in Hpd; try discriminate Hpd.
    apply andb_prop in Hpd as [Hxa _].
    change ((if N.ltb xa (2 ^ 63) then Some (KNum xa) else None) = Some r) in Hgv.
    destruct (N.ltb xa (2 ^ 63)) eqn:Es; [| discriminate Hgv]. injection Hgv as <-.
    exists [x; y], (Ehalt x), (M.set x wa (M.set y wb (def_funs B B (M.empty _) (M.empty _)))), wa, 0.
    split; [exact Hfd |]. split; [reflexivity |]. split.
    - apply BStep_halt. apply M.gss.
    - exact Ha.
  Qed.
End More.

Section MoreFromTranslation.
  Variables (p : program) (G : genv) (B : fundefs).
  Hypothesis Hcd : g_cd G = cd p.
  Hypothesis Hinds : inds_ok (cd p) = true.
  Hypothesis Hbf : builtin_facts p G B.

  Lemma spec_tr_id1 f :
    impurePrims f = Some (nat1 (fun a => INum a)) -> bool_builtin f = false ->
    scalar_builtin G f = Some (1, fun ps => match ps with [x] => tret (Ehalt x) | _ => tfail "arity" end) ->
    ip_decl (CEval.P p) f = None ->
    builtin_spec p G B f.
  Proof.
    intros Himp Hbb Hsb Hn fv ar w' vs ws r g Hg.
    destruct (Hbf _ _ _ _ Hg Hn) as (L & ar' & mk & ps & b & s1 & s2 & Hbi & Hfd & Hlen & Hnd & Hlt & Hmk).
    rewrite (builtin_impl_scalar G L _ _ Hsb) in Hbi. injection Hbi as <- <-.
    destruct ps as [| x [|]]; try discriminate Hmk.
    simpl in Hlen. subst ar.
    unfold tret in Hmk. injection Hmk as <- _.
    exact (spec_id1 p G B f fv w' x Himp Hbb Hg Hfd fv 1 w' vs ws r g Hg).
  Qed.

  Lemma spec_tr_char :
    ip_decl (CEval.P p) "Char.ofNatAux" = None -> builtin_spec p G B "Char.ofNatAux".
  Proof.
    intros Hn fv ar w' vs ws r g Hg.
    destruct (Hbf _ _ _ _ Hg Hn) as (L & ar' & mk & ps & b & s1 & s2 & Hbi & Hfd & Hlen & Hnd & Hlt & Hmk).
    rewrite (builtin_impl_scalar G L "Char.ofNatAux"
               (2, fun ps => match ps with [x; _] => tret (Ehalt x) | _ => tfail "arity" end) eq_refl) in Hbi.
    injection Hbi as <- <-.
    destruct ps as [| x [| y [|]]]; try discriminate Hmk.
    simpl in Hlen. subst ar.
    unfold tret in Hmk. injection Hmk as <- _.
    inversion Hnd as [| ? ? Hnx _]; subst.
    assert (Hxy : x <> y) by (intros ->; simpl in Hnx; tauto).
    exact (spec_char_ofNatAux p G B fv w' x y Hg Hfd Hxy fv 2 w' vs ws r g Hg).
  Qed.

  (** The builtins of this file. *)
  Definition more_builtins : list string :=
    ["UInt64.toNat"; "USize.toNat"; "UInt64.mod"; "USize.mod";
     "UInt8.ofBitVec"; "UInt16.ofBitVec"; "UInt32.ofBitVec"; "UInt64.ofBitVec"; "USize.ofBitVec";
     "Char.ofNatAux"].

  Lemma more_builtin_spec_In f :
    In f more_builtins -> ip_decl (CEval.P p) f = None -> builtin_spec p G B f.
  Proof.
    intros Hf Hn. unfold more_builtins in Hf.
    repeat (destruct Hf as [Hf | Hf]; [subst f |]); [.. | destruct Hf].
    - eapply spec_tr_ofNat_wide with (f := "UInt64.toNat") (w := 64%N);
        first [exact Hn | eassumption | reflexivity | lia].
    - eapply spec_tr_ofNat_wide with (f := "USize.toNat") (w := 64%N);
        first [exact Hn | eassumption | reflexivity | lia].
    - eapply spec_tr_wide with (f := "UInt64.mod") (o := "mod") (w := 64%N) (opN := N.modulo) (op63 := PrimInt63.mod);
        first [exact Hn | eassumption | reflexivity | lia | exact hop_mod_wide].
    - eapply spec_tr_wide with (f := "USize.mod") (o := "mod") (w := 64%N) (opN := N.modulo) (op63 := PrimInt63.mod);
        first [exact Hn | eassumption | reflexivity | lia | exact hop_mod_wide].
    - apply spec_tr_id1; [reflexivity | reflexivity | reflexivity | exact Hn].
    - apply spec_tr_id1; [reflexivity | reflexivity | reflexivity | exact Hn].
    - apply spec_tr_id1; [reflexivity | reflexivity | reflexivity | exact Hn].
    - apply spec_tr_id1; [reflexivity | reflexivity | reflexivity | exact Hn].
    - apply spec_tr_id1; [reflexivity | reflexivity | reflexivity | exact Hn].
    - apply spec_tr_char. exact Hn.
  Qed.

  (** All the builtins whose specification is proved. *)
  Definition all_proved_builtins : list string := proved_builtins ++ more_builtins.

  Theorem all_proved_builtins_spec :
    (exists fT tT, bool_ok p fT tT) ->
    forall f, In f all_proved_builtins -> ip_decl (CEval.P p) f = None -> builtin_spec p G B f.
  Proof.
    intros Hbool f Hf Hn. apply in_app_or in Hf as [Hf | Hf].
    - eapply builtin_spec_In; eassumption.
    - exact (more_builtin_spec_In f Hf Hn).
  Qed.
End MoreFromTranslation.
