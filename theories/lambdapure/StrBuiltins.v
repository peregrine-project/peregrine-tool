(** * [String.decEq]
    A string is the list of its code points ([str_val] of [Correct.v]):
    [String.chars.cons c s] with a 63-bit number [c], and [String.chars.nil].
    [String.decEq] is a local recursive function on the two lists
    ([streq_body] of [ToANF.v]). The code points do not determine a string
    with a malformed UTF-8 sequence; the checked interpreter admits
    [String.decEq] on ASCII strings ([kguard]), whose code points are their
    bytes. *)
From Stdlib Require Import List NArith ZArith Bool Lia Uint63.
From MetaRocq.Utils Require Import bytestring.
From CertiRocq.LambdaANF Require Import term eval term_util identifiers List_util.
From Peregrine.lambdapure Require Import Syntax Eval ToANF CEval Correct Builtins ArrayBuiltins IntBuiltins UIntMore.

Import ListNotations.
Local Open Scope bs_scope.

(** ** Code points *)

Fixpoint nlist_eqb (l1 l2 : list N) : bool :=
  match l1, l2 with
  | [], [] => true
  | x :: l1, y :: l2 => N.eqb x y && nlist_eqb l1 l2
  | _, _ => false
  end.

Lemma nlist_eqb_spec l1 l2 : nlist_eqb l1 l2 = true <-> l1 = l2.
Proof.
  revert l2. induction l1 as [| x l1 IH]; intros [| y l2]; cbn; split; intros H; try discriminate H; auto.
  - apply andb_prop in H as [H1 H2]. apply N.eqb_eq in H1. apply IH in H2. subst. reflexivity.
  - injection H as -> ->. rewrite N.eqb_refl. apply IH. reflexivity.
Qed.

Lemma utf8_decode_ascii l : Forall (fun b => (b < 128)%N) l -> utf8_decode l = l.
Proof.
  induction 1 as [| b l Hb HF IH]; [reflexivity |].
  cbn [utf8_decode]. rewrite (proj2 (N.ltb_lt _ _) Hb). rewrite IH. reflexivity.
Qed.

Definition ascii_str (s : string) : bool := forallb (fun b => N.ltb (Byte.to_N b) 128) (String.print s).

Lemma code_points_ascii s : ascii_str s = true -> code_points s = map Byte.to_N (String.print s).
Proof.
  intros H. unfold code_points. apply utf8_decode_ascii.
  apply Forall_forall. intros x Hin. apply in_map_iff in Hin as (b & <- & Hb).
  unfold ascii_str in H. rewrite forallb_forall in H. apply N.ltb_lt. exact (H b Hb).
Qed.

Lemma map_to_N_inj : forall l1 l2, map Byte.to_N l1 = map Byte.to_N l2 -> l1 = l2.
Proof.
  induction l1 as [| x l1 IH]; intros [| y l2] H; cbn in H; try discriminate H; [reflexivity |].
  injection H as Hxy Hl. apply to_N_inj in Hxy. subst. f_equal. apply IH. exact Hl.
Qed.

Lemma str_eqb_cp a b : ascii_str a = true -> ascii_str b = true ->
  nlist_eqb (code_points a) (code_points b) = (a =? b).
Proof.
  intros Ha Hb. rewrite (code_points_ascii a Ha), (code_points_ascii b Hb).
  destruct (a =? b) eqn:E.
  - apply bs_eqb_eq in E. subst. apply nlist_eqb_spec. reflexivity.
  - apply Bool.not_true_iff_false. intros H. apply nlist_eqb_spec, map_to_N_inj in H.
    assert (Eab : a = b) by (rewrite <- (String.print_parse_inv a), <- (String.print_parse_inv b), H; reflexivity).
    subst. assert (Hr : (b =? b) = true) by (apply bs_eqb_eq; reflexivity). congruence.
Qed.

(** ** In λANF *)

Section Str.
  Variables (p : program) (G : genv) (B : fundefs).
  Variables (cn cc : cinfo) (jn jc : ctor_ty_info) (fT tT : ctor_tag) (jF jT : ctor_ty_info).
  Hypothesis Hcn : lookup (cd_ctors (cd p)) str_nil = Some cn.
  Hypothesis Hcc : lookup (cd_ctors (cd p)) str_cons = Some cc.
  Hypothesis Htnc : c_tag cn <> c_tag cc.
  Hypothesis Hjn : M.get (c_tag cn) (cenv p) = Some jn.
  Hypothesis Hjc : M.get (c_tag cc) (cenv p) = Some jc.
  Hypothesis Hjnc : ctor_ind_tag jn = ctor_ind_tag jc.
  Hypothesis Hbool : bool_ok p fT tT.
  Hypothesis HfT : fT <> tT.
  Hypothesis HjF : M.get fT (cenv p) = Some jF.
  Hypothesis HjT : M.get tT (cenv p) = Some jT.
  Hypothesis HjFT : ctor_ind_tag jF = ctor_ind_tag jT.

  Notation tn := (c_tag cn).
  Notation tc := (c_tag cc).
  Notation V := (V (cd p) G B).

  Lemma HccS e1 e2 t : t = tn \/ t = tc -> caseConsistent (cenv p) [(tn, e1); (tc, e2)] t.
  Proof.
    intros [-> | ->].
    - econstructor; [exact Hjn | exact Hjn | reflexivity |].
      econstructor; [exact Hjn | exact Hjc | congruence | constructor].
    - econstructor; [exact Hjc | exact Hjn | congruence |].
      econstructor; [exact Hjc | exact Hjc | reflexivity | constructor].
  Qed.

  Lemma HccB' e1 e2 t : t = tT \/ t = fT -> caseConsistent (cenv p) [(tT, e1); (fT, e2)] t.
  Proof.
    intros [-> | ->].
    - econstructor; [exact HjT | exact HjT | reflexivity |].
      econstructor; [exact HjT | exact HjF | congruence | constructor].
    - econstructor; [exact HjF | exact HjT | congruence |].
      econstructor; [exact HjF | exact HjF | reflexivity | constructor].
  Qed.

  Lemma Htags' : cd_bool_tags (cd p) = (fT, tT).
  Proof. apply bool_ok_tags. exact Hbool. Qed.

  Ltac gs := repeat (rewrite M.gss || (rewrite M.gso by (try congruence; try lia)) ||
                     match goal with H : M.get ?x ?r = Some _ |- context [M.get ?x ?r] => rewrite H end).
  Ltac ftag := cbn [findtag]; repeat (destruct (M.elt_eq _ _); try congruence); reflexivity.

  Variables (fq sa sb ha ta hb tb c8 r8 f1 f2 f3 t1 : var).
  Hypothesis Hord : (fq < sa /\ sa < sb /\ sb < ha /\ ha < ta /\ ta < hb /\ hb < tb /\ tb < c8 /\
                     c8 < r8 /\ r8 < f1 /\ f1 < f2 /\ f2 < f3 /\ f3 < t1)%positive.

  Definition sbody := streq_body tn tc fT tT fq sa sb ha ta hb tb c8 r8 f1 f2 f3 t1.
  Definition sfl := Fcons fq (ft 2) [sa; sb] sbody Fnil.

  Lemma name_in_sfl x : name_in_fundefs sfl x -> x = fq.
  Proof. intros H. inversion H as [? Hs | ? Hs]; subst; inversion Hs; reflexivity. Qed.

  Lemma streq_eval rho0 : forall l1 l2,
    forallb small l1 = true -> forallb small l2 = true ->
    exists k, bstep_e (pr p) (cenv p)
                (M.set sa (str_val tn tc l1) (M.set sb (str_val tn tc l2) (def_funs sfl sfl rho0 rho0)))
                sbody (vbool fT tT (nlist_eqb l1 l2)) k.
  Proof.
    destruct Hord as (O1 & O2 & O3 & O4 & O5 & O6 & O7 & O8 & O9 & O10 & O11 & O12).
    assert (Hfq : forall rho, M.get fq (def_funs sfl sfl rho rho) = Some (Vfun rho sfl fq))
      by (intros; apply def_funs_eq; left; reflexivity).
    induction l1 as [| x l1 IH]; intros [| y l2] H1 H2.
    - eexists. unfold sbody, streq_body.
      eapply BStep_case; [gs; reflexivity | apply HccS; auto | ftag |].
      eapply BStep_case; [gs; reflexivity | apply HccS; auto | ftag |].
      eapply BStep_constr; [reflexivity | reflexivity |]. apply BStep_halt. gs. reflexivity.
    - eexists. unfold sbody, streq_body.
      eapply BStep_case; [gs; reflexivity | apply HccS; auto | ftag |].
      eapply BStep_case; [gs; reflexivity | apply HccS; auto | ftag |].
      eapply BStep_constr; [reflexivity | reflexivity |]. apply BStep_halt. gs. reflexivity.
    - eexists. unfold sbody, streq_body.
      eapply BStep_case; [gs; reflexivity | apply HccS; auto | ftag |].
      eapply BStep_case; [gs; reflexivity | apply HccS; auto | ftag |].
      eapply BStep_constr; [reflexivity | reflexivity |]. apply BStep_halt. gs. reflexivity.
    - cbn [forallb] in H1, H2. apply andb_prop in H1 as [Hx H1]. apply andb_prop in H2 as [Hy H2].
      unfold small in Hx, Hy. apply N.ltb_lt in Hx, Hy.
      cbn [nlist_eqb].
      destruct (N.eqb x y) eqn:E.
      + destruct (IH l2 H1 H2) as (k & Hk). eexists. unfold sbody at 1, streq_body.
        eapply BStep_case; [gs; reflexivity | apply HccS; auto | ftag |].
        eapply BStep_case; [gs; reflexivity | apply HccS; auto | ftag |].
        eapply BStep_proj; [gs; reflexivity | reflexivity |].
        eapply BStep_proj; [gs; reflexivity | reflexivity |].
        eapply BStep_proj; [gs; reflexivity | reflexivity |].
        eapply BStep_proj; [gs; reflexivity | reflexivity |].
        eapply BStep_prim; [cbn [get_list]; gs; reflexivity | apply (pr_get p "eqb" (fun _ _ => eq_refl)) |
                            rewrite Htags'; cbn [fst snd]; apply pv_eqb; assumption | reflexivity |].
        rewrite E. unfold vbool at 1.
        eapply BStep_case; [gs; reflexivity | apply HccB'; auto | ftag |].
        eapply BStep_letapp.
        * gs. apply Hfq.
        * cbn [get_list]. gs. reflexivity.
        * cbn [find_def sfl]. destruct (M.elt_eq fq fq); [reflexivity | congruence].
        * reflexivity.
        * exact Hk.
        * apply BStep_halt. gs. reflexivity.
      + eexists. unfold sbody, streq_body.
        eapply BStep_case; [gs; reflexivity | apply HccS; auto | ftag |].
        eapply BStep_case; [gs; reflexivity | apply HccS; auto | ftag |].
        eapply BStep_proj; [gs; reflexivity | reflexivity |].
        eapply BStep_proj; [gs; reflexivity | reflexivity |].
        eapply BStep_proj; [gs; reflexivity | reflexivity |].
        eapply BStep_proj; [gs; reflexivity | reflexivity |].
        eapply BStep_prim; [cbn [get_list]; gs; reflexivity | apply (pr_get p "eqb" (fun _ _ => eq_refl)) |
                            rewrite Htags'; cbn [fst snd]; apply pv_eqb; assumption | reflexivity |].
        rewrite E. unfold vbool at 1.
        eapply BStep_case; [gs; reflexivity | apply HccB'; auto | ftag |].
        eapply BStep_constr; [reflexivity | reflexivity |]. apply BStep_halt. gs. reflexivity.
  Qed.

  (** The string of an argument. *)
  Lemma V_str_inv s v : V (KStr s) v -> v = str_val tn tc (code_points s) /\ forallb small (code_points s) = true.
  Proof.
    intros H. inversion H as [| | s' cn' cc' Hn Hc Hf | | | |]; subst.
    rewrite Hcn in Hn. rewrite Hcc in Hc. injection Hn as <-. injection Hc as <-. split; [reflexivity | exact Hf].
  Qed.

  Lemma spec_streq fv w' p1 p2 r :
    lookup (g_globals G) "String.decEq" = Some (GFun fv 2 w') ->
    find_def fv B = Some (ft 2, [p1; p2], Efun sfl (Eletapp r fq (ft 2) [p1; p2] (Ehalt r))) ->
    (p1 < p2 /\ p2 < fq /\ t1 < r)%positive ->
    builtin_spec p G B "String.decEq".
  Proof.
    intros Hglob Hfd (P1 & P2 & P3) fv' ar w'' vs ws res g Hg Hk HF Hl Hgv.
    destruct Hord as (O1 & O2 & O3 & O4 & O5 & O6 & O7 & O8 & O9 & O10 & O11 & O12).
    rewrite Hglob in Hg. injection Hg as <- <- <-.
    destruct vs as [| a [| b [|]]]; try (simpl in Hl; discriminate Hl).
    destruct ws as [| wa [| wb [|]]]; try (apply Forall2_length' in HF; discriminate HF).
    apply Forall2_2 in HF as [Ha Hb].
    pose proof (kprim_guard "String.decEq" 2
                  (fun vs => match vs with [IStr a; IStr b] => Some (boolI (a =? b)) | _ => None end)
                  _ _ _ eq_refl Hk Hgv) as Hgd.
    destruct (kprim_bool_inv "String.decEq" _ _ _ _ eq_refl Hk Hgv) as (gi & bn & Hi & Hp & Hgi & Hb2 & ->).
    cbn in Hi. injection Hi as <-. cbn [map] in Hgi.
    destruct a as [| | | sa' | | |]; cbn [erase] in Hgi; try discriminate Hgi.
    destruct b as [| | | sb' | | |]; cbn [erase] in Hgi; try discriminate Hgi.
    unfold boolI in Hgi. injection Hgi as <-.
    unfold kguard in Hgd. apply andb_prop in Hgd as [Hgd _]. apply andb_prop in Hgd as [Hgd _].
    cbn [String.eqb forallb] in Hgd.
    apply andb_prop in Hgd as [Has Hgd]. apply andb_prop in Hgd as [Hbs _].
    change (ascii_str sa' = true) in Has. change (ascii_str sb' = true) in Hbs.
    destruct (V_str_inv _ _ Ha) as [-> Hsa]. destruct (V_str_inv _ _ Hb) as [-> Hsb].
    set (rho1 := M.set p1 (str_val tn tc (code_points sa')) (M.set p2 (str_val tn tc (code_points sb'))
                   (def_funs B B (M.empty _) (M.empty _)))).
    destruct (streq_eval rho1 _ _ Hsa Hsb) as (k & Hk').
    exists [p1; p2], (Efun sfl (Eletapp r fq (ft 2) [p1; p2] (Ehalt r))), rho1,
      (vbool fT tT (nlist_eqb (code_points sa') (code_points sb'))), (k + 0 + 1).
    split; [exact Hfd |]. split; [reflexivity |]. split.
    - eapply BStep_fun. eapply BStep_letapp.
      + apply def_funs_eq. left. reflexivity.
      + cbn [get_list]. rewrite !def_funs_neq by (intros Hin; apply name_in_sfl in Hin; lia). unfold rho1. gs. reflexivity.
      + cbn [find_def sfl]. destruct (M.elt_eq fq fq); [reflexivity | congruence].
      + reflexivity.
      + exact Hk'.
      + apply BStep_halt. gs. reflexivity.
    - rewrite str_eqb_cp by assumption. destruct Hbool as (tags & Hlk & H0 & H1).
      unfold vbool. destruct (sa' =? sb').
      + eapply V_enum; [exact Hlk | exact H1].
      + eapply V_enum; [exact Hlk | exact H0].
  Qed.
End Str.
