(** * A λANF program for which the hypotheses of [of_anf_correct] hold

    One hoisted function [f(env, x) = x + x] (a primitive), and a main
    expression with a nullary constructor, a closure record [(f, env)], its
    two projections, a call through the closure, a [case] and a constructor
    with a field. [of_anf] and [eval_decl] compute; the hypotheses of
    [of_anf_correct_restr] are discharged, the derivation of [bstep_e] is
    built, and the theorem gives the value related to λANF's result. *)

From Stdlib Require Import List NArith ZArith Bool Uint63 Lia Ensembles.
From MetaRocq.Utils Require Import bytestring.
From MetaRocq.Common Require Import BasicAst Kernames.
From CertiRocq.Common Require Import AstCommon Pipeline_utils.
From CertiRocq.LambdaANF Require Import Ensembles_util term eval identifiers List_util toplevel.
From Peregrine.lambdapure Require Import Syntax Eval OfANF OfANFFacts OfANFCorrect OfANFTriv OfANFEntry OfANFPipeline OfANFCheck OfANFNames.

Import ListNotations.
Local Open Scope bs_scope.

Definition ci (nm ind : string) (it : positive) (ar ord : N) : ctor_ty_info :=
  {| ctor_name := nNamed nm; ctor_ind_name := nNamed ind; ctor_ind_tag := it;
     ctor_arity := ar; ctor_ordinal := ord |}.

(** Tags: [1] the closure record, [3]/[4] [false]/[true], [5] a box. *)
Definition cenv1 : ctor_env :=
  M.set 1 (ci "Clo" "Clo" 1 2 0)
 (M.set 3 (ci "Bool.false" "Bool" 3 0 0)
 (M.set 4 (ci "Bool.true" "Bool" 3 0 1)
 (M.set 5 (ci "Box.mk" "Box" 4 1 0) (M.empty _)))).

Definition add_f (vs : list val) : option val :=
  match vs with
  | [Vprim (existT AstCommon.primInt a); Vprim (existT AstCommon.primInt b)] =>
    if (Uint63.to_Z a + Uint63.to_Z b <? Uint63.wB)%Z
    then Some (Vprim (existT _ AstCommon.primInt (Uint63.add a b))) else None
  | _ => None
  end.

Definition penv1 : prim_env :=
  M.set 1 (Pipeline_utils.mk_primitive (MPfile [], "add") "Nat.add" 2 false)
    (M.empty _).

Definition pr1 : prims := M.set 1 add_f (M.empty _).

Definition three : primitive_value := existT _ AstCommon.primInt 3%uint63.

Local Open Scope positive_scope.

(** [f] is [10]; its parameters are [11] (the environment) and [12]. *)
Definition B1 : fundefs :=
  Fcons 10 1 [11; 12] (Eprim 13 1 [12; 12] (Ehalt 13)) Fnil.

Definition main1 : exp :=
  Eprim_val 21 three
 (Econstr 22 3 []
 (Econstr 23 1 [10; 22]
 (Eproj 24 1 0 23
 (Eproj 25 1 1 23
 (Eletapp 26 24 1 [25; 21]
 (Econstr 27 4 []
 (Ecase 27 [(3, Ehalt 21); (4, Econstr 28 5 [26] (Ehalt 28))]))))))).

Local Close Scope positive_scope.

Definition e1 : exp := Efun B1 main1.

Definition p1 : program :=
  match of_anf penv1 cenv1 e1 with inr p => p | inl _ => {| prog_entry := ""; prog_decls := [];
    prog_externs := []; prog_inductives := []; prog_expected := RErased |} end.

Lemma of_anf_e1 : of_anf penv1 cenv1 e1 = inr p1.
Proof. vm_compute. reflexivity. Qed.

Definition six : primitive_value := existT _ AstCommon.primInt 6%uint63.

(** λpure computes the box around [6]. *)
Lemma eval_p1 :
  eval_decl (iprog_of p1) 100 "pg_main" = Ok (ICtor (ci_of cenv1 5%positive) [INum 6] []).
Proof. vm_compute. reflexivity. Qed.

(** λANF computes the box around [6]. *)
Lemma bstep_e1 : bstep_e pr1 cenv1 (M.empty _) e1 (Vconstr 5%positive [Vprim six]) 1.
Proof.
  unfold e1, main1. econstructor. simpl.
  eapply BStep_prim_val; [reflexivity |].
  eapply BStep_constr; [reflexivity | reflexivity |].
  eapply BStep_constr; [reflexivity | reflexivity |].
  eapply BStep_proj; [reflexivity | reflexivity |].
  eapply BStep_proj; [reflexivity | reflexivity |].
  replace 1 with (0 + 0 + 1) by reflexivity.
  eapply BStep_letapp; [reflexivity | reflexivity | reflexivity | reflexivity | |].
  - eapply BStep_prim; [reflexivity | reflexivity | reflexivity | reflexivity |].
    eapply BStep_halt. reflexivity.
  - eapply BStep_constr; [reflexivity | reflexivity |].
    eapply BStep_case; [reflexivity | | reflexivity |].
    + econstructor; [reflexivity | reflexivity | reflexivity |].
      econstructor; [reflexivity | reflexivity | reflexivity |]. constructor.
    + eapply BStep_constr; [reflexivity | reflexivity |].
      eapply BStep_halt. reflexivity.
Qed.

(** ** The hypotheses *)

Lemma get_cenv1 c i : M.get c cenv1 = Some i -> List.In (c, i) (M.elements cenv1).
Proof. apply M.elements_correct. Qed.

Lemma ordinals_distinct1 : ordinals_distinct cenv1.
Proof.
  intros c1 c2 i1 i2 H1 H2. apply get_cenv1 in H1, H2. vm_compute in H1, H2.
  repeat (destruct H1 as [H1|H1]; [inversion H1; subst |]); [| | | | destruct H1];
  repeat (destruct H2 as [H2|H2]; [inversion H2; subst |]); try destruct H2;
  vm_compute; intros; congruence.
Qed.

Lemma nullary_below1 : nullary_below cenv1.
Proof.
  intros c i H. apply get_cenv1 in H. vm_compute in H.
  repeat (destruct H as [H|H]; [inversion H; subst |]); try destruct H;
  vm_compute; intros; try congruence; reflexivity.
Qed.

Lemma find_def_B1 f t xs b :
  find_def f B1 = Some (t, xs, b) -> f = 10%positive /\ xs = [11; 12]%positive /\ b = (Eprim 13 1 [12; 12] (Ehalt 13))%positive.
Proof. simpl. destruct (M.elt_eq f 10) as [->|]; [intros H; inversion H; auto | discriminate]. Qed.

Lemma name_B1 y : name_in_fundefs B1 y -> y = 10%positive.
Proof. simpl. intros H. inversion H as [? H1|? H1]; subst; inversion H1; reflexivity. Qed.

Ltac bv_inv :=
  repeat match goal with
         | H : List.In _ [] |- _ => destruct H
         | H : List.In _ (_ :: _) |- _ => destruct H as [H|H]; [inversion H; subst |]
         | H : bound_var ?e _ |- _ => assert_fails (is_var e); inversion H; subst; clear H
         end.

Lemma term_ok1 : term_ok (Qrestr cenv1) e1.
Proof.
  split; [| split].
  - intros f t xs b Hf. apply find_def_B1 in Hf as (-> & -> & ->).
    split; [discriminate | split; [repeat constructor; simpl; intuition discriminate | split]].
    + intros y Hy Hn. apply name_B1 in Hn. subst y.
      destruct Hy as [Hy|Hy]; [simpl in Hy; intuition discriminate | bv_inv].
    + vm_compute. repeat split; reflexivity.
  - intros y Hy Hn. apply name_B1 in Hn. subst y. simpl in Hy. bv_inv; try contradiction.
  - vm_compute. repeat split; reflexivity.
Qed.

Fixpoint nodupb (l : list string) : bool :=
  match l with
  | [] => true
  | s :: l => negb (existsb (String.eqb s) l) && nodupb l
  end.

Lemma nodupb_NoDup l : nodupb l = true -> NoDup l.
Proof.
  induction l as [|s l IH]; simpl; intros H; [constructor |].
  apply andb_true_iff in H as [H1 H2]. constructor; [| apply IH, H2].
  intros Hin. apply negb_true_iff in H1. rewrite <- not_true_iff_false in H1. apply H1.
  apply existsb_exists. exists s. split; [exact Hin | apply bs_eqb_refl].
Qed.

Lemma names_distinct1 : names_distinct p1.
Proof. apply nodupb_NoDup. vm_compute. reflexivity. Qed.

Lemma prims_agree1 : prims_agree penv1 cenv1 (top_fds e1) pr1.
Proof.
  intros p info f' Hp Hf. unfold penv1, pr1 in *.
  rewrite M.gsspec in Hp, Hf. destruct (Coqlib.peq p 1); [| rewrite M.gempty in Hp; discriminate].
  inversion Hp; inversion Hf; subst. clear Hp Hf.
  exists 2, (fun vs => match vs with [INum a; INum b] => Some (INum (a + b)%N) | _ => None end).
  split; [reflexivity |].
  intros vs ws v HF Hv.
  destruct vs as [|[| | [[] a] |] [|[| | [[] b] |] []]]; try discriminate.
  simpl in Hv. destruct (Uint63.to_Z a + Uint63.to_Z b <? Uint63.wB)%Z eqn:Hlt; [| discriminate].
  inversion Hv; subst v.
  inversion HF as [|? wa ? ws' Ha HF']; subst. inversion HF' as [|? wb ? ws'' Hb HF'']; subst.
  inversion HF''; subst.
  inversion Ha as [| | ? na Hna |]; subst. inversion Hb as [| | ? nb Hnb |]; subst.
  split; [reflexivity |]. eexists; split; [reflexivity |]. constructor.
  unfold prim_value_N in *. simpl in *.
  destruct (Uint63.to_Z_bounded a) as [Ha0 Ha1]. destruct (Uint63.to_Z_bounded b) as [Hb0 Hb1].
  apply Z.leb_le in Ha0 as Ha0'. apply Z.leb_le in Hb0 as Hb0'.
  rewrite Ha0' in Hna. rewrite Hb0' in Hnb. inversion Hna; inversion Hnb; subst.
  apply Z.ltb_lt in Hlt.
  rewrite Uint63.add_spec, Z.mod_small by lia.
  replace (0 <=? Uint63.to_Z a + Uint63.to_Z b)%Z with true by (symmetry; apply Z.leb_le; lia).
  f_equal. rewrite Z2N.inj_add by lia. reflexivity.
Qed.

(** The theorem applies: λpure's result is related to λANF's. *)
Lemma instance1 :
  exists fuel w, eval_decl (iprog_of p1) fuel "pg_main" = Ok w /\ W cenv1 (top_fds e1) (Vconstr 5%positive [Vprim six]) w.
Proof.
  eapply of_anf_correct_restr.
  - exact ordinals_distinct1.
  - exact nullary_below1.
  - exact term_ok1.
  - exact names_distinct1.
  - exact prims_agree1.
  - exact of_anf_e1.
  - exact bstep_e1.
Qed.

(** ** An instance of the general theorem, with a trivial structure

    The main expression of [e1], followed by a [Decidable.intro] around the
    box and the projection of its field 0: [of_anf] binds nothing for them
    (the renaming), and λpure's result is the box itself. *)

Local Open Scope positive_scope.

Definition cenv2 : ctor_env := M.set 6 (ci "Decidable.intro" "Decidable" 5 2 0) cenv1.

Definition main2 : exp :=
  Eprim_val 21 three
 (Econstr 22 3 []
 (Econstr 23 1 [10; 22]
 (Eproj 24 1 0 23
 (Eproj 25 1 1 23
 (Eletapp 26 24 1 [25; 21]
 (Econstr 27 4 []
 (Ecase 27 [(3, Ehalt 21);
            (4, Econstr 28 5 [26]
               (Econstr 29 6 [28; 22]
               (Eproj 30 6 0 29 (Ehalt 30))))]))))))).

Local Close Scope positive_scope.

Definition e2 : exp := Efun B1 main2.

Definition p2 : program :=
  match of_anf penv1 cenv2 e2 with inr p => p | inl _ => {| prog_entry := ""; prog_decls := [];
    prog_externs := []; prog_inductives := []; prog_expected := RErased |} end.

Lemma of_anf_e2 : of_anf penv1 cenv2 e2 = inr p2.
Proof. vm_compute. reflexivity. Qed.

Lemma eval_p2 :
  eval_decl (iprog_of p2) 100 "pg_main" = Ok (ICtor (ci_of cenv2 5%positive) [INum 6] []).
Proof. vm_compute. reflexivity. Qed.

Lemma bstep_e2 :
  bstep_e pr1 cenv2 (M.empty _) e2 (Vconstr 5%positive [Vprim six]) 1.
Proof.
  unfold e2, main2. econstructor. simpl.
  eapply BStep_prim_val; [reflexivity |].
  eapply BStep_constr; [reflexivity | reflexivity |].
  eapply BStep_constr; [reflexivity | reflexivity |].
  eapply BStep_proj; [reflexivity | reflexivity |].
  eapply BStep_proj; [reflexivity | reflexivity |].
  replace 1 with (0 + 0 + 1) by reflexivity.
  eapply BStep_letapp; [reflexivity | reflexivity | reflexivity | reflexivity | |].
  - eapply BStep_prim; [reflexivity | reflexivity | reflexivity | reflexivity |].
    eapply BStep_halt. reflexivity.
  - eapply BStep_constr; [reflexivity | reflexivity |].
    eapply BStep_case; [reflexivity | | reflexivity |].
    + econstructor; [reflexivity | reflexivity | reflexivity |].
      econstructor; [reflexivity | reflexivity | reflexivity |]. constructor.
    + eapply BStep_constr; [reflexivity | reflexivity |].
      eapply BStep_constr; [reflexivity | reflexivity |].
      eapply BStep_proj; [reflexivity | reflexivity |].
      eapply BStep_halt. reflexivity.
Qed.

Lemma get_cenv2 c i : M.get c cenv2 = Some i -> List.In (c, i) (M.elements cenv2).
Proof. apply M.elements_correct. Qed.

Lemma ordinals_distinct2 : ordinals_distinct cenv2.
Proof.
  intros c1 c2 i1 i2 H1 H2. apply get_cenv2 in H1, H2. vm_compute in H1, H2.
  repeat (destruct H1 as [H1|H1]; [inversion H1; subst |]); try destruct H1;
  repeat (destruct H2 as [H2|H2]; [inversion H2; subst |]); try destruct H2;
  vm_compute; intros; congruence.
Qed.

Lemma nullary_below2 : nullary_below cenv2.
Proof.
  intros c i H. apply get_cenv2 in H. vm_compute in H.
  repeat (destruct H as [H|H]; [inversion H; subst |]); try destruct H;
  vm_compute; intros; try congruence; reflexivity.
Qed.

Ltac ens :=
  repeat match goal with
         | H : Ensembles.In _ _ _ |- _ => unfold Ensembles.In in H
         | H : FromList _ _ |- _ => unfold FromList in H
         | H : Union _ _ _ _ |- _ => inversion H; subst; clear H
         | H : Intersection _ _ _ _ |- _ => inversion H; subst; clear H
         | H : Singleton _ _ _ |- _ => inversion H; subst; clear H
         | H : Empty_set _ _ |- _ => inversion H
         | H : List.In _ [] |- _ => destruct H
         | H : List.In _ (_ :: _) |- _ => destruct H as [H|H]; [inversion H; subst |]
         | H : bound_var ?e _ |- _ => assert_fails (is_var e); inversion H; subst; clear H
         | H : bound_var_fundefs ?e _ |- _ => assert_fails (is_var e); inversion H; subst; clear H
         end.

Ltac ub_go :=
  repeat match goal with
         | |- unique_bindings _ => constructor
         | |- unique_bindings_fundefs _ => constructor
         | |- ~ _ => let H := fresh "H" in intros H; ens
         | |- Disjoint _ _ _ => constructor; let y := fresh "y" in let H := fresh "H" in intros y H; ens
         | |- NoDup _ => constructor
         end.

Lemma ub_e2 : unique_bindings e2.
Proof. unfold e2, main2, B1. ub_go. Qed.

Lemma term_okT2 : term_okT cenv2 e2.
Proof.
  apply term_okT_of_ub; [exact ub_e2 | | |].
  - intros f t xs b Hf. apply find_def_B1 in Hf as (-> & -> & ->).
    split; [intros g Hg; vm_compute in Hg; destruct Hg | simpl; exact I].
  - vm_compute. repeat split; try reflexivity; intros; discriminate.
  - intros g Hg. vm_compute in Hg. destruct Hg as [<- | []]. apply pn_b_sound. reflexivity.
Qed.

Lemma names_distinct2 : names_distinct p2.
Proof. apply nodupb_NoDup. vm_compute. reflexivity. Qed.

Lemma prims_agreeT2 : prims_agreeT penv1 cenv2 (top_fds e2) pr1.
Proof.
  intros p info f' Hp Hf. unfold penv1, pr1 in *.
  rewrite M.gsspec in Hp, Hf. destruct (Coqlib.peq p 1); [| rewrite M.gempty in Hp; discriminate].
  inversion Hp; inversion Hf; subst. clear Hp Hf.
  left.
  exists 2, (fun vs => match vs with [INum a; INum b] => Some (INum (a + b)%N) | _ => None end).
  split; [reflexivity |].
  intros vs ws v HF Hv.
  destruct vs as [|[| | [[] a] |] [|[| | [[] b] |] []]]; try discriminate.
  simpl in Hv. destruct (Uint63.to_Z a + Uint63.to_Z b <? Uint63.wB)%Z eqn:Hlt; [| discriminate].
  inversion Hv; subst v.
  inversion HF as [|? wa ? ws' Ha HF']; subst. inversion HF' as [|? wb ? ws'' Hb HF'']; subst.
  inversion HF''; subst.
  inversion Ha as [| | | ? na Hna |]; subst. inversion Hb as [| | | ? nb Hnb |]; subst.
  split; [reflexivity |]. eexists; split; [reflexivity |]. constructor.
  unfold prim_value_N in *. simpl in *.
  destruct (Uint63.to_Z_bounded a) as [Ha0 Ha1]. destruct (Uint63.to_Z_bounded b) as [Hb0 Hb1].
  apply Z.leb_le in Ha0 as Ha0'. apply Z.leb_le in Hb0 as Hb0'.
  rewrite Ha0' in Hna. rewrite Hb0' in Hnb. inversion Hna; inversion Hnb; subst.
  apply Z.ltb_lt in Hlt.
  rewrite Uint63.add_spec, Z.mod_small by lia.
  replace (0 <=? Uint63.to_Z a + Uint63.to_Z b)%Z with true by (symmetry; apply Z.leb_le; lia).
  f_equal. rewrite Z2N.inj_add by lia. reflexivity.
Qed.

Lemma instance2 :
  exists fuel w, eval_decl (iprog_of p2) fuel "pg_main" = Ok w /\
    WT cenv2 (top_fds e2) (Vconstr 5%positive [Vprim six]) w.
Proof.
  eapply of_anf_correct.
  - exact ordinals_distinct2.
  - exact nullary_below2.
  - exact term_okT2.
  - exact names_distinct2.
  - exact prims_agreeT2.
  - exact of_anf_e2.
  - exact bstep_e2.
Qed.

(** The checks of [OfANFCheck.v] compute on [e2], and the theorem with the
    checks applies with [unique_bindings] and [prims_agreeT] only. *)
Lemma check_e2 : of_anf_check cenv2 e2 p2 = true.
Proof. vm_compute. reflexivity. Qed.

Lemma instance2_checked :
  exists fuel w, eval_decl (iprog_of p2) fuel "pg_main" = Ok w /\
    WT cenv2 (top_fds e2) (Vconstr 5%positive [Vprim six]) w.
Proof.
  eapply of_anf_correct_checked.
  - exact ub_e2.
  - exact check_e2.
  - exact prims_agreeT2.
  - exact of_anf_e2.
  - exact bstep_e2.
Qed.

(** [names_distinct] by construction ([OfANFNames.v]): only the checks on
    [cenv] and on the term remain. *)
Lemma check2_e2 : of_anf_check2 cenv2 e2 = true.
Proof. vm_compute. reflexivity. Qed.

Lemma instance2_checked2 :
  exists fuel w, eval_decl (iprog_of p2) fuel "pg_main" = Ok w /\
    WT cenv2 (top_fds e2) (Vconstr 5%positive [Vprim six]) w.
Proof.
  eapply of_anf_correct_checked2.
  - exact ub_e2.
  - exact check2_e2.
  - exact prims_agreeT2.
  - exact of_anf_e2.
  - exact bstep_e2.
Qed.

(** ** The entry [pg_main_apply]

    [e3]: the program's value is the closure record [(f, false)]; the
    driver's entry applies it to [5]. *)

Local Open Scope positive_scope.
Definition main3 : exp := Econstr 22 3 [] (Econstr 23 1 [10; 22] (Ehalt 23)).
Local Close Scope positive_scope.

Definition e3 : exp := Efun B1 main3.

Definition p3 : program :=
  match of_anf penv1 cenv1 e3 with inr p => p | inl _ => {| prog_entry := ""; prog_decls := [];
    prog_externs := []; prog_inductives := []; prog_expected := RErased |} end.

Lemma of_anf_e3 : of_anf penv1 cenv1 e3 = inr p3.
Proof. vm_compute. reflexivity. Qed.

Lemma apply_p3 : call_decl (iprog_of p3) 100 "pg_main_apply" [INum 5] = Ok (INum 10).
Proof. vm_compute. reflexivity. Qed.

Definition five : primitive_value := existT _ AstCommon.primInt 5%uint63.
Definition ten : primitive_value := existT _ AstCommon.primInt 10%uint63.

Lemma bstep_e3 :
  bstep_e pr1 cenv1 (M.empty _) e3 (Vconstr 1%positive [Vfun (M.empty _) B1 10%positive; Vconstr 3%positive []]) 0.
Proof.
  unfold e3, main3. econstructor. simpl.
  eapply BStep_constr; [reflexivity | reflexivity |].
  eapply BStep_constr; [reflexivity | reflexivity |].
  eapply BStep_halt. reflexivity.
Qed.

Lemma body_e3 rho'' :
  set_lists [11; 12]%positive [Vconstr 3%positive []; Vprim five] (def_funs B1 B1 (M.empty _) (M.empty _)) = Some rho'' ->
  bstep_e pr1 cenv1 rho'' (Eprim 13 1 [12; 12] (Ehalt 13))%positive (Vprim ten) 0.
Proof.
  intros H. simpl in H. inversion H; subst.
  eapply BStep_prim; [reflexivity | reflexivity | reflexivity | reflexivity |].
  eapply BStep_halt. reflexivity.
Qed.

Lemma ub_e3 : unique_bindings e3.
Proof. unfold e3, main3, B1. ub_go. Qed.

Lemma term_okT3 : term_okT cenv1 e3.
Proof.
  apply term_okT_of_ub; [exact ub_e3 | | |].
  - intros f t xs b Hf. apply find_def_B1 in Hf as (-> & -> & ->).
    split; [intros g Hg; vm_compute in Hg; destruct Hg | simpl; exact I].
  - vm_compute. repeat split; try reflexivity; intros; discriminate.
  - intros g Hg. vm_compute in Hg. destruct Hg as [<- | []]. apply pn_b_sound. reflexivity.
Qed.

Lemma prims_agreeT3 : prims_agreeT penv1 cenv1 (top_fds e3) pr1.
Proof.
  intros p info f' Hp Hf. unfold penv1, pr1 in *.
  rewrite M.gsspec in Hp, Hf. destruct (Coqlib.peq p 1); [| rewrite M.gempty in Hp; discriminate].
  inversion Hp; inversion Hf; subst. clear Hp Hf.
  left.
  exists 2, (fun vs => match vs with [INum a; INum b] => Some (INum (a + b)%N) | _ => None end).
  split; [reflexivity |].
  intros vs ws v HF Hv.
  destruct vs as [|[| | [[] a] |] [|[| | [[] b] |] []]]; try discriminate.
  simpl in Hv. destruct (Uint63.to_Z a + Uint63.to_Z b <? Uint63.wB)%Z eqn:Hlt; [| discriminate].
  inversion Hv; subst v.
  inversion HF as [|? wa ? ws' Ha HF']; subst. inversion HF' as [|? wb ? ws'' Hb HF'']; subst.
  inversion HF''; subst.
  inversion Ha as [| | | ? na Hna |]; subst. inversion Hb as [| | | ? nb Hnb |]; subst.
  split; [reflexivity |]. eexists; split; [reflexivity |]. constructor.
  unfold prim_value_N in *. simpl in *.
  destruct (Uint63.to_Z_bounded a) as [Ha0 Ha1]. destruct (Uint63.to_Z_bounded b) as [Hb0 Hb1].
  apply Z.leb_le in Ha0 as Ha0'. apply Z.leb_le in Hb0 as Hb0'.
  rewrite Ha0' in Hna. rewrite Hb0' in Hnb. inversion Hna; inversion Hnb; subst.
  apply Z.ltb_lt in Hlt.
  rewrite Uint63.add_spec, Z.mod_small by lia.
  replace (0 <=? Uint63.to_Z a + Uint63.to_Z b)%Z with true by (symmetry; apply Z.leb_le; lia).
  f_equal. rewrite Z2N.inj_add by lia. reflexivity.
Qed.

Lemma instance3 :
  exists fuel w, call_decl (iprog_of p3) fuel "pg_main_apply" [INum 5] = Ok w /\
    WT cenv1 (top_fds e3) (Vprim ten) w.
Proof.
  eapply (of_anf_apply_correct pr1 penv1 cenv1 e3 p3 _ 0 1%positive 10%positive (Vconstr 3%positive []) 1%positive
            [11; 12]%positive (Eprim 13 1 [12; 12] (Ehalt 13))%positive _ five 5%N (Vprim ten) 0).
  - exact ordinals_distinct1.
  - exact nullary_below1.
  - exact term_okT3.
  - apply of_anf_names_distinct with (penv := penv1) (cenv := cenv1) (e := e3); [exact of_anf_e3 | | ].
    + simpl. repeat constructor. intros [].
    + intros f [<- | []]. unfold small. vm_compute. reflexivity.
  - exact prims_agreeT3.
  - exact of_anf_e3.
  - exact bstep_e3.
  - reflexivity.
  - vm_compute. reflexivity.
  - reflexivity.
  - simpl. reflexivity.
  - reflexivity.
  - apply body_e3. simpl. reflexivity.
Qed.
