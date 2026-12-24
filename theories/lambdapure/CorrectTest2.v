(** * The builtins of [t04], and the main theorem on [t04] *)

From Stdlib Require Import List NArith ZArith Bool Lia.
From MetaRocq.Utils Require Import bytestring.
From CertiRocq.Common Require Import exceptionMonad.
From CertiRocq.LambdaANF Require Import term eval.
From Peregrine.lambdapure Require Import Syntax Read Eval ToANF CEval Correct Compose Builtins
  Examples CorrectTest.

Import ListNotations.
Local Open Scope bs_scope.

(** *** The builtins of [t04]

    [t04] calls [Nat.decEq], [Nat.sub] and [Nat.add]. Their specifications
    follow from the generic lemmas of [Builtins.v]; the hypotheses of these
    (the bodies of the functions in the block, the [Bool] tags) are checked
    by computation. *)

Lemma B04_215 : find_def 215%positive B04 =
  Some (ft 2, [263%positive; 264%positive], Eprim 265%positive 101%positive [263%positive; 264%positive] (Ehalt 265%positive)).
Proof. vm_compute. reflexivity.  Qed.
Lemma B04_213 : find_def 213%positive B04 =
  Some (ft 2, [255%positive; 256%positive], Eprim 257%positive 111%positive [255%positive; 256%positive] (Ehalt 257%positive)).
Proof. vm_compute. reflexivity.  Qed.
Lemma B04_214 : find_def 214%positive B04 =
  Some (ft 2, [258%positive; 259%positive],
        Eprim 260%positive 113%positive [259%positive; 258%positive]
          (Ecase 260%positive
             [(101%positive, Eprim 261%positive 102%positive [258%positive; 259%positive] (Ehalt 261%positive));
              (100%positive, Eprim_val 262%positive (prim_int 0%Z) (Ehalt 262%positive))])).
Proof. vm_compute. reflexivity.  Qed.

Lemma bool04 : bool_ok p04 100%positive 101%positive.
Proof.
  refine (ex_intro _ (match lookup (cd_inds (cd p04)) "Bool" with Some t => t | None => [] end) _).
  split; [| split]; vm_compute; reflexivity.
Qed.

Lemma t04_builtins fuel : H_builtins p04 fuel G04 B04.
Proof.
  apply H_builtins_of_spec. intros f Hnone fv ar w vs ws r g Hg.
  pose proof Hg as Hg'.
  rewrite G04_globals in Hg'. apply lookup_In_pair in Hg'. unfold globals04 in Hg'. cbn [In] in Hg'.
  repeat (destruct Hg' as [Hg' | Hg']; [first [injection Hg' as Ef Efv Ear Ew; subst f fv ar w | discriminate Hg'] |]);
    [.. | destruct Hg'].
  all: try (exfalso; revert Hnone; vm_compute; intros Hnone; discriminate Hnone).
  - (* Nat.decEq *)
    apply (spec_Nat_eq p04 G04 B04 "Nat.decEq" 100%positive 101%positive 213%positive 213%positive 255%positive 256%positive 257%positive
             (or_intror eq_refl) bool04 Hg B04_213 ltac:(discriminate) _ _ _ vs ws r g Hg).
  - (* Nat.sub *)
    destruct (M.get 100%positive (cenv p04)) as [i1 |] eqn:E1;
      [| exfalso; revert E1; vm_compute; intros E1; discriminate E1].
    destruct (M.get 101%positive (cenv p04)) as [i2 |] eqn:E2;
      [| exfalso; revert E2; vm_compute; intros E2; discriminate E2].
    assert (Hind : ctor_ind_tag i1 = ctor_ind_tag i2).
    { revert E1 E2. vm_compute. intros E1 E2. injection E1 as <-. injection E2 as <-. reflexivity. }
    apply (spec_Nat_sub p04 G04 B04 100%positive 101%positive i1 i2 214%positive 214%positive 258%positive 259%positive 260%positive 261%positive 262%positive
             bool04 ltac:(discriminate) E1 E2 Hind Hg B04_214
             ltac:(discriminate) ltac:(discriminate) ltac:(discriminate) _ _ _ vs ws r g Hg).
  - (* Nat.add *)
    apply (spec_Nat_add p04 G04 B04 215%positive 215%positive 263%positive 264%positive 265%positive Hg B04_215 ltac:(discriminate)
             _ _ _ vs ws r g Hg).
Qed.

(** *** The main theorem on [t04]

    All hypotheses of [lambdapure_to_anf_run] are discharged: [wf_prog],
    [to_anf] and the shape of its output and the run of the checked
    interpreter by computation, [tr_facts] in [CorrectTest.v], and
    [H_builtins] above. *)
Theorem t04_instance :
  eval_decl (iprog_of p04) 1000 (prog_entry p04) = Ok (erase (KNum 610)) /\
  exists v' k, bstep_e (pr p04) (cenv p04) (M.empty _) e04 v' k /\ V (cd p04) G04 B04 (KNum 610) v'.
Proof.
  destruct p04_to_anf as (env & prs & H).
  eapply lambdapure_to_anf_run;
    [exact p04_wf | exact H | exact e04_shape | exact t04_tr_facts | apply t04_builtins | exact p04_run].
Qed.


(** *** [t04] through [lambdapure_to_anf_correct_nat]

    The same instance from [builtin_facts] (checked by computation) and the
    generic proofs of the [Nat] builtins, without [t04_builtins]. *)

Definition L04 : list_funs :=
  match anf_globals p04 first_var with
  | inr ((_, L), _) => L
  | inl _ => mk_list_funs 1%positive 1%positive 1%positive 1%positive 1%positive 1%positive 1%positive 1%positive 1%positive 1%positive
  end.

Definition mk04 (f : string) : list var -> TM exp :=
  match builtin_impl G04 L04 f with Some (_, mk) => mk | None => fun _ _ => inl "" end.

Lemma t04_builtin_facts : builtin_facts p04 G04 B04.
Proof.
  intros f fv ar w Hg Hnone.
  pose proof Hg as Hg'.
  rewrite G04_globals in Hg'. apply lookup_In_pair in Hg'. unfold globals04 in Hg'. cbn [In] in Hg'.
  repeat (destruct Hg' as [Hg' | Hg']; [first [injection Hg' as Ef Efv Ear Ew; subst f fv ar w | discriminate Hg'] |]);
    [.. | destruct Hg'].
  all: try (exfalso; revert Hnone; vm_compute; intros Hnone; discriminate Hnone).
  - exists L04, 2, (mk04 "Nat.decEq"), [255%positive; 256%positive],
      (Eprim 257%positive 111%positive [255%positive; 256%positive] (Ehalt 257%positive)),
      257%positive, 258%positive.
    split; [vm_compute; reflexivity |]. split; [exact B04_213 |]. split; [reflexivity |].
    split; [repeat constructor; simpl; intuition discriminate |].
    split; [repeat constructor | vm_compute; reflexivity].
  - exists L04, 2, (mk04 "Nat.sub"), [258%positive; 259%positive],
      (Eprim 260%positive 113%positive [259%positive; 258%positive]
          (Ecase 260%positive
             [(101%positive, Eprim 261%positive 102%positive [258%positive; 259%positive] (Ehalt 261%positive));
              (100%positive, Eprim_val 262%positive (prim_int 0%Z) (Ehalt 262%positive))])),
      260%positive, 263%positive.
    split; [vm_compute; reflexivity |]. split; [exact B04_214 |]. split; [reflexivity |].
    split; [repeat constructor; simpl; intuition discriminate |].
    split; [repeat constructor | vm_compute; reflexivity].
  - exists L04, 2, (mk04 "Nat.add"), [263%positive; 264%positive],
      (Eprim 265%positive 101%positive [263%positive; 264%positive] (Ehalt 265%positive)),
      265%positive, 266%positive.
    split; [vm_compute; reflexivity |]. split; [exact B04_215 |]. split; [reflexivity |].
    split; [repeat constructor; simpl; intuition discriminate |].
    split; [repeat constructor | vm_compute; reflexivity].
Qed.

Lemma t04_nat_only f fv ar w :
  lookup (g_globals G04) f = Some (GFun fv ar w) -> ip_decl (CEval.P p04) f = None -> In f nat_builtins.
Proof.
  intros Hg Hnone.
  rewrite G04_globals in Hg. apply lookup_In_pair in Hg. unfold globals04 in Hg. cbn [In] in Hg.
  repeat (destruct Hg as [Hg | Hg]; [first [injection Hg as Ef Efv Ear Ew; subst f fv ar w | discriminate Hg] |]);
    [.. | destruct Hg].
  all: try (exfalso; revert Hnone; vm_compute; intros Hnone; discriminate Hnone).
  all: unfold nat_builtins; simpl; tauto.
Qed.

Theorem t04_instance_nat :
  exists v' k, bstep_e (pr p04) (cenv p04) (M.empty _) e04 v' k /\ V (cd p04) G04 B04 (KNum 610) v'.
Proof.
  destruct p04_to_anf as (env & prs & H).
  exact (lambdapure_to_anf_correct_nat p04 G04 B04 env e04 prs main04 1000 (KNum 610)
           p04_wf H e04_shape t04_tr_facts t04_builtin_facts
           (ex_intro _ 100%positive (ex_intro _ 101%positive bool04)) t04_nat_only p04_run).
Qed.

Print Assumptions lambdapure_to_anf_correct.
Print Assumptions lambdapure_to_anf_run.
Print Assumptions lambdapure_to_anf_correct_spec.
Print Assumptions lambdapure_to_anf_pipeline.
Print Assumptions t04_instance.
Print Assumptions lambdapure_to_anf_correct_nat.
Print Assumptions t04_instance_nat.
Print Assumptions lambdapure_to_anf_correct_builtins.
