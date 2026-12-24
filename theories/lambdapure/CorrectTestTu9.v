(** * A second instance: [tu9] ([UInt8], [Option], join points, projections)

    [tu9] evaluates [optU (some 255) + optU none] in [UInt8], where [optU]
    adds 1 to the content of an option ([3] for [none]): the result is
    [(255 + 1) mod 256 + 4 = 4]. All hypotheses of
    [lambdapure_to_anf_correct_builtins] are discharged by computation. *)

From Stdlib Require Import List NArith ZArith Bool Lia.
From MetaRocq.Utils Require Import bytestring.
From CertiRocq.Common Require Import exceptionMonad.
From CertiRocq.LambdaANF Require Import term eval.
From Peregrine.lambdapure Require Import Syntax Read Eval ToANF CEval Correct Compose Builtins
  Examples CorrectTest.

Import ListNotations.
Local Open Scope bs_scope.

Definition p9 : program :=
  match program_of_string ex_tu9 with
  | inr p => p
  | inl _ => mk_program "" [] [] [] RErased
  end.
Definition e9 : exp :=
  match to_anf p9 with inr ((_, e), _) => e | inl _ => Ehalt 1%positive end.
Definition G9 : genv :=
  match anf_globals p9 first_var with inr ((G, _), _) => G | inl _ => mk_genv [] (cd p9) end.
Definition B9 : fundefs := match e9 with Efun B _ => B | _ => Fnil end.
Definition main9 : exp := match e9 with Efun _ m => m | e => e end.
Definition L9 : list_funs :=
  match anf_globals p9 first_var with
  | inr ((_, L), _) => L
  | inl _ => mk_list_funs 1%positive 1%positive 1%positive 1%positive 1%positive 1%positive
                          1%positive 1%positive 1%positive 1%positive
  end.

Lemma p9_wf : wf_prog p9 = true.
Proof. vm_compute. reflexivity. Qed.

Lemma p9_to_anf : exists env prs, to_anf p9 = inr ((env, e9), prs).
Proof. vm_compute. do 2 eexists. reflexivity. Qed.

Lemma p9_run : ceval_prog 1000 p9 = Ok (KNum 4).
Proof. vm_compute. reflexivity. Qed.

Lemma e9_shape : e9 = Efun B9 main9.
Proof. vm_compute. reflexivity. Qed.

Definition globals9 : list (string * ginfo) :=
  [("LcnfProof.Test.Mono.optU", GFun 210%positive 1 210%positive);
   ("LcnfProof.Test.Mono.tu9", GVal 211%positive);
   ("LcnfProof.Test.Mono.tu9._closed_0", GVal 212%positive);
   ("LcnfProof.Test.Mono.tu9._closed_1", GVal 213%positive);
   ("LcnfProof.Test.Mono.tu9._closed_2", GVal 214%positive);
   ("LcnfProof.Test.Mono.tu9._closed_3", GVal 215%positive);
   ("UInt8.add", GFun 216%positive 2 216%positive)].

Lemma G9_globals : g_globals G9 = globals9.
Proof. vm_compute. reflexivity. Qed.

Lemma values9 : values_of p9 =
  ["LcnfProof.Test.Mono.tu9._closed_2"; "LcnfProof.Test.Mono.tu9._closed_0";
   "LcnfProof.Test.Mono.tu9._closed_1"; "LcnfProof.Test.Mono.tu9._closed_3";
   "LcnfProof.Test.Mono.tu9"].
Proof. vm_compute. reflexivity. Qed.

Lemma main9_eq :
  main9 =
  Efun (Fcons 325%positive 20%positive []
          (Econstr 326%positive 100%positive []
             (Eletapp 327%positive 210%positive 21%positive [326%positive] (Ehalt 327%positive))) Fnil)
  (Eletapp 214%positive 325%positive 20%positive []
  (Efun (Fcons 328%positive 20%positive []
          (Eprim_val 329%positive (prim_int 255%Z)
             (Econstr 330%positive 101%positive [329%positive] (Ehalt 330%positive))) Fnil)
  (Eletapp 212%positive 328%positive 20%positive []
  (Efun (Fcons 331%positive 20%positive []
          (Eletapp 332%positive 210%positive 21%positive [212%positive] (Ehalt 332%positive)) Fnil)
  (Eletapp 213%positive 331%positive 20%positive []
  (Efun (Fcons 333%positive 20%positive []
          (Eprim 335%positive 101%positive [213%positive; 214%positive]
             (Eprim_val 336%positive (prim_int 255%Z)
                (Eprim 334%positive 106%positive [335%positive; 336%positive] (Ehalt 334%positive)))) Fnil)
  (Eletapp 215%positive 333%positive 20%positive []
  (Efun (Fcons 337%positive 20%positive [] (Ehalt 215%positive) Fnil)
  (Eletapp 211%positive 337%positive 20%positive [] (Ehalt 211%positive)))))))))).
Proof. vm_compute. reflexivity. Qed.

Lemma t9_tr_facts : tr_facts p9 G9 B9 main9.
Proof.
  split; [vm_compute; reflexivity |].
  exists 217%positive. split; [| split].
  - split.
    + intros f t xs e H. apply find_def_names in H.
      assert (Hall : forallb (fun g => Pos.ltb g 217) (fundef_names B9) = true) by (vm_compute; reflexivity).
      rewrite forallb_forall in Hall. apply Pos.ltb_lt. exact (Hall f H).
    + intros f gi H. rewrite G9_globals in H. apply lookup_In_pair in H.
      unfold globals9 in H. simpl in H.
      repeat (destruct H as [H | H]; [inversion H; subst; clear H |]); [.. | destruct H].
      all: try (split; [solve_find_def_some | split; [solve_find_def_some | split; [vm_compute; reflexivity | intros Hne; congruence]]]).
      all: split; [lia |]; split;
           [ intros (t & xs & e & Hf); revert Hf; vm_compute; intros Hf; discriminate Hf
           | split; [ intros f' Hf'; rewrite G9_globals in Hf'; apply lookup_In_pair in Hf';
                      unfold globals9 in Hf'; simpl in Hf';
                      repeat (destruct Hf' as [Hf' | Hf']; [inversion Hf'; subst; try reflexivity; clear Hf' |]);
                      destruct Hf'
                    | do 3 eexists; vm_compute; reflexivity ] ].
  - intros f n ps rt body fv ar w Hd Hg.
    rewrite G9_globals in Hg. apply lookup_In_pair in Hg. unfold globals9 in Hg. simpl in Hg.
    repeat (destruct Hg as [Hg | Hg]; [inversion Hg; subst; clear Hg |]); [.. | destruct Hg].
    all: vm_compute in Hd; try discriminate Hd.
    inversion Hd; subst.
    split; [reflexivity |]. split; [vm_compute; reflexivity |].
    do 2 eexists. exists 217%positive. do 2 eexists.
    split; [vm_compute; reflexivity |]. split; [lia |].
    split; [vm_compute; reflexivity | vm_compute; reflexivity].
  - rewrite values9, main9_eq.
    do 5 (eapply MR_value; [vm_compute; reflexivity | vm_compute; reflexivity | vm_compute; reflexivity | lia
                           | vm_compute; reflexivity |]).
    eapply MR_val_entry; vm_compute; reflexivity.
Qed.

Definition mk9 (f : string) : list var -> TM exp :=
  match builtin_impl G9 L9 f with Some (_, mk) => mk | None => fun _ _ => inl "" end.

Lemma t9_builtin_facts : builtin_facts p9 G9 B9.
Proof.
  intros f fv ar w Hg Hnone.
  pose proof Hg as Hg'.
  rewrite G9_globals in Hg'. apply lookup_In_pair in Hg'. unfold globals9 in Hg'. cbn [In] in Hg'.
  repeat (destruct Hg' as [Hg' | Hg']; [first [injection Hg' as Ef Efv Ear Ew; subst f fv ar w | discriminate Hg'] |]);
    [.. | destruct Hg'].
  all: try (exfalso; revert Hnone; vm_compute; intros Hnone; discriminate Hnone).
  exists L9, 2, (mk9 "UInt8.add"), [226%positive; 227%positive],
    (Eprim 228%positive 101%positive [226%positive; 227%positive]
       (Eprim_val 229%positive (prim_int 255%Z)
          (Eprim 230%positive 106%positive [228%positive; 229%positive] (Ehalt 230%positive)))),
    228%positive, 231%positive.
  split; [vm_compute; reflexivity |]. split; [vm_compute; reflexivity |]. split; [reflexivity |].
  split; [repeat constructor; simpl; intuition discriminate |].
  split; [repeat constructor | vm_compute; reflexivity].
Qed.

Lemma t9_bool : exists fT tT, bool_ok p9 fT tT.
Proof.
  exists 102%positive, 103%positive.
  refine (ex_intro _ (match lookup (cd_inds (cd p9)) "Bool" with Some t => t | None => [] end) _).
  split; [| split]; vm_compute; reflexivity.
Qed.

Lemma t9_builtins_in f fv ar w :
  lookup (g_globals G9) f = Some (GFun fv ar w) -> ip_decl (CEval.P p9) f = None ->
  In f proved_builtins.
Proof.
  intros Hg Hnone.
  rewrite G9_globals in Hg. apply lookup_In_pair in Hg. unfold globals9 in Hg. cbn [In] in Hg.
  repeat (destruct Hg as [Hg | Hg]; [first [injection Hg as Ef Efv Ear Ew; subst f fv ar w | discriminate Hg] |]);
    [.. | destruct Hg].
  all: try (exfalso; revert Hnone; vm_compute; intros Hnone; discriminate Hnone).
  unfold proved_builtins. apply in_or_app. right. unfold uint_builtins. simpl. tauto.
Qed.

Theorem tu9_instance :
  exists v' k, bstep_e (pr p9) (cenv p9) (M.empty _) e9 v' k /\ V (cd p9) G9 B9 (KNum 4) v'.
Proof.
  destruct p9_to_anf as (env & prs & H).
  exact (lambdapure_to_anf_correct_builtins p9 G9 B9 env e9 prs main9 1000 (KNum 4)
           p9_wf H e9_shape t9_tr_facts t9_builtin_facts t9_bool t9_builtins_in p9_run).
Qed.

Print Assumptions tu9_instance.
