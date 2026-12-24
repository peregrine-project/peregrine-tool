(** * An instance of the correctness theorem: [t04] (fib 15 = 610)

    The hypotheses of [lambdapure_to_anf_correct] that are computable are
    discharged by computation: well-formedness, the translation, the checked
    run. The conclusion of the theorem for this program is then proved
    directly, independently of the hypotheses [H_*]: CertiRocq's evaluator
    [bstep_f] runs the translated term to the 63-bit integer 610, and
    [bstep_f_sound] gives the [bstep_e] derivation. *)

From Stdlib Require Import List NArith ZArith Bool Lia.
From MetaRocq.Utils Require Import bytestring.
From CertiRocq.Common Require Import exceptionMonad.
From CertiRocq.LambdaANF Require Import term eval.
From Peregrine.lambdapure Require Import Syntax Read Eval ToANF CEval Correct Examples.

Import ListNotations.
Local Open Scope bs_scope.

Definition p04 : program :=
  match program_of_string ex_t04 with
  | inr p => p
  | inl _ => mk_program "" [] [] [] RErased
  end.

Lemma p04_wf : wf_prog p04 = true.
Proof. vm_compute. reflexivity. Qed.

Definition e04 : exp :=
  match to_anf p04 with inr ((_, e), _) => e | inl _ => Ehalt 1%positive end.

Lemma p04_to_anf : exists env prs, to_anf p04 = inr ((env, e04), prs).
Proof. vm_compute. do 2 eexists. reflexivity. Qed.

Lemma p04_run : ceval_prog 1000 p04 = Ok (KNum 610).
Proof. vm_compute. reflexivity. Qed.

(** The Lean interpreter's result, as exported. *)
Lemma p04_expected : prog_expected p04 = RNum 610.
Proof. vm_compute. reflexivity. Qed.

Lemma p04_bstep_f : bstep_f (pr p04) (cenv p04) (M.empty _) e04 10000 = Ret (inr (num_val 610)).
Proof. vm_compute. reflexivity. Qed.

(** The conclusion of [lambdapure_to_anf_correct] for [t04], for every [G]
    and [B]. *)
Theorem t04_correct G B :
  exists v' k, bstep_e (pr p04) (cenv p04) (M.empty _) e04 v' k /\ V (cd p04) G B (KNum 610) v'.
Proof.
  destruct (bstep_f_sound _ _ _ _ _ _ p04_bstep_f) as [k Hk].
  exists (num_val 610), k. split; [exact Hk |]. apply V_num. reflexivity.
Qed.

(** ** The hypotheses of the main theorem for [t04] *)

(** The globals of the translation, as [to_anf_tm] allocates them. *)
Local Notation "x <- m ;; k" := (tbind m (fun x => k)) (at level 61, m at next level, right associativity).

Definition anf_globals (p : program) : TM (genv * list_funs) :=
  let ds := prog_decls p in
  let cd := build_cenv (prog_inductives p) in
  let G0 := mk_genv [] cd in
  L <- (s <- fresh ;; l <- fresh ;; n <- fresh ;; st <- fresh ;; po <- fresh ;; rp <- fresh ;; pw <- fresh ;;
        is <- fresh ;; ig <- fresh ;; ia <- fresh ;;
        tret (mk_list_funs s l n st po rp pw is ig ia)) ;;
  let inblock := closed_in_block ds in
  let paps := dedup (flat_map (fun d => match decl_body d with Some b => code_paps b | None => [] end) ds) in
  let declared := map decl_name (List.filter (fun d => match decl_body d with Some _ => true | None => false end) ds) in
  let externs := dedup (List.filter (fun n => negb (mem n declared))
                               (flat_map (fun d => match decl_body d with Some b => code_refs b | None => [] end) ds)) in
  fun_globals <- tmap (fun d =>
                         if is_closed d && negb (mem (decl_name d) inblock) then
                           v <- fresh ;; tret (decl_name d, GVal v)
                         else
                           fv <- fresh ;;
                           w <- (if Nat.leb 2 (decl_arity d) && mem (decl_name d) paps then fresh else tret fv) ;;
                           tret (decl_name d, GFun fv (decl_arity d) w))
                      (List.filter (fun d => match decl_body d with Some _ => true | None => false end) ds) ;;
  ext_globals <- tmap (fun n =>
                         match builtin_impl G0 L n with
                         | Some (ar, _) =>
                           fv <- fresh ;;
                           w <- (if Nat.leb 2 ar && mem n paps then fresh else tret fv) ;;
                           tret [(n, GFun fv ar w)]
                         | None => tret []
                         end) externs ;;
  tret (mk_genv (app fun_globals (concat ext_globals)) cd, L).

Definition G04 : genv :=
  match anf_globals p04 first_var with inr ((G, _), _) => G | inl _ => mk_genv [] (cd p04) end.

Definition B04 : fundefs := match e04 with Efun B _ => B | _ => Fnil end.
Definition main04 : exp := match e04 with Efun _ m => m | e => e end.

Lemma e04_shape : e04 = Efun B04 main04.
Proof. vm_compute. reflexivity. Qed.

Lemma main04_eq :
  main04 =
  Efun (Fcons 360%positive 20%positive []
          (Eprim_val 361%positive (prim_int 15%Z)
             (Eletapp 362%positive 210%positive 21%positive [361%positive] (Ehalt 362%positive))) Fnil)
       (Eletapp 212%positive 360%positive 20%positive []
          (Efun (Fcons 363%positive 20%positive [] (Ehalt 212%positive) Fnil)
                (Eletapp 211%positive 363%positive 20%positive [] (Ehalt 211%positive)))).
Proof. vm_compute. reflexivity. Qed.

Fixpoint fundef_names (B : fundefs) : list var :=
  match B with Fcons f _ _ _ B => f :: fundef_names B | Fnil => [] end.

Lemma find_def_names f (B : fundefs) d : find_def f B = Some d -> In f (fundef_names B).
Proof.
  induction B as [g t xs e B IH |]; simpl; [| discriminate].
  destruct (M.elt_eq f g) as [-> | _]; [left; reflexivity | intros H; right; auto].
Qed.

Lemma lookup_In_pair {A} (l : list (string * A)) k a : lookup l k = Some a -> In (k, a) l.
Proof.
  induction l as [| [k0 a0] l IH]; simpl; [discriminate |].
  destruct (k =? k0) eqn:E; intros H; [inversion H; subst; left; f_equal; symmetry; apply bs_eqb_eq; exact E | right; auto].
Qed.

Lemma find_decl_In ds f d : find_decl ds f = Some d -> In d ds /\ decl_name d = f.
Proof.
  induction ds as [| d0 ds IH]; simpl; [discriminate |].
  destruct (decl_name d0 =? f) eqn:E; intros H; [inversion H; subst; split; [left; reflexivity | apply bs_eqb_eq; exact E] |].
  destruct (IH H). auto.
Qed.

Ltac solve_find_def_some := do 3 eexists; vm_compute; reflexivity.

Definition globals04 : list (string * ginfo) :=
  [("LcnfProof.Test.fib", GFun 210%positive 1 210%positive);
   ("LcnfProof.Test.t04", GVal 211%positive);
   ("LcnfProof.Test.t04._closed_0", GVal 212%positive);
   ("Nat.decEq", GFun 213%positive 2 213%positive);
   ("Nat.sub", GFun 214%positive 2 214%positive);
   ("Nat.add", GFun 215%positive 2 215%positive)].

Lemma G04_globals : g_globals G04 = globals04.
Proof. vm_compute. reflexivity. Qed.

Lemma values04 : values_of p04 = ["LcnfProof.Test.t04._closed_0"; "LcnfProof.Test.t04"].
Proof. vm_compute. reflexivity. Qed.

Lemma t04_tr_facts : tr_facts p04 G04 B04 main04.
Proof.
  split; [vm_compute; reflexivity |].
  exists 216%positive. split; [| split].
  - split.
    + intros f t xs e H. apply find_def_names in H.
      assert (Hall : forallb (fun g => Pos.ltb g 216) (fundef_names B04) = true) by (vm_compute; reflexivity).
      rewrite forallb_forall in Hall. apply Pos.ltb_lt. exact (Hall f H).
    + intros f gi H. rewrite G04_globals in H. apply lookup_In_pair in H.
      unfold globals04 in H. simpl in H.
      repeat (destruct H as [H | H]; [inversion H; subst; clear H |]); [.. | destruct H].
      all: try (split; [solve_find_def_some | split; [solve_find_def_some | split; [vm_compute; reflexivity | intros Hne; congruence]]]).
      all: split; [lia |]; split;
           [ intros (t & xs & e & Hf); vm_compute in Hf; discriminate Hf
           | split; [ intros f' Hf'; rewrite G04_globals in Hf'; apply lookup_In_pair in Hf';
                      unfold globals04 in Hf'; simpl in Hf';
                      repeat (destruct Hf' as [Hf' | Hf']; [inversion Hf'; subst; try reflexivity; clear Hf' |]);
                      destruct Hf'
                    | do 3 eexists; vm_compute; reflexivity ] ].
  - intros f n ps rt body fv ar w Hd Hg.
    rewrite G04_globals in Hg. apply lookup_In_pair in Hg. unfold globals04 in Hg. simpl in Hg.
    repeat (destruct Hg as [Hg | Hg]; [inversion Hg; subst; clear Hg |]); [.. | destruct Hg].
    all: vm_compute in Hd; try discriminate Hd.
    inversion Hd; subst.
    split; [reflexivity |]. split; [vm_compute; reflexivity |].
    do 2 eexists. exists 216%positive. do 2 eexists.
    split; [vm_compute; reflexivity |]. split; [lia |].
    split; [vm_compute; reflexivity | vm_compute; reflexivity].
  - rewrite values04, main04_eq.
    eapply MR_value; [vm_compute; reflexivity | vm_compute; reflexivity | vm_compute; reflexivity | lia
                     | vm_compute; reflexivity |].
    eapply MR_value; [vm_compute; reflexivity | vm_compute; reflexivity | vm_compute; reflexivity | lia
                     | vm_compute; reflexivity |].
    eapply MR_val_entry; vm_compute; reflexivity.
Qed.

