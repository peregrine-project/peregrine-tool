(** * A third instance: [x02] (fixed-width fields of a structure)

    [x02] builds a structure with an object field and [UInt8], [UInt16],
    [UInt64] scalar fields, computed with [ofNat], [add], [mul] of these
    types and [Nat.mul]. All hypotheses of
    [lambdapure_to_anf_correct_builtins] are discharged by computation. *)

From Stdlib Require Import List NArith ZArith Bool Lia.
From MetaRocq.Utils Require Import bytestring.
From CertiRocq.Common Require Import exceptionMonad.
From CertiRocq.LambdaANF Require Import term eval.
From Peregrine.lambdapure Require Import Syntax Read Eval ToANF CEval Correct Compose Builtins
  Examples CorrectTest.

Import ListNotations.
Local Open Scope bs_scope.

Definition px : program :=
  match program_of_string ex_x02 with
  | inr p => p
  | inl _ => mk_program "" [] [] [] RErased
  end.
Definition ex : exp :=
  match to_anf px with inr ((_, e), _) => e | inl _ => Ehalt 1%positive end.
Definition Gx : genv :=
  match anf_globals px first_var with inr ((G, _), _) => G | inl _ => mk_genv [] (cd px) end.
Definition Bx : fundefs := match ex with Efun B _ => B | _ => Fnil end.
Definition mainx : exp := match ex with Efun _ m => m | e => e end.
Definition Lx : list_funs :=
  match anf_globals px first_var with
  | inr ((_, L), _) => L
  | inl _ => mk_list_funs 1%positive 1%positive 1%positive 1%positive 1%positive 1%positive
                          1%positive 1%positive 1%positive 1%positive
  end.


Lemma px_wf : wf_prog px = true.
Proof. vm_compute. reflexivity. Qed.

Lemma px_to_anf : exists env prs, to_anf px = inr ((env, ex), prs).
Proof. vm_compute. do 2 eexists. reflexivity. Qed.

Definition vx : kval :=
  KCtor {| ci_name := "LcnfProof.Test.Impure.SP.mk"; ci_cidx := 0; ci_size := 1; ci_usize := 0; ci_ssize := 11 |}
        [KNum 18] [(11%N, KNum 10); (1%N, KNum 9000); (9%N, KNum 16)].

Lemma px_run : ceval_prog 1000 px = Ok vx.
Proof. vm_compute. reflexivity. Qed.

Lemma ex_shape : ex = Efun Bx mainx.
Proof. vm_compute. reflexivity. Qed.

Definition globalsx : list (string * ginfo) :=
  [("LcnfProof.Test.Impure.mkSP", GFun 210%positive 1 210%positive);
   ("LcnfProof.Test.Impure.x02", GVal 211%positive);
   ("LcnfProof.Test.Impure.x02._closed_0", GVal 212%positive);
   ("UInt8.ofNat", GFun 213%positive 1 213%positive);
   ("UInt8.add", GFun 214%positive 2 214%positive);
   ("Nat.mul", GFun 215%positive 2 215%positive);
   ("UInt64.ofNat", GFun 216%positive 1 216%positive);
   ("UInt64.mul", GFun 217%positive 2 217%positive);
   ("UInt16.ofNat", GFun 218%positive 1 218%positive);
   ("UInt16.add", GFun 219%positive 2 219%positive)].

Lemma Gx_globals : g_globals Gx = globalsx.
Proof. vm_compute. reflexivity. Qed.

Lemma valuesx : values_of px = ["LcnfProof.Test.Impure.x02._closed_0"; "LcnfProof.Test.Impure.x02"].
Proof. vm_compute. reflexivity. Qed.

Lemma mainx_eq :
  mainx =
  Efun (Fcons 354%positive 20%positive []
          (Eprim_val 355%positive (prim_int 9%Z)
             (Eletapp 356%positive 210%positive 21%positive [355%positive] (Ehalt 356%positive))) Fnil)
  (Eletapp 212%positive 354%positive 20%positive []
  (Efun (Fcons 357%positive 20%positive [] (Ehalt 212%positive) Fnil)
  (Eletapp 211%positive 357%positive 20%positive [] (Ehalt 211%positive)))).
Proof. vm_compute. reflexivity. Qed.

Lemma tx_tr_facts : tr_facts px Gx Bx mainx.
Proof.
  split; [vm_compute; reflexivity |].
  exists 220%positive. split; [| split].
  - split.
    + intros f t xs e H. apply find_def_names in H.
      assert (Hall : forallb (fun g => Pos.ltb g 220) (fundef_names Bx) = true) by (vm_compute; reflexivity).
      rewrite forallb_forall in Hall. apply Pos.ltb_lt. exact (Hall f H).
    + intros f gi H. rewrite Gx_globals in H. apply lookup_In_pair in H.
      unfold globalsx in H. simpl in H.
      repeat (destruct H as [H | H]; [inversion H; subst; clear H |]); [.. | destruct H].
      all: try (split; [solve_find_def_some | split; [solve_find_def_some | split; [vm_compute; reflexivity | intros Hne; congruence]]]).
      all: split; [lia |]; split;
           [ intros (t & xs & e & Hf); revert Hf; vm_compute; intros Hf; discriminate Hf
           | split; [ intros f' Hf'; rewrite Gx_globals in Hf'; apply lookup_In_pair in Hf';
                      unfold globalsx in Hf'; simpl in Hf';
                      repeat (destruct Hf' as [Hf' | Hf']; [inversion Hf'; subst; try reflexivity; clear Hf' |]);
                      destruct Hf'
                    | do 3 eexists; vm_compute; reflexivity ] ].
  - intros f n ps rt body fv ar w Hd Hg.
    rewrite Gx_globals in Hg. apply lookup_In_pair in Hg. unfold globalsx in Hg. simpl in Hg.
    repeat (destruct Hg as [Hg | Hg]; [inversion Hg; subst; clear Hg |]); [.. | destruct Hg].
    all: vm_compute in Hd; try discriminate Hd.
    inversion Hd; subst.
    split; [reflexivity |]. split; [vm_compute; reflexivity |].
    do 2 eexists. exists 220%positive. do 2 eexists.
    split; [vm_compute; reflexivity |]. split; [lia |].
    split; [vm_compute; reflexivity | vm_compute; reflexivity].
  - rewrite valuesx, mainx_eq.
    do 2 (eapply MR_value; [vm_compute; reflexivity | vm_compute; reflexivity | vm_compute; reflexivity | lia
                           | vm_compute; reflexivity |]).
    eapply MR_val_entry; vm_compute; reflexivity.
Qed.

(** Computed witnesses for [builtin_facts]. *)
Definition mkx (f : string) : list var -> TM exp :=
  match builtin_impl Gx Lx f with Some (_, mk) => mk | None => fun _ _ => inl "" end.
Definition arx (f : string) : nat :=
  match builtin_impl Gx Lx f with Some (a, _) => a | None => 0 end.
Definition psx (fv : var) : list var :=
  match find_def fv Bx with Some (_, ps, _) => ps | None => [] end.
Definition bx (fv : var) : exp :=
  match find_def fv Bx with Some (_, _, b) => b | None => Ehalt 1%positive end.
Definition s1x (fv : var) : positive := Pos.succ (fold_left Pos.max (psx fv) 1%positive).
Definition s2x (f : string) (fv : var) : positive :=
  match mkx f (psx fv) (s1x fv) with inr (_, s) => s | inl _ => 1%positive end.

Lemma pos_nodup_NoDup (l : list positive) : pos_nodup l = true -> NoDup l.
Proof.
  induction l as [| x l IH]; simpl; intros H; [constructor |].
  apply andb_prop in H as [Hn H]. constructor; [| exact (IH H)].
  intros Hin. apply negb_true_iff in Hn.
  rewrite (proj2 (existsb_exists _ _)) in Hn; [discriminate |].
  exists x. split; [exact Hin | apply Pos.eqb_refl].
Qed.

Lemma forallb_lt_Forall (l : list positive) s :
  forallb (fun x => Pos.ltb x s) l = true -> Forall (fun x => (x < s)%positive) l.
Proof.
  intros H. apply Forall_forall. intros x Hx. rewrite forallb_forall in H.
  apply Pos.ltb_lt. exact (H x Hx).
Qed.

Lemma tx_builtin_facts : builtin_facts px Gx Bx.
Proof.
  intros f fv ar w Hg Hnone.
  pose proof Hg as Hg'.
  rewrite Gx_globals in Hg'. apply lookup_In_pair in Hg'. unfold globalsx in Hg'. cbn [In] in Hg'.
  repeat (destruct Hg' as [Hg' | Hg']; [first [injection Hg' as Ef Efv Ear Ew; subst f fv ar w | discriminate Hg'] |]);
    [.. | destruct Hg'].
  all: try (exfalso; revert Hnone; vm_compute; intros Hnone; discriminate Hnone).
  all: match goal with
       | |- exists L ar' mk ps b s1 s2, builtin_impl _ _ ?f = _ /\ find_def ?fv _ = _ /\ _ =>
         exists Lx, (arx f), (mkx f), (psx fv), (bx fv), (s1x fv), (s2x f fv)
       end.
  all: split; [vm_compute; reflexivity |]; split; [vm_compute; reflexivity |];
       split; [vm_compute; reflexivity |];
       split; [apply pos_nodup_NoDup; vm_compute; reflexivity |];
       split; [apply forallb_lt_Forall; vm_compute; reflexivity | vm_compute; reflexivity].
Qed.

Lemma tx_bool : exists fT tT, bool_ok px fT tT.
Proof.
  exists (fst (cd_bool_tags (cd px))), (snd (cd_bool_tags (cd px))).
  refine (ex_intro _ (match lookup (cd_inds (cd px)) "Bool" with Some t => t | None => [] end) _).
  split; [| split]; vm_compute; reflexivity.
Qed.

Lemma tx_builtins_in f fv ar w :
  lookup (g_globals Gx) f = Some (GFun fv ar w) -> ip_decl (CEval.P px) f = None ->
  In f proved_builtins.
Proof.
  intros Hg Hnone.
  rewrite Gx_globals in Hg. apply lookup_In_pair in Hg. unfold globalsx in Hg. cbn [In] in Hg.
  repeat (destruct Hg as [Hg | Hg]; [first [injection Hg as Ef Efv Ear Ew; subst f fv ar w | discriminate Hg] |]);
    [.. | destruct Hg].
  all: try (exfalso; revert Hnone; vm_compute; intros Hnone; discriminate Hnone).
  all: unfold proved_builtins, nat_builtins, uint_builtins; apply in_or_app; simpl; tauto.
Qed.

Theorem x02_instance :
  exists v' k, bstep_e (pr px) (cenv px) (M.empty _) ex v' k /\ V (cd px) Gx Bx vx v'.
Proof.
  destruct px_to_anf as (env & prs & H).
  exact (lambdapure_to_anf_correct_builtins px Gx Bx env ex prs mainx 1000 vx
           px_wf H ex_shape tx_tr_facts tx_builtin_facts tx_bool tx_builtins_in px_run).
Qed.

Print Assumptions x02_instance.
