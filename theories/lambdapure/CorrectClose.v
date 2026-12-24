(** * Instances of the main theorem for the exported examples

    [closed_instance] is [lambdapure_to_anf_closed] with the translation and
    the checked run computed. For each example, the decidable conditions
    ([wf_prog], [tr_ok], [uses_proved_builtins], the success of the
    translation and of the checked run) are discharged by [vm_compute] in the
    goal. [tv7] calls [Array.mkEmpty] and [Array.push], whose specification is
    not proved: [uses_proved_builtins p7] is [false]. *)

From Stdlib Require Import List NArith ZArith Bool Lia.
From MetaRocq.Utils Require Import bytestring.
From CertiRocq.LambdaANF Require Import term eval.
From Peregrine.lambdapure Require Import Syntax Read Eval ToANF CEval CEvalErase Correct Builtins
  BuiltinsMore TrFacts Main Examples.

Import ListNotations.
Local Open Scope bs_scope.

Definition prog_of (s : string) : program :=
  match program_of_string s with inr p => p | inl _ => mk_program "" [] [] [] RErased end.

Definition anf_term (p : program) : exp :=
  match to_anf p with inr ((_, e), _) => e | inl _ => Ehalt 1%positive end.

Definition crun (p : program) (fuel : nat) : kval :=
  match ceval_prog fuel p with Ok v => v | _ => KErased end.

Definition anf_succeeds (p : program) : bool :=
  match to_anf p with inr _ => true | inl _ => false end.

Definition run_succeeds (p : program) (fuel : nat) : bool :=
  match ceval_prog fuel p with Ok _ => true | _ => false end.

Lemma closed_instance (p : program) (fuel : nat) :
  wf_prog p = true -> tr_ok p = true -> uses_proved_builtins p = true ->
  anf_succeeds p = true -> run_succeeds p fuel = true ->
  exists G B main, anf_term p = Efun B main /\ anf_globals_of p = Some G /\
    eval_decl (iprog_of p) fuel (prog_entry p) = Ok (erase (crun p fuel)) /\
    exists v' k, bstep_e (pr p) (cenv p) (M.empty _) (anf_term p) v' k /\ V (cd p) G B (crun p fuel) v'.
Proof.
  intros Hwf Hok Hu Ha Hr. unfold anf_succeeds in Ha. unfold run_succeeds in Hr.
  unfold anf_term, crun.
  destruct (to_anf p) as [err | [[env e] prs]] eqn:Ht; [discriminate Ha |].
  destruct (ceval_prog fuel p) as [v | | ] eqn:Hrun; try discriminate Hr.
  exact (lambdapure_to_anf_closed p env e prs fuel v Hwf Hok Hu Ht Hrun).
Qed.

Ltac solve_instance := apply closed_instance; vm_compute; reflexivity.

Definition p04 := prog_of ex_t04.
Definition p14 := prog_of ex_t14.
Definition p22 := prog_of ex_t22.
Definition p32 := prog_of ex_t32.
Definition p37 := prog_of ex_t37.
Definition p9 := prog_of ex_tu9.
Definition p7 := prog_of ex_tv7.
Definition px02 := prog_of ex_x02.
Definition px06 := prog_of ex_x06.
Definition px08 := prog_of ex_x08.

Notation instance p fuel :=
  (exists G B main, anf_term p = Efun B main /\ anf_globals_of p = Some G /\
    eval_decl (iprog_of p) fuel (prog_entry p) = Ok (erase (crun p fuel)) /\
    exists v' k, bstep_e (pr p) (cenv p) (M.empty _) (anf_term p) v' k /\ V (cd p) G B (crun p fuel) v')
  (only parsing).

Theorem t04_closed : instance p04 4000. Proof. solve_instance. Qed.
Theorem t14_closed : instance p14 4000. Proof. solve_instance. Qed.
Theorem t22_closed : instance p22 4000. Proof. solve_instance. Qed.
Theorem t32_closed : instance p32 4000. Proof. solve_instance. Qed.
Theorem t37_closed : instance p37 4000. Proof. solve_instance. Qed.
Theorem tu9_closed : instance p9 4000. Proof. solve_instance. Qed.
Theorem x02_closed : instance px02 4000. Proof. solve_instance. Qed.
Theorem x06_closed : instance px06 4000. Proof. solve_instance. Qed.
Theorem x08_closed : instance px08 4000. Proof. solve_instance. Qed.

Lemma tv7_not_covered : uses_proved_builtins p7 = false.
Proof. vm_compute. reflexivity. Qed.

(** The results of the checked runs. *)
Eval vm_compute in map (fun p => crun p 4000) [p04; p14; p22; p32; p37; p9; px02; px06; px08].

Print Assumptions t04_closed.
Print Assumptions x08_closed.
