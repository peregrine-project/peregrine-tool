(** * The hypotheses of the λpure to λANF theorem, computed

    [failed_checks p e] lists the hypotheses of [lambdapure_pipeline_all]
    ([IntPipeline.v]) that do not hold on the program [p] with translation
    [e]. The commands [peregrine lambdapure c|wasm|anf] compute it.
    [lambdapure_run_correct] is the theorem for the function that the commands
    run, CertiRocq's [run_anf_pipeline]: it has no hypothesis on the fresh
    variable, because [run_anf_pipeline] starts from [max_var e + 1]. *)

From Stdlib Require Import List NArith ZArith Bool Lia.
From MetaRocq.Utils Require Import bytestring.
From CertiRocq.Common Require Import compM.
From CertiRocq.LambdaANF Require Import term eval toplevel toplevel_theorems rel_comp identifiers state.
From Peregrine.lambdapure Require Import Syntax Eval ToANF CEval CEvalErase Correct Compose Builtins BuiltinsMore
  TrFacts AnfChecks Main IntClose IntPipeline.

Import ListNotations.
Local Open Scope bs_scope.

Definition check (msg : string) (b : bool) : list string := if b then [] else [msg].

(** The checks of the program. *)
Definition failed_program_checks (p : program) : list string :=
  check "wf_prog: the names of the declarations and constructors are not distinct, or not distinct from the builtins, or a literal has no known enumeration type" (wf_prog p)
  ++ check "tr_ok: a constant is used before its declaration, or with a wrong number of arguments" (tr_ok p)
  ++ check "uses_proved_builtins_all: a builtin without a proved specification is called, or List, Int, Bool or the strings do not have Lean's layout" (uses_proved_builtins_all p).

Definition failed_checks (p : program) (e : exp) : list string :=
  failed_program_checks p
  ++ check "anf_ok: the lambda ANF term is not closed or binds a variable twice" (anf_ok e).

(** The run of the checked interpreter: [None] when it returns a value. *)
Definition failed_run (fuel : nat) (p : program) : list string :=
  match ceval_prog fuel p with
  | Ok _ => []
  | Stuck m => ["ceval_prog: the checked interpreter is stuck (" ++ m ++ "): a number of 2^63 or more, or a value outside the theorem"]
  | Timeout => ["ceval_prog: the checked interpreter needs more fuel (--eval-fuel)"]
  end.

Lemma check_nil msg b : check msg b = [] -> b = true.
Proof. destruct b; [reflexivity | discriminate]. Qed.

Lemma failed_checks_nil p e :
  failed_checks p e = [] ->
  wf_prog p = true /\ tr_ok p = true /\ uses_proved_builtins_all p = true /\ anf_ok e = true.
Proof.
  unfold failed_checks, failed_program_checks. intros H.
  apply app_eq_nil in H as [H H4]. apply app_eq_nil in H as [H1 H]. apply app_eq_nil in H as [H2 H3].
  repeat split; eapply check_nil; eassumption.
Qed.

(** [run_anf_pipeline] is [anf_pipeline] from a fresh state. *)
Lemma run_anf_pipeline_inv nv opts prims ce ctag itag nenv fenv rho e t' log :
  run_anf_pipeline nv opts (prims, ce, ctag, itag, nenv, fenv, rho, e) = (compM.Ret t', log) ->
  exists c c', (max_var e 1 < next_var c)%positive /\ anf_pipeline nv opts e c = (compM.Ret (snd t'), c').
Proof.
  unfold run_anf_pipeline. intros H.
  match type of H with context [anf_pipeline nv opts e ?c] =>
    exists c; destruct (anf_pipeline nv opts e c) as [r c'] eqn:E end.
  exists c'. destruct r as [s | e']; [discriminate |].
  split; [simpl; lia |].
  destruct c'. injection H as <- _. reflexivity.
Qed.

(** If no check fails and the checked interpreter returns [v], then the
    interpreter of [Eval.v] returns the erasure of [v], and the λANF term
    [t'] that the command hands to the code generator evaluates to a value
    related to [v]. *)
Theorem lambdapure_run_correct (p : program) (t t' : LambdaANF_FullTerm) prs fuel v nv opts log :
  to_anf p = inr (t, prs) ->
  failed_checks p (snd t) = [] ->
  run_anf_pipeline nv opts t = (compM.Ret t', log) ->
  ceval_prog fuel p = Ok v ->
  eval_decl (iprog_of p) fuel (prog_entry p) = Ok (erase v) /\
  exists G B main v' v'' n,
    snd t = Efun B main /\ anf_globals_of p = Some G /\
    bstep_e (pr p) (cenv p) (M.empty _) (snd t') v'' n /\ V (cd p) G B v v' /\ value_ref_cc v' v''.
Proof.
  intros Ht Hc Hrun Hv. apply failed_checks_nil in Hc as (H1 & H2 & H3 & H4).
  destruct t as [[[[[[[prims ce] ctag] itag] nenv] fenv] rho] e]. cbn [snd] in *.
  destruct (run_anf_pipeline_inv _ _ _ _ _ _ _ _ _ _ _ _ Hrun) as (c & c' & Hmax & Hp).
  exact (lambdapure_pipeline_all p _ e prs fuel v nv opts c (snd t') c' H1 H2 H3 Ht H4 Hmax Hp Hv).
Qed.

Print Assumptions lambdapure_run_correct.
