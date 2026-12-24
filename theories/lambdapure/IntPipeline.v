(** * The pipeline corollary with all proved builtins
    [lambdapure_pipeline_checked] of [Main.v] with
    [uses_proved_builtins_all] ([IntClose.v]). *)
From Stdlib Require Import List NArith ZArith Bool Lia.
From MetaRocq.Utils Require Import bytestring.
From CertiRocq.Common Require Import compM.
From CertiRocq.LambdaANF Require Import term eval toplevel toplevel_theorems rel_comp identifiers state.
From Peregrine.lambdapure Require Import Syntax Eval ToANF CEval CEvalErase Correct Compose Builtins BuiltinsMore
  TrFacts AnfChecks Main IntClose.

Import ListNotations.

(** The pipeline corollary of [Main.v] with [uses_proved_builtins_all]. *)
Corollary lambdapure_pipeline_all (p : program) env e prs fuel v var opts c e' c' :
  wf_prog p = true -> tr_ok p = true -> uses_proved_builtins_all p = true ->
  to_anf p = inr ((env, e), prs) ->
  anf_ok e = true -> (max_var e 1 < next_var c)%positive ->
  anf_pipeline var opts e c = (compM.Ret e', c') ->
  ceval_prog fuel p = Ok v ->
  eval_decl (iprog_of p) fuel (prog_entry p) = Ok (erase v) /\
  exists G B main v' v'' n,
    e = Efun B main /\ anf_globals_of p = Some G /\
    bstep_e (pr p) (cenv p) (M.empty _) e' v'' n /\ V (cd p) G B v v' /\ value_ref_cc v' v''.
Proof.
  intros Hwf Hok Hu Hto Ha Hmax Hpipe Hrun.
  destruct (lambdapure_to_anf_closed_all p env e prs fuel v Hwf Hok Hu Hto Hrun)
    as (G & B & main & He & Hg & Hev & v' & k & Hst & HV).
  split; [exact Hev |].
  destruct (pipeline_prims (pr p) (cenv p) (pr_first_order p) _ _ _ _ _ _
              (anf_ok_closed e Ha) (anf_ok_well_scoped e Ha) Hmax Hpipe _ _ Hst)
    as (v'' & n & Hst' & Hr).
  exists G, B, main, v', v'', n. auto.
Qed.

Print Assumptions lambdapure_pipeline_all.
