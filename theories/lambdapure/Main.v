(** * The main corollary of the λpure route

    For a program that satisfies the decidable conditions [wf_prog], [tr_ok]
    and [uses_proved_builtins], the translation to λANF and CertiRocq's λANF
    pipeline preserve the result of a checked run. The structural hypotheses
    of [lambdapure_to_anf_correct] are discharged by [to_anf_structure]
    ([TrFacts.v]), the builtins by [all_proved_builtins_spec]
    ([BuiltinsMore.v]), the pipeline step by [pipeline_prims] ([Compose.v]). *)

From Stdlib Require Import List NArith ZArith Bool Lia.
From MetaRocq.Utils Require Import bytestring.
From CertiRocq.Common Require Import compM.
From CertiRocq.LambdaANF Require Import term eval toplevel toplevel_theorems rel_comp identifiers state.
From Peregrine.lambdapure Require Import Syntax Eval ToANF CEval CEvalErase Correct Compose Builtins BuiltinsMore TrFacts AnfChecks.

Import ListNotations.
Local Open Scope bs_scope.

(** The [Bool] constructors of the program (decidable [bool_ok]). *)
Definition bool_okb (p : program) : bool :=
  match lookup (cd_inds (cd p)) "Bool" with
  | Some tags => match lookupN tags 0, lookupN tags 1 with Some _, Some _ => true | _, _ => false end
  | None => false
  end.

Lemma bool_okb_sound p : bool_okb p = true -> exists fT tT, bool_ok p fT tT.
Proof.
  unfold bool_okb. destruct (lookup (cd_inds (cd p)) "Bool") as [tags |] eqn:Hl; [| discriminate].
  destruct (lookupN tags 0) as [fT |] eqn:H0; [| discriminate].
  destruct (lookupN tags 1) as [tT |] eqn:H1; [| discriminate].
  intros _. exists fT, tT, tags. auto.
Qed.

(** Every builtin that the program calls has a proved specification. *)
Definition uses_proved_builtins (p : program) : bool :=
  forallb (fun n => match ip_decl (CEval.P p) n with
                   | None => mem n all_proved_builtins
                   | Some _ => true
                   end) (externs_of p)
  && bool_okb p.

(** The correctness of the translation, with no hypothesis on the program
    other than the decidable [wf_prog], [tr_ok], [uses_proved_builtins]. *)
Theorem lambdapure_to_anf_closed (p : program) env e prs fuel v :
  wf_prog p = true -> tr_ok p = true -> uses_proved_builtins p = true ->
  to_anf p = inr ((env, e), prs) ->
  ceval_prog fuel p = Ok v ->
  exists G B main, e = Efun B main /\ anf_globals_of p = Some G /\
    eval_decl (iprog_of p) fuel (prog_entry p) = Ok (erase v) /\
    exists v' k, bstep_e (pr p) (cenv p) (M.empty _) e v' k /\ V (cd p) G B v v'.
Proof.
  intros Hwf Hok Hu Hto Hrun.
  destruct (to_anf_structure p env e prs Hwf Hok Hto) as (G & B & main & He & Htf & Hbf & Hg & Hext).
  exists G, B, main. split; [exact He |]. split; [exact Hg |].
  split; [apply ceval_prog_erase; exact Hrun |].
  unfold uses_proved_builtins in Hu. apply andb_prop in Hu as [Hu Hb].
  assert (Hinds : inds_ok (cd p) = true).
  { unfold wf_prog in Hwf. apply andb_prop in Hwf as [_ Hwf]. exact Hwf. }
  pose proof (proj1 Htf) as Hcd.
  eapply lambdapure_to_anf_correct_spec; [exact Hwf | exact Hto | exact He | exact Htf | | exact Hrun].
  intros f Hn. intros fv ar w vs ws r g Hgl.
  assert (Hin : In f all_proved_builtins).
  { pose proof (Hext _ _ Hgl Hn) as Hx. rewrite forallb_forall in Hu. specialize (Hu f Hx).
    rewrite Hn in Hu. apply mem_In. exact Hu. }
  revert fv ar w vs ws r g Hgl.
  eapply (all_proved_builtins_spec p G B); first [eassumption | exact (bool_okb_sound p Hb)].
Qed.

(** The main corollary: λpure, the translation, CertiRocq's λANF pipeline.
    The hypotheses [closed_exp e], [well_scoped e] and the bound on the
    variables are those of CertiRocq's pipeline theorem, on the translated
    term. *)
Corollary lambdapure_pipeline_closed (p : program) env e prs fuel v var opts c e' c' :
  wf_prog p = true -> tr_ok p = true -> uses_proved_builtins p = true ->
  to_anf p = inr ((env, e), prs) ->
  closed_exp e -> well_scoped e -> (max_var e 1 < next_var c)%positive ->
  anf_pipeline var opts e c = (compM.Ret e', c') ->
  ceval_prog fuel p = Ok v ->
  eval_decl (iprog_of p) fuel (prog_entry p) = Ok (erase v) /\
  exists G B main v' v'' n,
    e = Efun B main /\ anf_globals_of p = Some G /\
    bstep_e (pr p) (cenv p) (M.empty _) e' v'' n /\ V (cd p) G B v v' /\ value_ref_cc v' v''.
Proof.
  intros Hwf Hok Hu Hto Hclo Hws Hmax Hpipe Hrun.
  destruct (lambdapure_to_anf_closed p env e prs fuel v Hwf Hok Hu Hto Hrun)
    as (G & B & main & He & Hg & Hev & v' & k & Hst & HV).
  split; [exact Hev |].
  destruct (pipeline_prims (pr p) (cenv p) (pr_first_order p) _ _ _ _ _ _ Hclo Hws Hmax Hpipe _ _ Hst)
    as (v'' & n & Hst' & Hr).
  exists G, B, main, v', v'', n. auto.
Qed.

(** The same, with the hypotheses on the translated term replaced by the
    decidable [anf_ok] ([AnfChecks.v]). *)
Corollary lambdapure_pipeline_checked (p : program) env e prs fuel v var opts c e' c' :
  wf_prog p = true -> tr_ok p = true -> uses_proved_builtins p = true ->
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
  exact (lambdapure_pipeline_closed p env e prs fuel v var opts c e' c' Hwf Hok Hu Hto
           (anf_ok_closed e Ha) (anf_ok_well_scoped e Ha) Hmax Hpipe Hrun).
Qed.

Print Assumptions lambdapure_to_anf_closed.
Print Assumptions lambdapure_pipeline_closed.
Print Assumptions lambdapure_pipeline_checked.
