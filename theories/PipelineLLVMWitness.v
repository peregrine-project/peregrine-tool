(** * A witness for [PipelineLLVM.peregrine_untyped_llvm]: Peano addition

    The hypotheses of [peregrine_untyped_llvm] hold together for one
    concrete program ([peano_add_hypotheses]): the untyped program [1 + 1],
    Peano addition by a fixpoint in the main term over the inductive [nat],
    compiled by Peregrine with the LLVM backend at its default configuration
    ([empty_config' (LLVM' empty_certirocq_config')]: no remapped constant,
    the direct front end), with the witness runtime of CertiRocq's
    [LLVM_nonvacuity] ([nv_heap_inv], [nv_gc], [nv_make_tinfo]), which meets
    [runtime_correct] ([nv_runtime_correct]).  The middle end, the backend
    and CertiRocq's stages are run in Rocq ([vm_compute]); the source
    evaluation [1 + 1 ⇓ 2] is a derivation of MetaRocq's [EWcbvEval.eval].
    [peano_add_llvm] is the conclusion of [peregrine_untyped_llvm] for it:
    the printed module is correct for [S (S O)].

    The middle end is computed at MetaRocq's [fake_guard_impl], but
    [middle_end] holds for every implementation of the guard condition: the
    untyped pipeline does not use it. *)

From Stdlib Require Import List ssreflect ssrbool.
From MetaRocq.Utils Require Import utils ResultMonad bytestring.
From MetaRocq.SafeChecker Require PCUICWfEnvImpl.
From MetaRocq.Common Require Import Kernames BasicAst Universes.
From MetaRocq.Erasure Require Import EAst EGlobalEnv EWellformed EProgram EWcbvEval.
From Peregrine Require Import PAst Config ConfigUtils ELboxOpts AutoInlining Pipeline.
From MetaRocq.ErasurePlugin Require Import ETransform Erasure.
From Peregrine Require Import PipelineFirstOrder SerializeRoundtrip Transforms EFirstOrder EFirstOrderEta
  EFirstOrderCorrect ERenameGlobals NameSanitizeCorrect PipelineLLVM.
From Peregrine Require Import Serialize SerializeConfig SerializePAst.
From Peregrine Require NameSanitize CheckWf CertiRocqBackend LLVMBackend LLVMTail.
From CertiRocq.Common Require compM.
From CertiRocq.LambdaBox_to_LambdaANF Require wcbv_pipeline_flags.
From CertiRocq.CodegenLLVM Require LambdaANF_to_LLVM_statement LLVM_endtoend LLVM_nonvacuity.

Import ListNotations.
Local Open Scope bs_scope.

Module PeanoAdd.

  (** ** The program *)

  Definition nat_kn : kername := (MPfile ["Datatypes"; "Init"; "Corelib"], "nat").
  Definition nat_ind : inductive := {| inductive_mind := nat_kn; inductive_ind := 0 |}.
  Definition nat_body : one_inductive_body :=
    {| ind_name := "nat"; ind_propositional := false; ind_kelim := IntoAny;
       ind_ctors := [mkConstructor "O" 0; mkConstructor "S" 1]; ind_projs := [] |}.
  Definition nat_decl : mutual_inductive_body :=
    {| ind_finite := Finite; ind_npars := 0; ind_bodies := [nat_body] |}.
  Definition env : global_declarations := [(nat_kn, InductiveDecl nat_decl)].

  Definition zero : term := tConstruct nat_ind 0 [].
  Definition succ (t : term) : term := tApp (tConstruct nat_ind 1 []) t.
  Definition one : term := succ zero.
  Definition two : term := succ one.

  (** [fix add n m := match n with O => m | S p => S (add p m) end] *)
  Definition add : term :=
    tFix [{| dname := nNamed "add";
             dbody := tLambda (nNamed "n") (tLambda (nNamed "m")
                        (tCase (nat_ind, 0) (tRel 1)
                           [([], tRel 0);
                            ([nNamed "p"], succ (tApp (tApp (tRel 3) (tRel 0)) (tRel 1)))]));
             rarg := 0 |}] 0.

  Definition main : term := tApp (tApp add one) one.
  Definition p0 : PAst := Untyped env (Some main).

  (** The configuration: the LLVM backend with its defaults. *)
  Definition cfg : string + config' := inr (empty_config' (LLVM' empty_certirocq_config')).
  Definition file : string := "add".

  (** ** Peregrine, run in Rocq *)

  Definition middle_end_result :=
    Eval vm_compute in
      @peregrine_middle_end_string Erasure.fake_guard_impl cfg [] false no_inline_opts no_lbox_opts
        (Serialize.string_of_PAst p0).

  Definition c' : config :=
    Eval vm_compute in
      match middle_end_result with
      | Ok (c, _) => c
      | Err _ => mk_config (empty_config' (LLVM' empty_certirocq_config'))
      end.

  Definition p' : PAst :=
    Eval vm_compute in match middle_end_result with Ok (_, p) => p | Err _ => p0 end.

  Definition opts : llvm_config :=
    Eval vm_compute in match c'.(backend_opts) with LLVM o => o | _ => LLVMBackend.default_llvm_config end.

  Definition out : string :=
    Eval vm_compute in
      match peregrine_backend c' p' file with Ok (_, LLVMProgram s) => s | _ => "" end.

  Section Guard.
    Context {guard : PCUICWfEnvImpl.abstract_guard_impl}.

    Lemma middle_end :
      peregrine_middle_end_string cfg [] false no_inline_opts no_lbox_opts (Serialize.string_of_PAst p0)
      = Ok (c', p').
    Proof. vm_compute. reflexivity. Qed.
  End Guard.

  Lemma backend : peregrine_backend c' p' file = Ok ([], LLVMProgram out).
  Proof. vm_compute. reflexivity. Qed.

  (** ** The source evaluation: [1 + 1 ⇓ 2] *)

  Ltac atom := apply eval_atom; reflexivity.

  Lemma one_eval : @eval default_wcbv_flags env one one.
  Proof.
    unfold one, succ, zero.
    eapply (eval_construct _ nat_ind 1 nat_decl nat_body (mkConstructor "S" 1) _ []);
      [reflexivity|reflexivity|atom|cbn; auto|atom].
  Qed.

  Lemma main_eval : @eval default_wcbv_flags env main two.
  Proof.
    unfold main.
    eapply eval_beta.
    - eapply eval_fix with (argsv := []).
      + reflexivity.
      + atom.
      + exact one_eval.
      + reflexivity.
      + cbn. eapply eval_beta; [atom|exact one_eval|]. cbn. atom.
    - exact one_eval.
    - cbn. eapply eval_iota with (c := 1) (args := [zero]) (pars := 0) (cdecl := mkConstructor "S" 1);
        [reflexivity|exact one_eval|vm_compute; reflexivity|reflexivity|reflexivity|reflexivity|].
      cbn.
      eapply (eval_construct _ nat_ind 1 nat_decl nat_body (mkConstructor "S" 1) _ []);
        [reflexivity|reflexivity|atom|cbn; auto|].
      (* add 0 1 *)
      eapply eval_beta.
      + eapply eval_fix with (argsv := []); [reflexivity|atom|atom|reflexivity|].
        cbn. eapply eval_beta; [atom|atom|]. cbn. atom.
      + exact one_eval.
      + cbn. eapply eval_iota with (c := 0) (args := []) (pars := 0) (cdecl := mkConstructor "O" 0);
          [reflexivity|atom|vm_compute; reflexivity|reflexivity|reflexivity|reflexivity|].
        cbn. exact one_eval.
  Qed.

  (** ** The hypotheses of [peregrine_untyped_llvm] *)

  (** The value of the program handed to the backend: [S (S O)] as
      constructor blocks. *)
  Definition v_c : term :=
    tConstruct nat_ind 1 [tConstruct nat_ind 1 [tConstruct nat_ind 0 []]].

  Lemma v_c_eq :
    let f := NameSanitize.get_sanitizer c' in
    let env_s := rename_env (NameSanitize.sanitized_kername f) (sanitized_name f) (sanitized_ident f) env in
    let v_s := rename (NameSanitize.sanitized_kername f) (sanitized_name f) two in
    let econf := mk_opts c' false (fun _ => None) in
    let m := mk_cstr_reorders c' in
    let unb := econf.(enable_unsafe).(unboxing) in
    fo_value_compile m env_s unb c'.(erasure_opts).(implement_box) v_s = v_c.
  Proof. vm_compute. reflexivity. Qed.

  Lemma two_sat : fo_sat (fo_arity env) two.
  Proof.
    have hz : fo_sat (fo_arity env) zero.
    { exact (fo_sat_construct _ nat_ind 0 [] (le_n 0) (Forall_nil _)). }
    have h1 : fo_sat (fo_arity env) one.
    { exact (fo_sat_construct _ nat_ind 1 [zero] (le_n 1) (Forall_cons _ hz (Forall_nil _))). }
    exact (fo_sat_construct _ nat_ind 1 [one] (le_n 1) (Forall_cons _ h1 (Forall_nil _))).
  Qed.

  Lemma no_remap : remap_on (mk_opts c' false (fun _ => None)) = false.
  Proof. vm_compute. reflexivity. Qed.

  Lemma input_ok : llvm_input_ok (CertiRocqBackend.mk_opts opts) p'.
  Proof.
    intros env' t' h. vm_compute in h. injection h as <- <-.
    split; [|split].
    - apply (CheckWf.check_wf_program_sound (efl := wcbv_pipeline_flags.certirocq_pipeline_flags)).
      vm_compute. reflexivity.
    - constructor. repeat constructor.
    - intros t0 t1 m h. vm_compute in h. injection h as <- <- <-. vm_compute. reflexivity.
  Qed.

  Lemma v_c_value : exists v0, LLVM_endtoend.term_value v0 v_c.
  Proof.
    eexists. unfold v_c.
    constructor. constructor; [|constructor]. constructor. constructor; [|constructor].
    constructor. constructor.
  Qed.

  (** Every hypothesis of [peregrine_untyped_llvm], for [p0], the value
      [two] and the witness runtime of [LLVM_nonvacuity]. *)
  Theorem peano_add_hypotheses {guard : PCUICWfEnvImpl.abstract_guard_impl} :
    p0 = Untyped env (Some main) /\
    strings_ok p0 = true /\
    peregrine_middle_end_string cfg [] false no_inline_opts no_lbox_opts (Serialize.string_of_PAst p0)
      = Ok (c', p') /\
    peregrine_backend c' p' file = Ok ([], LLVMProgram out) /\
    c'.(backend_opts) = LLVM opts /\
    c'.(const_remappings_opts) = [] /\
    Config.direct opts = true /\
    fo_sat (fo_arity env) two /\
    remap_on (mk_opts c' false (fun _ => None)) = false /\
    eval_eprogram default_wcbv_flags (env, main) two /\
    llvm_input_ok (CertiRocqBackend.mk_opts opts) p' /\
    (forall cenv fds,
        LambdaANF_to_LLVM_statement.runtime_correct cenv fds
          LLVM_nonvacuity.nv_heap_inv LLVM_nonvacuity.nv_gc LLVM_nonvacuity.nv_make_tinfo) /\
    (exists v0, LLVM_endtoend.term_value v0 v_c).
  Proof.
    split; [reflexivity|]. split; [vm_compute; reflexivity|].
    split; [exact middle_end|]. split; [exact backend|].
    split; [reflexivity|]. split; [reflexivity|]. split; [reflexivity|].
    split; [exact two_sat|]. split; [exact no_remap|].
    split; [exact (sq main_eval)|]. split; [exact input_ok|].
    split; [exact LLVM_nonvacuity.nv_runtime_correct|].
    exact v_c_value.
  Qed.

  (** The conclusion of [peregrine_untyped_llvm] for [1 + 1]: the printed
      module is correct for [S (S O)] in Vellvm's semantics with the witness
      runtime. *)
  Theorem peano_add_llvm {guard : PCUICWfEnvImpl.abstract_guard_impl} :
    exists env' t' mo, p' = Untyped env' (Some t') /\ out = LLVMBackend.print_llvm [] mo /\
      llvm_output_correct (CertiRocqBackend.mk_opts opts)
        LLVM_nonvacuity.nv_gc LLVM_nonvacuity.nv_make_tinfo env' t' (map LLVMTail.tail_tle mo) v_c.
  Proof.
    destruct (@peano_add_hypotheses guard)
      as (hp & hs & hme & hb & hbo & hrm & hdir & hsat & hrem & hev & hin & hrt & hfo).
    rewrite -v_c_eq.
    refine (peregrine_untyped_llvm cfg [] false no_inline_opts no_lbox_opts p0 env main c' p' file []
              out two opts LLVM_nonvacuity.nv_heap_inv LLVM_nonvacuity.nv_gc
              LLVM_nonvacuity.nv_make_tinfo hp hs hme hb hbo hrm hdir hsat _ hev hin hrt _).
    - rewrite hrem. discriminate.
    - rewrite v_c_eq. exact hfo.
  Qed.

End PeanoAdd.
