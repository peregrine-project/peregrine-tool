(** * End-to-end correctness of Peregrine with the LLVM backend

    This file composes the first-order results of the middle-end
    ([PipelineFirstOrder]) with the correctness of CertiRocq's LLVM backend
    ([LLVM_wcbv_pipeline.LambdaBox_to_LLVM_correct_metarocq], which composes
    CertiRocq's λ□ -> LambdaANF theorem, the theorem of the λANF passes and
    [LLVM_sim_exp.LambdaANF_to_LLVM_correct]), transported through
    Peregrine's [LLVMTail] pass by [LLVMTail_correct.tail_run_program], as
    [PipelineCakeML] does for the CakeML backend.

    If the input file is the serialization of a program that evaluates to a
    saturated first-order value, and Peregrine with the LLVM backend produces
    a file, then the file is the printing ([LLVMBackend.print_llvm]) of a
    module that is correct ([llvm_output_correct]) for the value [v_c] of the
    program handed to the backend that the middle-end theorem gives: run in
    Vellvm's semantics ([LambdaANF_to_LLVM_statement.run_program]: the module
    linked with the declaration of [garbage_collect], [@certirocq_main]
    called on the thread info that the runtime's [make_tinfo] returns, the
    runtime's collector as [garbage_collect]), the module runs out of memory
    or returns a word that represents [v_c] in the final memory.

    Covered: untyped input ([peregrine_untyped_llvm]) and typed input
    ([peregrine_typed_llvm]); the LLVM backend is untyped.

    Hypotheses of [LambdaBox_to_LLVM_correct_metarocq] that the pipeline does
    not establish (see [llvm_backend_correct]):
    - the configuration: no remapped constant (CertiRocq's theorem is about
      its pipeline without primitives) and the direct (ANF) front end of
      CertiRocq (the CPS front end, [direct = false], is not covered);
    - the restrictions of the program handed to the backend
      ([llvm_input_ok]): well-formedness for the flags of CertiRocq's
      pipeline ([certirocq_pipeline_flags]), every global constant a
      λ-abstraction ([lambda_glob]), and [LLVM_endtoend.llvm_checks] on
      CertiRocq's intermediate programs;
    - the runtime contract [runtime_correct], a specification of the
      collector and of [make_tinfo];
    - that the value is a tree of constructors ([LLVM_endtoend.term_value]).

    Not covered by the proofs (trusted): the printing of the Vellvm AST as
    LLVM text ([LLVMBackend.print_llvm], with the declarations of
    [garbage_collect] and of the remapped constants that it adds), clang and
    LLVM, CertiRocq's C runtime ([gc_stack.c]) and its relation to
    [runtime_correct], and what the [tail] marker of [LLVMTail] promises to
    LLVM (Vellvm gives the marker no semantics).

    This file loads Vellvm's memory model together with Peregrine's pipeline,
    which loads CertiRocq's Wasm code generator; the two are universe
    consistent because CertiRocq takes [Ensembles_util.Decidable_map_UnionList]
    at [B -> Prop] (peregrine-project/certirocq#17). *)

From Stdlib Require Import List ssreflect ssrbool.
From MetaRocq.Utils Require Import utils ResultMonad bytestring.
From MetaRocq.SafeChecker Require PCUICWfEnvImpl.
From Peregrine Require Import PAst Config ConfigUtils ELboxOpts CheckWf RecursorInlining AutoInlining
  Pipeline PipelineParse.
From Peregrine Require NameSanitize.
From Peregrine Require Import Utils.
From Peregrine Require Import Serialize SerializeRoundtrip SerializeConfig SerializePAst.
From MetaRocq.Common Require Import Kernames BasicAst.
From MetaRocq.Erasure Require Import EPrimitive EAst EAstUtils EInduction ELiftSubst EGlobalEnv EWellformed EProgram EWcbvEval.
From MetaRocq.Erasure.Typed Require ExAst.
From MetaRocq.ErasurePlugin Require Import ETransform Erasure.
From Peregrine Require Import EExtraFlags ERenameGlobals Transforms EFirstOrder EFirstOrderEta
  EFirstOrderCorrect EFirstOrderTyped NameSanitizeCorrect PipelineWf PipelineFirstOrder.
From Peregrine Require CertiRocqBackend LLVMBackend LLVMTail LLVMTail_correct.
From CertiRocq.Common Require compM Pipeline_utils.
From CertiRocq.Compiler Require pipeline.
From CertiRocq.LambdaBox_to_LambdaANF Require wcbv_pipeline_flags.
From CertiRocq.CodegenLLVM Require LambdaANF_to_LLVM_statement LLVM_corollaries LLVM_endtoend
  LLVM_wcbv_pipeline.
From Vellvm Require Syntax.LLVMAst.
From ExtLib Require Import Structures.Monads.

Import MonadNotation.

Module PU := CertiRocq.Common.Pipeline_utils.
Module ST := CertiRocq.CodegenLLVM.LambdaANF_to_LLVM_statement.
Module E2E := CertiRocq.CodegenLLVM.LLVM_endtoend.

(** An LLVM module: Vellvm's AST of a list of top-level entities. *)
Notation LLprog :=
  (list (LLVMAst.toplevel_entity LLVMAst.typ (LLVMAst.block LLVMAst.typ * list (LLVMAst.block LLVMAst.typ))))
  (only parsing).

(** ** The LLVM backend *)

Local Arguments LLVMBackend.extract_llvm : simpl never.

(** [extract_llvm] prints the module that CertiRocq's pipeline returns. *)
Lemma extract_llvm_inv remaps attrs opts file q out :
  LLVMBackend.extract_llvm remaps attrs opts file q = Ok out ->
  exists m,
    fst (PU.run_pipeline _ _ (CertiRocqBackend.mk_opts opts) q
           (LLVMBackend.llvm_pipeline (CertiRocqBackend.mk_prims remaps))) = compM.Ret m /\
    out = LLVMBackend.print_llvm remaps m.
Proof.
  unfold LLVMBackend.extract_llvm.
  destruct PU.run_pipeline as [[s|m] log]; cbn; [discriminate|].
  intros [= <-]. now exists m.
Qed.

Lemma bind_ok_inv {A B} (m : result' A) (k : A -> result' B) r :
  (x <- m ;; k x) = Ok r -> exists a, m = Ok a /\ k a = Ok r.
Proof. destruct m as [a|e]; cbn; [eauto|discriminate]. Qed.

(** [run_backend] produces an LLVM program only at an LLVM configuration.
    (The proof does not unfold the other backends, whose kernel check is
    slow.) *)
Lemma run_backend_llvm c f p w out :
  run_backend c f p = Ok (w, LLVMProgram out) ->
  exists opts q, c.(backend_opts) = LLVM opts /\ w = [] /\ PAst_to_EAst_box p = Ok q /\
    LLVMBackend.extract_llvm c.(const_remappings_opts) c.(custom_attributes_opts) opts f q = Ok out.
Proof.
  unfold run_backend.
  destruct (backend_opts c) as [o|o|o|o|o|o|o|o|o|o|o|o|o] eqn:hb; intros h;
    repeat (let x := fresh "x" in let hx := fresh "hx" in apply bind_ok_inv in h as (x & hx & h));
    try discriminate.
  injection h as <- <-. now exists o, x.
Qed.

(** Only the LLVM backend produces LLVM programs.  The output is the printed
    module ([LLVMBackend.print_llvm], which applies [LLVMTail.tail_tle] to
    every entity and puts the declarations of [garbage_collect] and of the
    remapped constants in front) of the module that CertiRocq's pipeline
    [LLVMBackend.llvm_pipeline] returns for the program handed to the
    backend, with the options [CertiRocqBackend.mk_opts opts] (no debugging,
    no primitives in the options); the LLVM backend
    reports no warning. *)
Lemma peregrine_backend_llvm c p file warnings out :
  peregrine_backend c p file = Ok (warnings, LLVMProgram out) ->
  exists opts q m,
    c.(backend_opts) = LLVM opts /\ warnings = [] /\
    PAst_to_EAst_box p = Ok q /\
    fst (PU.run_pipeline _ _ (CertiRocqBackend.mk_opts opts) q
           (LLVMBackend.llvm_pipeline (CertiRocqBackend.mk_prims c.(const_remappings_opts))))
      = compM.Ret m /\
    out = LLVMBackend.print_llvm c.(const_remappings_opts) m.
Proof.
  unfold peregrine_backend. intros h.
  apply bind_ok_inv in h as (u & _ & h).
  apply run_backend_llvm in h as (opts & q & hb & hw & hq & hx).
  destruct (extract_llvm_inv _ _ _ _ _ _ hx) as (m & hm & ->).
  now exists opts, q, m.
Qed.

(** ** The stages of CertiRocq that the backend runs *)

Section Stages.
  Local Transparent bind ret.

  (** With no remapped constant, the direct (ANF) front end of CertiRocq and
      no debugging, Peregrine's [llvm_pipeline] runs the three stages of
      [LLVM_endtoend.llvm_stages] (λ□ -> LambdaANF, the λANF passes, the LLVM
      emitter) at Peregrine's first identifier [CertiRocqBackend.next_id],
      after checking that the program has no axioms.  (The converse of
      [LLVM_endtoend.llvm_stages_run], for Peregrine's composition of the
      stages.) *)
  Lemma llvm_pipeline_stages (o : PU.Options) (p : eprogram) m :
    PU.direct o = true -> PU.debug o = false ->
    fst (PU.run_pipeline _ _ o p (LLVMBackend.llvm_pipeline [])) = compM.Ret m ->
    exists t0 t1, E2E.llvm_stages CertiRocqBackend.next_id o p = compM.Ret (t0, t1, m).
  Proof.
    intros hdir hdbg.
    unfold PU.run_pipeline, LLVMBackend.llvm_pipeline, CertiRocqBackend.anf_pipeline.
    generalize (PU.Build_CompInfo [] [] []) as w; intros w.
    rewrite E2E.bind_run.
    have hr : forall id env w, compM.runState (CertiRocqBackend.register_prims [] id env) o w
                               = (compM.Ret ([], id), w) by reflexivity.
    rewrite hr. cbn beta iota.
    rewrite E2E.bind_run.
    change (compM.runState PU.get_options o w) with (@compM.Ret PU.Options o, w).
    cbn beta iota.
    rewrite hdir hdbg.
    rewrite E2E.bind_run.
    destruct (compM.runState (pipeline.check_axioms [] p) o w) as [[s|[]] w1]; [cbn; discriminate|].
    rewrite E2E.bind_run.
    unfold CertiRocqBackend.compile_LambdaBox_to_LambdaANF.
    pose proof (E2E.anf_stage_run CertiRocqBackend.next_id p o w1) as E0.
    destruct (compM.runState (toplevel.compile_LambdaANF_ANF _ [] p) o w1) as [a w2].
    cbn [fst] in E0. subst a.
    unfold E2E.llvm_stages.
    destruct (E2E.anf_stage CertiRocqBackend.next_id p) as [s|t0]; [cbn; discriminate|].
    rewrite E2E.bind_run.
    pose proof (E2E.anf_passes_run CertiRocqBackend.next_id t0 o w2) as E1.
    destruct (compM.runState (toplevel.compile_LambdaANF _ t0) o w2) as [a1 w3].
    cbn [fst] in E1. subst a1.
    destruct (fst (E2E.AT.run_anf_pipeline _ _ t0)) as [s|t1]; [cbn; discriminate|].
    pose proof (E2E.llvm_emit_run t1 o w3) as E2.
    destruct (compM.runState (toplevel.compile_LambdaANF_to_LLVM [] t1) o w3) as [a2 w4].
    cbn [fst] in E2. subst a2.
    destruct (fst (E2E.LT.LambdaANF_to_LLVM_Wrapper [] _ t1)) as [s|m']; cbn; [discriminate|].
    intros [= ->]. eauto.
  Qed.
End Stages.

(** [print_llvm] without remapped constants: the declaration of
    [garbage_collect] followed by the serialization of the module marked by
    [LLVMTail]. *)
Lemma print_llvm_nil m :
  LLVMBackend.print_llvm [] m =
  (LLVMBackend.llvm_prelude ++ CertiRocq.CodegenLLVM.Serialize.serialize_bytestring (map LLVMTail.tail_tle m))%bs.
Proof. reflexivity. Qed.

(** ** Correctness of the LLVM backend *)

(** [LLVM_endtoend.llvm_checks], the boolean test of CertiRocq's
    intermediate programs that [LambdaBox_to_LLVM_correct_metarocq] assumes,
    for the stages that the backend runs on [p] with the options [o]. *)
Definition llvm_checks_ok (o : PU.Options) (p : eprogram) : Prop :=
  forall t0 t1 m, E2E.llvm_stages CertiRocqBackend.next_id o p = compM.Ret (t0, t1, m) ->
    E2E.llvm_checks p t0 t1 = true.

(** The correctness of the LLVM module [m] for the lambda-box program
    [(env, t)] with value [v], for the options [o] and the runtime [gc]
    (the collector, of type [list dvalue -> MCFGtop (exc + dvalue)]) and
    [make_tinfo] (of type [MCFGtop dvalue]): what
    [LambdaBox_to_LLVM_correct_metarocq] concludes, for the module
    [map LLVMTail.tail_tle m0] where [m0] is the module that CertiRocq's
    stages [LLVM_endtoend.llvm_stages] emit for [(env, t)].  Run in Vellvm's
    semantics with the runtime, [m] runs out of memory, or it returns a word
    [z] such that [v] is a tree of constructors ([term_value v0 v]), [w] is
    its LambdaANF value (constructors renamed to their tags in the tag map
    [src_tgm] of the source's inductives), and [z] represents [w] in the
    final memory [st] ([fo_word], with the constructor environment of the
    program [t1] after the λANF passes). *)
Definition llvm_output_correct (o : PU.Options) gc make_tinfo
    (env : global_declarations) (t : term) (m : LLprog) (v : term) : Prop :=
  exists t0 t1 m0,
    E2E.llvm_stages CertiRocqBackend.next_id o (env, t) = compM.Ret (t0, t1, m0) /\
    m = map LLVMTail.tail_tle m0 /\
    (ST.ends_in_oom (ST.run_program gc make_tinfo m)
     \/ exists st ls genv z,
         ST.returns (ST.run_program gc make_tinfo m) ((st, (ls, genv)), ST.I64 z) /\
         exists v0 w, E2E.term_value v0 v /\ E2E.fo_translate (E2E.src_tgm (env, t)) v0 w /\
           LLVM_corollaries.fo_word (E2E.full_cenv t1) st w z).

(** The LLVM backend is correct on lambda-box programs: if the backend
    produces [out] for [(env, t)], and [(env, t)] evaluates to [v], then [out]
    is the printing of a module that is correct for [v]
    ([llvm_output_correct]).  The LLVM backend reports no warning
    ([peregrine_backend_llvm]).  The other hypotheses are those of
    [LambdaBox_to_LLVM_correct_metarocq] that the backend does not establish:
    - the configuration: no remapped constant and the direct front end
      ([llvm_pipeline_stages] relates the backend to CertiRocq's stages only
      then; [debug = false] and Peregrine's first identifier are discharged
      by [CertiRocqBackend.mk_opts] and [CertiRocqBackend.next_id]);
    - the restrictions of the program: well-formedness for
      [certirocq_pipeline_flags], every global constant a λ-abstraction
      ([lambda_glob]), and [llvm_checks] ([llvm_checks_ok]);
    - the runtime contract [runtime_correct];
    - that [v] is a tree of constructors. *)
Lemma llvm_backend_correct c env t file warnings out opts v heap_inv gc make_tinfo :
  peregrine_backend c (Untyped env (Some t)) file = Ok (warnings, LLVMProgram out) ->
  c.(backend_opts) = LLVM opts ->
  c.(const_remappings_opts) = [] ->
  Config.direct opts = true ->
  wf_eprogram wcbv_pipeline_flags.certirocq_pipeline_flags (env, t) ->
  lambda_glob env ->
  llvm_checks_ok (CertiRocqBackend.mk_opts opts) (env, t) ->
  (forall cenv fds, ST.runtime_correct cenv fds heap_inv gc make_tinfo) ->
  eval_eprogram final_wcbv_flags (env, t) v ->
  (exists v0, E2E.term_value v0 v) ->
  exists m, out = LLVMBackend.print_llvm [] m /\
    llvm_output_correct (CertiRocqBackend.mk_opts opts) gc make_tinfo env t (map LLVMTail.tail_tle m) v.
Proof.
  intros h hbo hrm hdir hwf hlam hchk hrt [hev] hfo.
  apply peregrine_backend_llvm in h as (opts' & q & m & hbo' & _ & hq & hm & ->).
  rewrite hbo in hbo'. injection hbo' as <-.
  cbn in hq. injection hq as <-.
  rewrite hrm in hm |- *.
  change (CertiRocqBackend.mk_prims []) with (@nil PU.primitive) in hm.
  destruct (llvm_pipeline_stages (CertiRocqBackend.mk_opts opts) (env, t) m hdir eq_refl hm)
    as (t0 & t1 & hst).
  exists m. split; [reflexivity|].
  exists t0, t1, m. split; [exact hst|]. split; [reflexivity|].
  rewrite LLVMTail_correct.tail_run_program.
  exact (LLVM_wcbv_pipeline.LambdaBox_to_LLVM_correct_metarocq CertiRocqBackend.next_id
           (CertiRocqBackend.mk_opts opts) (env, t) t0 t1 m heap_inv gc make_tinfo v
           hwf hlam hrt hst (hchk _ _ _ hst) hev hfo).
Qed.

(** ** End-to-end theorems *)

(** The restrictions of [LambdaBox_to_LLVM_correct_metarocq] on the program
    handed to the backend, when it is an untyped program with a main term
    (which the middle-end theorems show it is). *)
Definition llvm_input_ok (o : PU.Options) (p : PAst) : Prop :=
  forall env t, p = Untyped env (Some t) ->
    wf_eprogram wcbv_pipeline_flags.certirocq_pipeline_flags (env, t) /\
    ∥ lambda_glob env ∥ /\ llvm_checks_ok o (env, t).

(** Untyped input: if the input file is the serialization of an untyped
    program [p0] that evaluates to a saturated first-order value [v], and
    Peregrine with the LLVM backend produces [out], then [out] is the
    printing ([print_llvm], outside the theorem) of a module that is correct
    ([llvm_output_correct]) for the value [v_c] of the program handed to the
    backend ([peregrine_untyped_fo]).  The hypotheses besides those of
    [peregrine_untyped_fo] are those of [llvm_backend_correct]: the
    configuration (no remapped constant, the direct front end), the
    restrictions of the program handed to the backend ([llvm_input_ok]), the
    runtime contract, and that [v_c] is a tree of constructors. *)
Theorem peregrine_untyped_llvm {guard : PCUICWfEnvImpl.abstract_guard_impl}
    c attrs ir io lbox p0 env t c' p' file warnings out v opts heap_inv gc make_tinfo :
  let f := NameSanitize.get_sanitizer c' in
  let env_s := rename_env (NameSanitize.sanitized_kername f) (sanitized_name f) (sanitized_ident f) env in
  let v_s := rename (NameSanitize.sanitized_kername f) (sanitized_name f) v in
  let econf := mk_opts c' false (fun _ => None) in
  let m := mk_cstr_reorders c' in
  let unb := econf.(enable_unsafe).(unboxing) in
  let v_c := fo_value_compile m env_s unb c'.(erasure_opts).(implement_box) v_s in
  let o := CertiRocqBackend.mk_opts opts in
  p0 = Untyped env (Some t) ->
  strings_ok p0 = true ->
  peregrine_middle_end_string c attrs ir io lbox (Serialize.string_of_PAst p0) = Ok (c', p') ->
  peregrine_backend c' p' file = Ok (warnings, LLVMProgram out) ->
  c'.(backend_opts) = LLVM opts ->
  c'.(const_remappings_opts) = [] ->
  Config.direct opts = true ->
  fo_sat (fo_arity env) v ->
  (remap_on econf = true -> remap_fo econf (fo_unboxed_value m env_s unb v_s)) ->
  eval_eprogram default_wcbv_flags (env, t) v ->
  llvm_input_ok o p' ->
  (forall cenv fds, ST.runtime_correct cenv fds heap_inv gc make_tinfo) ->
  (exists v0, E2E.term_value v0 v_c) ->
  exists env' t' mo, p' = Untyped env' (Some t') /\ out = LLVMBackend.print_llvm [] mo /\
    llvm_output_correct o gc make_tinfo env' t' (map LLVMTail.tail_tle mo) v_c.
Proof.
  intros f env_s v_s econf m unb v_c o hp hs hme hb hbo hrm hdir hsat hremap hev hin hrt hfo.
  have hnt : needs_typed c' = false by rewrite /needs_typed hbo.
  destruct (peregrine_untyped_fo c attrs ir io lbox p0 env t c' p' v hp hs hme hnt hsat hremap hev)
    as (env' & t' & -> & hev').
  destruct (hin env' t' eq_refl) as (hwf & [hlam] & hchk).
  destruct (llvm_backend_correct c' env' t' file warnings out opts _ heap_inv gc make_tinfo
              hb hbo hrm hdir hwf hlam hchk hrt hev' hfo) as (mo & hout & hc).
  now exists env', t', mo.
Qed.

(** Typed input, see [peregrine_typed_untyped_fo]. *)
Theorem peregrine_typed_llvm {guard : PCUICWfEnvImpl.abstract_guard_impl}
    c attrs ir io lbox p0 env t c' p' file warnings out v opts heap_inv gc make_tinfo :
  let f := NameSanitize.get_sanitizer c' in
  let sk := NameSanitize.sanitized_kername f in
  let v_s := rename sk (sanitized_name f) v in
  let econf env_s :=
    eta_econf (mk_opts c' false (remap_masks c' false env_s)) (drop_remapped_bodies c' env_s) in
  let m := mk_cstr_reorders c' in
  let unb := c'.(erasure_opts).(Config.unboxing) in
  let q env_s := (drop_remapped_bodies c' env_s, rename sk (sanitized_name f) t) in
  let v_c env_s pf :=
    fo_value_compile m (typed_dearged_env (econf env_s) m (q env_s) pf) unb
      c'.(erasure_opts).(implement_box)
      (fo_dearg (typed_dearg_masks (econf env_s) m (q env_s) pf) v_s) in
  let o := CertiRocqBackend.mk_opts opts in
  p0 = Typed env (Some t) ->
  strings_ok p0 = true ->
  peregrine_middle_end_string c attrs ir io lbox (Serialize.string_of_PAst p0) = Ok (c', p') ->
  peregrine_backend c' p' file = Ok (warnings, LLVMProgram out) ->
  c'.(backend_opts) = LLVM opts ->
  c'.(const_remappings_opts) = [] ->
  Config.direct opts = true ->
  fo_sat (fo_arity (ExAst.trans_env env)) v ->
  (forall env_s, NameSanitize.sanitize_typed_env f env = Ok env_s ->
   remap_on (econf env_s) = true -> forall pf,
   remap_fo (econf env_s)
     (fo_unboxed_value m (typed_dearged_env (econf env_s) m (q env_s) pf) unb
        (fo_dearg (typed_dearg_masks (econf env_s) m (q env_s) pf) v_s))) ->
  eval_typed_eprogram default_wcbv_flags (drop_bodies (fun kn => remapped c' (sk kn)) env, t) v ->
  llvm_input_ok o p' ->
  (forall cenv fds, ST.runtime_correct cenv fds heap_inv gc make_tinfo) ->
  (forall env_s pf, NameSanitize.sanitize_typed_env f env = Ok env_s ->
     exists v0, E2E.term_value v0 (v_c env_s pf)) ->
  exists env_s env' t' mo,
    NameSanitize.sanitize_typed_env f env = Ok env_s /\
    p' = Untyped env' (Some t') /\ out = LLVMBackend.print_llvm [] mo /\
    exists pf, llvm_output_correct o gc make_tinfo env' t' (map LLVMTail.tail_tle mo) (v_c env_s pf).
Proof.
  intros f sk v_s econf m unb q v_c o hp hs hme hb hbo hrm hdir hsat hremap hev hin hrt hfo.
  have hnt : needs_typed c' = false by rewrite /needs_typed hbo.
  destruct (peregrine_typed_untyped_fo c attrs ir io lbox p0 env t c' p' v hp hs hme hnt hsat hremap hev)
    as (env_s & env' & t' & he & -> & pf & hev').
  destruct (hin env' t' eq_refl) as (hwf & [hlam] & hchk).
  destruct (llvm_backend_correct c' env' t' file warnings out opts _ heap_inv gc make_tinfo
              hb hbo hrm hdir hwf hlam hchk hrt hev' (hfo env_s pf he)) as (mo & hout & hc).
  exists env_s, env', t', mo. split; [exact he|]. split; [reflexivity|]. split; [exact hout|].
  now exists pf.
Qed.
