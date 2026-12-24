(** * The λpure input of Peregrine

    Entry points of the command [peregrine lambdapure]: read an exported λpure
    program ([Read.v]); run it with the interpreter of [Eval.v]; or translate
    it to λANF ([ToANF.v]) and run CertiRocq's λANF pipeline
    ([compile_LambdaANF]) and its C or Wasm code generator, as the λ□ route
    does after [compile_LambdaANF_ANF]. No existing path of Peregrine is
    changed. *)

From Stdlib Require Import List NArith.
From MetaRocq.Utils Require Import bytestring ResultMonad.
From CertiRocq Require Import LambdaANF.toplevel Common.Pipeline_utils Compiler.pipeline.
From CertiRocq Require CodegenWasm.toplevel LambdaANF.cps_show.
From CertiRocq Require Import Common.compM.
From Peregrine Require Import Config ConfigUtils Utils CertiRocqBackend CBackend WasmBackend.
From Peregrine.lambdapure Require Import Syntax Read Eval ToANF.
From Peregrine.lambdapure Require Checks.
From ExtLib.Structures Require Import Monad.

Import ListNotations MonadNotation.
Local Open Scope bs_scope.

(** ** Printing results, in the format of [expected] *)

Fixpoint digits (fuel : nat) (n : N) (acc : string) : string :=
  match fuel with
  | O => acc
  | S fuel =>
    let d := N.modulo n 10 in
    let c := Byte.of_N (48 + d) in
    let acc := match c with Some c => String.String c acc | None => acc end in
    if N.ltb n 10 then acc else digits fuel (N.div n 10) acc
  end.

Definition string_of_N (n : N) : string := digits 64 n "".

Definition escape (s : string) : string :=
  String.parse (flat_map (fun c =>
    if Byte.eqb c "034"%byte then ["\"%byte; "034"%byte]
    else if Byte.eqb c "\"%byte then ["\"%byte; "\"%byte]
    else if Byte.eqb c "010"%byte then ["\"%byte; "n"%byte]
    else [c]) (String.print s)).

Definition string_of_ctor_info (ci : ctor_info) : string :=
  "(ctor_info """ ++ escape (ci_name ci) ++ """ " ++ string_of_N (ci_cidx ci) ++ " "
  ++ string_of_N (ci_size ci) ++ " " ++ string_of_N (ci_usize ci) ++ " "
  ++ string_of_N (ci_ssize ci) ++ ")".

Definition concat_sp (l : list string) : string := String.concat " " l.

Fixpoint string_of_result (r : result) : string :=
  match r with
  | RErased => "erased"
  | RNum n => "(num " ++ string_of_N n ++ ")"
  | RStr s => "(str """ ++ escape s ++ """)"
  | RObj ci objs scs =>
    "(obj " ++ string_of_ctor_info ci ++ " ("
    ++ concat_sp (map string_of_result objs) ++ ") ("
    ++ concat_sp (map (fun '(k, v) => "(" ++ string_of_N k ++ " " ++ string_of_N v ++ ")") scs) ++ "))"
  | RPap f args => "(pap """ ++ escape f ++ """ (" ++ concat_sp (map string_of_result args) ++ "))"
  end.

(** ** The interpreter *)

(** Run the entry of a program: the result, or an error message, and whether
    it agrees with the expected result of the file. *)
Definition lambdapure_eval (fuel : nat) (s : string) : result' (string * bool) :=
  match program_of_string s with
  | inl e => ResultMonad.Err e
  | inr p =>
    match eval_decl (iprog_of p) fuel (prog_entry p) with
    | Ok v =>
      match result_of_ival v with
      | Some r => ResultMonad.Ok (string_of_result r, result_eqb r (prog_expected p))
      | None => ResultMonad.Err "the result is not first-order"
      end
    | Stuck m => ResultMonad.Err ("stuck: " ++ m)
    | Timeout => ResultMonad.Err "timeout"
    end
  end.

(** ** C and Wasm *)

(** CertiRocq's λANF pipeline, then a code generator. *)
Definition lp_pipeline {A : Type}
    (f : list (primitive * positive) -> CertiRocqTrans LambdaANF_FullTerm A)
    (src : LambdaANF_FullTerm * list (primitive * positive)) : pipelineM A :=
  let '(t, prs) := src in
  o <- get_options ;;
  let anf_trans :=
    if o.(Pipeline_utils.debug) then compile_LambdaANF_debug ToANF.first_var
    else compile_LambdaANF ToANF.first_var in
  t <- anf_trans t ;;
  f prs t.

(** The hypotheses of [Checks.lambdapure_run_correct] that do not hold. The
    run of the checked interpreter, which can take as long as the program, is
    checked only with [fuel]. *)
Definition lp_warnings (fuel : option nat) (p : program) (e : LambdaANFterm) : list string :=
  map (fun m => "lambdapure: the correctness theorem of the translation is not known to cover this program, because a hypothesis fails or could not be decided. " ++ m)
      (Checks.failed_checks p e ++ match fuel with Some n => Checks.failed_run n p | None => [] end).

(** The result, with the warnings. *)
Definition lp_run {A : Type} (opts : certirocq_config) (fuel : option nat) (s : string)
    (f : list (primitive * positive) -> CertiRocqTrans LambdaANF_FullTerm A) : result' (list string * A) :=
  match program_of_string s with
  | inl e => ResultMonad.Err e
  | inr p =>
    match to_anf p with
    | inl e => ResultMonad.Err e
    | inr src =>
      let (res, _) := run_pipeline (LambdaANF_FullTerm * list (primitive * positive)) A
                                   (mk_opts opts) src (lp_pipeline f) in
      match res with
      | compM.Ret r => ResultMonad.Ok (lp_warnings fuel p (snd (fst src)), r)
      | compM.Err e => ResultMonad.Err e
      end
    end
  end.

(** The options, with the defaults of the C or Wasm backend; the translation
    produces direct-style λANF, so [direct] is always on. *)
Definition lp_opts (default : certirocq_config) (o : certirocq_config') : certirocq_config :=
  let c := mk_certirocq_config default o in
  {| direct := true; c_args := c.(c_args); o_level := c.(o_level); anf_conf := c.(anf_conf);
     prefix := c.(prefix); body_name := c.(body_name) |}.

(** The C program and the runtime headers it includes. *)
Definition lambdapure_c (o : certirocq_config') (fuel : option nat) (s : string)
  : result' (list string * (Cprogram * list string)) :=
  r <- lp_run (lp_opts default_c_config o) fuel s compile_Clight ;;
  ret (fst r, (snd r, ["gc_stack.h"; "prim_int63.h"])).

(** The Wasm module, as bytes. *)
Definition lambdapure_wasm (o : certirocq_config') (fuel : option nat) (s : string) : result' (list string * string) :=
  r <- lp_run (lp_opts default_wasm_config o) fuel s CodegenWasm.toplevel.compile_LambdaANF_to_Wasm ;;
  ret (fst r, print_wasm (snd r)).

(** The λANF term after the translation, for inspection. *)
Definition lambdapure_anf (fuel : option nat) (s : string) : result' (list string * string) :=
  match program_of_string s with
  | inl e => ResultMonad.Err e
  | inr p =>
    match to_anf p with
    | inl e => ResultMonad.Err e
    | inr (((_, _, cenv, _, _, nenv, _, _), t), _) =>
      ResultMonad.Ok (lp_warnings fuel p t, cps_show.show_exp nenv cenv false t)
    end
  end.
