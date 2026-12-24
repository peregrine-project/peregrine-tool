(** * The [lean-ir] backend

    λ□ to λANF and CertiRocq's λANF pipeline, as for the C, Wasm and LLVM
    backends ([anf_pipeline], the same as [peregrine ast anfc]), then the
    print step [OfANF.of_anf] to a λpure program, printed as the S-expression
    that lean-to-lambdabox's driver [pg-lean-ir] compiles with Lean's
    impure passes and C emitter. The constant remappings name Lean functions
    (the target string of each [remapped_constant] is a Lean name).

    [Remap.check_remaps] refuses a remapping that would give a wrong program.
    The result carries warnings: the hypotheses of the theorem
    [OfANFNames.of_anf_correct_checked3] that do not hold, or that only the
    author of the attribute file can know. *)
From MetaRocq.Utils Require Import utils.
From MetaRocq.Utils Require Import bytestring.
From CertiRocq Require Import Compiler.pipeline.
From CertiRocq Require Import Common.Pipeline_utils.
From Peregrine Require Import Config.
From Peregrine Require Import Utils.
From Peregrine Require Import CertiRocqBackend.
From Peregrine.lambdapure Require OfANF TermChecks Remap.
From MetaRocq.Utils Require Import ResultMonad.
Local Open Scope bs_scope.

Definition list_names (l : list string) : string := String.concat ", " l.

(** [checked]: the value of [TermChecks.of_anf_checks]. *)
Definition lean_ir_warnings (checked : bool) (assumed uncovered : list string) : list string :=
  (if checked then []
   else ["lean-ir: the program fails the check of the correctness theorem of the translation (of_anf_checks in theories/lambdapure/TermChecks.v), so the theorem does not cover it"])
  ++ match assumed with
     | [] => []
     | _ => ["lean-ir: assuming that these remapped constants compute what their Lean functions do on the arguments of the program: that their numbers are primitive integers and never reach 2^63 or wrap around, and that their other arguments are represented as Lean's (the custom attribute ""lean_numbers"" states it): " ++ list_names assumed]
     end
  ++ match uncovered with
     | [] => []
     | _ => ["lean-ir: the correctness theorem of the translation does not cover the Lean functions of these constants: " ++ list_names uncovered]
     end.

Definition extract_lean_ir (remaps : constant_remappings)
                           (custom_attr : custom_attributes)
                           (opts : certirocq_config)
                           (p : EAst.program)
                           : result' (list string * string) :=
  let config := mk_opts opts in
  let prs := mk_prims remaps in
  let (res, _) :=
    run_pipeline EAst.program _ config p (anf_pipeline (fun _ => id_trans) prs) in
  match res with
  | compM.Ret s =>
    let '(_, penv, cenv, _, _, _, _, _, e) := s in
    match Remap.check_remaps custom_attr penv cenv e with
    | inl err => Err err
    | inr (penv, assumed, uncovered) =>
      match OfANF.of_anf penv cenv e with
      | inr prog =>
        Ok (lean_ir_warnings (TermChecks.of_anf_checks cenv e) assumed uncovered, OfANF.string_of_program prog)
      | inl err => Err err
      end
    end
  | compM.Err s => Err s
  end.
