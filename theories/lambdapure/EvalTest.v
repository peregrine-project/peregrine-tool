(** * Tests of the λpure interpreter on the exported examples

    Each exported program carries the result of the Lean interpreter
    ([expected]); [run_program] compares with it. The programs are the
    examples of [proof/LcnfProof/Impure/examples/] of lean-to-lambdabox. *)

From Stdlib Require Import List.
From MetaRocq.Utils Require Import bytestring.
From Peregrine.lambdapure Require Import Syntax Read Eval Examples.

Import ListNotations.
Local Open Scope bs_scope.

Definition fuel := 100000.

Definition run (s : string) : outcome :=
  match program_of_string s with
  | inl e => OStuck ("read error: " ++ e)
  | inr p => run_program fuel p
  end.

Definition summary (o : outcome) : string :=
  match o with
  | Agree _ => "agree"
  | Disagree _ _ => "disagree"
  | OStuck m => "stuck: " ++ m
  | OTimeout => "timeout"
  | NotFirstOrder => "not first-order"
  end.

Definition table : list (string * string) := map (fun '(n, s) => (n, summary (run s))) examples.

Example table_ok : table =
  [("t04", "agree"); ("t14", "agree"); ("t22", "agree"); ("t32", "agree"); ("t37", "agree");
   ("tu9", "agree"); ("tv7", "agree"); ("x02", "agree"); ("x06", "agree"); ("x08", "agree")].
Proof. vm_compute. reflexivity. Qed.
