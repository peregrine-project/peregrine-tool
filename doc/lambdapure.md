# λpure

λpure is the impure phase of Lean's compiler IR (LCNF) at the end of the pass `toImpure`: first-order code in A-normal form with constructor objects, projections, full and partial applications of global functions, join points and unboxed scalars, before reference counting and boxing. Peregrine reads and writes it:

```
λpure  -- peregrine lambdapure c|wasm -->  λANF  -- CertiRocq -->  C, WebAssembly
λ□     -- peregrine lean-ir           -->  λANF, CertiRocq's λANF passes  -->  λpure
```

The Rocq sources are in [`theories/lambdapure`](/theories/lambdapure) and [`theories/backends/LeanIRBackend.v`](/theories/backends/LeanIRBackend.v).

## Commands

```
peregrine lambdapure eval|c|wasm|anf INPUT.sexp [-o OUTPUT] [--eval-fuel N] [--strict-verified]
peregrine lean-ir INPUT [-o OUTPUT.sexp] [--attributes FILE] [--strict-verified]
```

* `lambdapure eval` runs the entry of the program with the interpreter of [`Eval.v`](/theories/lambdapure/Eval.v), prints its value and compares it with the expected result of the file. The exit code is 2 when they differ.
* `lambdapure c` and `lambdapure wasm` translate the program to CertiRocq's λANF and run CertiRocq's λANF passes and code generator. The output is that of the [C](backends.md#c) and [WebAssembly](backends.md#webassembly) backends. `lambdapure anf` prints the λANF term.
* `lean-ir` runs the middle-end and CertiRocq's λANF passes on a $\lambda_\square$ program, or on the source of one, and prints the result as λpure. The entry `pg_main_apply` applies the value of the main term, `pg_main`, to its argument. The output lists no inductive types, so `lambdapure eval` runs it but `lambdapure c` and `lambdapure wasm` do not accept it.

## Format

A program is one S-expression, read by [`Read.v`](/theories/lambdapure/Read.v):

```
(impure_program "ENTRY" (decls DECL…) (externs EXTERN…) (inductives INDUCTIVE…) (expected RESULT))
```

The grammar is that of [`Syntax.v`](/theories/lambdapure/Syntax.v), with one form per constructor; the programs of [`test/lambdapure`](/test/lambdapure) are examples. The section `inductives` gives for each constructor its runtime layout, i.e. the position of each field among the object, `usize` and scalar fields, or that it is erased. The translation to λANF needs it.

## From λpure to λANF

`lambdapure_to_anf_closed_all` ([`IntClose.v`](/theories/lambdapure/IntClose.v)): if the program passes three checks, its translation succeeds, and the checked interpreter returns a value `v`, then the interpreter of `Eval.v` returns the erasure of `v`, and the λANF program evaluates, in CertiRocq's semantics `bstep_e` with primitive operations, to a value related to `v`. `lambdapure_pipeline_all` ([`IntPipeline.v`](/theories/lambdapure/IntPipeline.v)) composes this with CertiRocq's λANF passes.

The hypotheses are all computed on the program or on one run of it:

* `wf_prog`: the names of the declarations and of the constructors are distinct, no declaration has the name of a builtin, no literal needs the inference of its enumeration type, and the tags of each inductive are distinct;
* `tr_ok`: declarations without parameters, which are computed once before the entry, are used in dependency order, and arities agree;
* `uses_proved_builtins_all`: every builtin called has a proved specification, with the expected layout of `List`, `Int`, `Bool` and strings;
* `ceval_prog fuel p = Ok v`: the run of the checked interpreter ([`CEval.v`](/theories/lambdapure/CEval.v)) succeeds. It is stuck, besides where `Eval.v` is, when a natural number reaches $2^{63}$, which is the bound of the primitive integers that represent `Nat`, when `UInt64` or `USize` values reach it, or on `String.decEq` of a string that is not ASCII;
* for the pipeline, `anf_ok`: the λANF term is closed with distinct binders, and the pipeline starts from a fresh variable.

The translation allocates an object together with its scalar fields, so their writes must follow the allocation directly. For a program with another `let` between them it fails with the error `scalar field not written`.

The primitive environment of `bstep_e` is defined, not assumed: each operation is that of Rocq's `PrimInt63` (`prims_of` in [`Correct.v`](/theories/lambdapure/Correct.v)), and the proofs use the axioms `Uint63Axioms` of the standard library. That the generated code implements these operations is trusted.

`lambdapure c`, `wasm` and `anf` compute these checks ([`Checks.v`](/theories/lambdapure/Checks.v)) and print a warning for each one that fails; `--strict-verified` turns the warnings into an error. The run of the checked interpreter takes as long as the program does in an interpreter, so only `--strict-verified` computes it, with the fuel `--eval-fuel`. `lambdapure_run_correct` is the theorem for the function that the commands run: without a warning, and with a value `v` of the checked interpreter, the λANF term given to the code generator evaluates to a value related to `v`.

## From λ□ to λpure

`of_anf_correct_checked3` ([`OfANFNames.v`](/theories/lambdapure/OfANFNames.v)): if the λANF term `e` evaluates to `v` in `bstep_e`, then `pg_main` of the printed program evaluates, in the interpreter of `Eval.v`, to a value related to `v`. The hypotheses are:

* `of_anf_checks cenv e = true`: a computed check on the constructor environment and on the term, among others that no variable is bound twice. `lean-ir` computes it and warns when it fails, or refuses with `--strict-verified`;
* `prims_agreeT`: each primitive operation, i.e. each constant remapped to a Lean function, agrees with the λpure builtin of that name, or with the builtin followed by the conversion of its result that the next section describes. **This is assumed.** It holds trivially for a program without primitive operations.

[`OfANFCompose.v`](/theories/lambdapure/OfANFCompose.v) composes it with CertiRocq's λANF passes (`anf_to_lambdapure_correct`, `anf_to_lambdapure_fo`) and, for programs without primitives, with its translation from λ□ (`lambdabox_to_lambdapure_correct`). The last theorem depends on the axioms of the front end, among them `ECoInductiveToInductive.trust_cofix : forall A : Type, A`, from which everything follows, so it is a statement of the composition and not evidence for it. `of_anf_apply_correct` ([`OfANFEntry.v`](/theories/lambdapure/OfANFEntry.v)) is about the entry `pg_main_apply`.

### Remapped constants

A constant remapped to a Lean function `F` becomes a call of `F`, and the program uses the result at the type of the constant. The two types need the same constructors in the same order, and $\lambda_\square$ does not say whether they have them: `true` is the first constructor of Rocq's `bool` and the second of Lean's `Bool`, so a Rocq comparison remapped to `Nat.decLt` would exchange the branches. `lean-ir` therefore refuses ([`Remap.v`](/theories/lambdapure/Remap.v)), with an error that names the constant,

* a function that returns Lean's `Bool` or `Decidable`, or that is not a builtin of `Eval.v`, unless a custom attribute of the constant declares its result;
* a function whose result is a number and that the program examines with a `match`, or a function on numbers or strings that gets a constructor of the program as argument, as happens for constants on `nat`, `positive`, `N` or `Z` (both are found where they are direct, and not through a variable of a function);
* a wrong number of arguments.

The declaration is an entry of `custom_attributes_opts` in the [attribute file](format.md#attribute-files):

* `lean_order`: the result type of the constant has as many constructors as that of `F`, in Lean's order and all without arguments after the middle-end, which removes most proofs (a `match` on a constructor that keeps an argument is refused);
* `lean_numbers`: the constant computes what `F` does on the arguments of the program. In particular its numbers are primitive integers, and no operation reaches $2^{63}$ or goes below 0;
* `lean_result IND C0 C1 …`: the `i`-th constructor of the result type of `F` is `Ci` of the inductive `IND` of the program. If `Ci` has arguments, they must be proofs or types: they are erased. `lean-ir` adds a declaration that calls `F` and converts its result. For a Rocq comparison it is `lean_result bool false true`; for a constant of type `comparison` that is `Gt` when `F` is false and `Lt` when it is true, `lean_result comparison Gt Lt`; for a `sumbool`, `lean_result sumbool right left`.

A declaration is trusted: a wrong one gives a wrong program. There is a warning for every other remapped constant, unless it is an operation of Rocq's primitive integers that agrees with `F` on all arguments: `eqb`, `ltb` and `leb` with the comparisons of `Nat`, `UInt64` and `USize`, and `land`, `lor`, `lxor`, `lsr`, `div` and `mod` with those of `Nat`. `add`, `sub` and `mul` are not among them, since Rocq computes them modulo $2^{63}$: `PrimInt63.add` of $2^{63}-1$ and 1 is 0, and `Nat.add` gives $2^{63}$. With `--strict-verified` the warning is an error, so that such a program needs `lean_numbers`. A declared function that is not a builtin of `Eval.v` gives a warning in any case, because the theorem does not cover it.

## What is trusted

Both theorems are about the λpure semantics of `Eval.v`. It transcribes the interpreter `LcnfProof.Impure` of lean-to-lambdabox, which is written in Lean. That the two agree is tested, on the programs of `test/lambdapure` and on the results of the builtins on a grid of arguments, and not proved. That the interpreter describes what Lean's compiler does with λpure is outside this repository.

## Tests

`dune build @test/lambdapure/runtest` checks, without other tools:

* the 190 programs of [`test/lambdapure`](/test/lambdapure) and its subdirectory `more`, 188 of them exported from Lean with the result of the Lean interpreter: `Eval.v` gives the same result, a changed expected result is reported, the programs are compiled to C and WebAssembly, and every check of the theorem holds, with the run of the checked interpreter;
* the $\lambda_\square$ programs of [`test/lambdapure/lean-ir`](/test/lambdapure/lean-ir): the value of `pg_main` of the output of `lean-ir`, and the errors and warnings for remapped constants.

Two scripts need other tools:

* [`run-c.sh`](/test/lambdapure/run-c.sh) compiles the C and WebAssembly programs, runs them and compares the values. It needs `python3`, a C compiler and, for WebAssembly, Node.js. `scripts/lambdapure-test.py` does the same and writes the tables `RESULTS.md`.
* [`lean-semantics/run.sh`](/test/lambdapure/lean-semantics/run.sh) compares `Eval.v` with the Lean interpreter, on the programs and on the 206 builtins of a grid of arguments. It needs a checkout of lean-to-lambdabox.
