# Peregrine Backends

Peregrine backends compiles a $\lambda_\square$ or $\lambda_\square^T$ program down to one of several target languages. The choice of target is encoded in the `backend_config` field of the [configuration](format.md).

The table below summarises supported the backends


| Backend      | Source  | Verified | Verified printer | Target format       | Readability | Memory handling |
|--------------|---------|----------|------------------|---------------------|-------------|-----------------|
| C            | untyped | partial, see below | ✗ | C-light                    | ✗ | Verified GC |
| WebAssembly  | untyped | ✓ | ✗ | Binary format              | ✗ | Bump allocator, no GC |
| LLVM (experimental) | untyped | partial, see below | ✗ | Textual LLVM IR (`.ll`) | ✗ | CertiRocq GC (`gc_stack.c`) |
| OCaml        | untyped | ✓ | ✗ | Malfunction Serialized AST | ✗ | GC |
| CakeML       | untyped | ✓ | ✗ | Serialized AST             | ✗ | GC |
| Rust         | typed (untyped: experimental) | ✗ | ✗ | Source language            | ✓ | Bump allocator, no GC |
| Elm          | typed (untyped: experimental) | ✗ | ✗ | Source language            | ✓ | - |
| Lean         | untyped | ✗ | ✗ | Source language            | ✗ | Reference counting (Lean runtime) |
| F# (experimental) | untyped | ✗ | ✗ | Source language       | ✗ | .NET GC |
| Koka (experimental) | untyped | ✗ | ✗ | Source language     | ✗ | Reference counting (Perceus) |
| Koka, typed (experimental) | typed (untyped: inferred) | ✗ | ✗ | Source language | ✓ | Reference counting (Perceus) |
| AST (debug)  | either  | ✓ | ✓ | Serialized AST             | ✗ | - |
| Eval (debug) | either  | ✗ | ✗ | -                          | ✗ | -  |

[review.md](review.md) lists, for each backend, the theorem, the trusted definitions and what is outside the proof.


## C

C backend extracting to surface level C-light (a subset of C). It accepts both typed and untyped ASTs as input.
Implemented in [CertiRocq](https://github.com/CertiRocq/certirocq/).

Output — a C-light program as a single `.c` and `.h` file. The CLI writes a `.c` file plus a `.h` header; the C must be linked against the CertiRocq runtime and glue code (see the [CertiRocq plugin docs](https://github.com/CertiRocq/certirocq/wiki/The-CertiRocq-plugin#compiling-the-generated-c-code)). The C output can then be compiled with [CompCert](https://compcert.org/) or any standard C compiler.

What is proved: the translation from $\lambda_\square$ to LambdaANF and the LambdaANF passes (CertiRocq's `anf_correct_top` and `anf_pipeline_correct`). The C code generator that the pipeline uses, `LambdaANF_to_Clight_stack.v`, has no correctness theorem: `LambdaANF_to_Clight_correct.v` proves an older generator, is not in CertiRocq's `_CoqProject` and does not compile ([CertiRocq/certirocq#64](https://github.com/CertiRocq/certirocq/issues/64)). Code generation and the printer ([src/printC/printClight.ml](/src/printC/printClight.ml)) are therefore unverified; see [review.md](review.md#c).

## WebAssembly

WebAssembly(Wasm) backend extracting to Wasm binary format. It uses the Wasm 2.0 standard with tail-call extension. It accepts both typed and untyped ASTs as input.
Implemented in [CertiRocq](https://github.com/CertiRocq/certirocq/).

Output — a file the binary-encoded Wasm module. The CLI writes a `.wasm` file. The module exports the main function as `main_function`.
The code can be executed by any Wasm 2.0 compatible runtime that supports the [tail-call extension](https://webassembly.org/features/) (e.g. recent Node.js, Wasmtime, modern browsers).

What is proved: CertiRocq's `LambdaANF_Wasm_related` relates the evaluation of the LambdaANF program to the execution of the module in WasmCert-Coq's semantics. The binary encoding is WasmCert-Coq's `binary_of_module`, which has round-trip tests but no correctness theorem; see [review.md](review.md#webassembly).

## LLVM

LLVM backend extracting to textual LLVM IR. It accepts both typed and untyped ASTs as input. Experimental.
Implemented in `CertiRocq.CodegenLLVM`, which is in no CertiRocq release and not in CertiRocq main yet: Peregrine pins by commit, in [rocq-peregrine.opam](/rocq-peregrine.opam), the `peregrine` branch of [peregrine-project/certirocq](https://github.com/peregrine-project/certirocq/tree/peregrine) (CertiRocq main plus the LLVM backend), together with the unreleased [Vellvm](https://github.com/vellvm/vellvm) commit it depends on.

Output — a single `.ll` module that defines `i64 @certirocq_main(ptr %tinfo)` and declares `@garbage_collect`. It uses the value representation and runtime of the C backend: link it with CertiRocq's `gc_stack.c` (in `$(coqc -where)/user-contrib/CertiRocq/Plugin/runtime/`) and a C `main` that calls `make_tinfo()` and then `certirocq_main`, e.g. `clang prog.ll main.c gc_stack.c`. The C glue that prints values works on the result as well (see [test/src/c.ts](/test/src/c.ts)).

What is proved ([`LLVM_sim_exp.v`](https://github.com/peregrine-project/certirocq/blob/peregrine/theories/CodegenLLVM/LLVM_sim_exp.v), theorem `LambdaANF_to_LLVM_correct`): when a LambdaANF program terminates with a value, the emitted module, run in Vellvm's semantics, either runs out of memory or returns a word that represents that value. The theorem assumes `runtime_correct`, a specification of `garbage_collect` and `make_tinfo` that is not proved for the real `gc_stack.c`, and that the program is `llvm_restricted`: no primitive operations, no primitive values other than 63-bit integers, no nested function definitions, boxed constructors with ordinals below 251 (`gc_stack.c` does not scan the fields of objects whose tag is 251 or more, OCaml's no-scan tags), and allocation chunks that fit in the nursery of `gc_stack.c`. The backend rejects a program with a boxed constructor ordinal of 251 or more, an allocation chunk larger than the nursery, or an allocating primitive (no GC roots would be registered around it); other programs outside these restrictions are compiled with a warning, and nothing is proved for them. `LambdaBox_to_LLVM_correct_metarocq` extends the theorem to the λ□ program: when it evaluates in MetaRocq's semantics to a tree of constructors, and a boolean test of the intermediate programs (`llvm_checks`, which the backend does not run) holds, the module runs out of memory or returns a word that represents that value ([review.md](review.md#llvm) gives the statement and its hypotheses). Divergence is not covered. The printer from Vellvm's AST to `.ll` text, and clang, are outside the proof.

After CertiRocq, Peregrine marks `tail` a call whose result the block returns at once and whose arguments are `i64` values or the thread info ([`LLVMTail.v`](/theories/backends/LLVMTail.v), #134). Vellvm gives the marker no semantics, so the pass preserves the behaviour in Vellvm and the theorem extends to the marked module ([`LLVMTail_correct.v`](/theories/backends/LLVMTail_correct.v)). That theorem holds whether the marker is right or not, so the promise the marker makes to LLVM is outside it. The marker is right because of two properties of the emitter that the pass does not check: it converts no `alloca` address to an `i64`, and it has unlinked every shadow-stack frame of the caller at such a call. At the current CertiRocq pin only the calls of `Eapp` have that shape, and the pipeline rarely emits them: a call in tail position is an `Eletapp`, followed by the restore of the frame pointer, so tail recursion still grows the native stack. With the frame change of CertiRocq/certirocq#155 (396d1204), the calls of such an `Eletapp` are marked too, and clang can turn them into jumps: on Fannkuch the peak goes from 324 MB to 11 MB.

## OCaml

OCaml backend extracting to serialized [malfunction](https://github.com/stedolan/malfunction) AST. It accepts both typed and untyped ASTs as input.
Implemented in [coq-verified-extraction](https://github.com/yforster/coq-verified-extraction).

Output — serialized malfunction AST. The CLI writes a `.mlf` file containing the source; it is compiled with the [malfunction](https://github.com/stedolan/malfunction) tool.

The backend runs name annotation and the compilation to malfunction of verified extraction ([`OCamlBackend.v`](/theories/backends/OCamlBackend.v), `malfunction_pipeline`). Its correctness theorem assumes a precondition: the program is well formed for it (among others closed, without boxes and without primitive strings), and its inductive types have few enough constructors and constructor arguments. The backend checks it (`malfunction_check`), but compiles every program the same way, with `compile_ocaml`. When the check fails, it compiles the program anyway and warns, e.g. `Warning: OCaml backend: Program contains primitive strings; this program is outside verified-extraction's correctness theorem, so the generated code is not covered by the proof.` The proof does not cover such output. `--strict-verified` turns the warning into an error ([usage.md](usage.md#common-options)). `extract_ocaml_verified` proves that output without a warning is the printed result of `malfunction_pipeline`. Axioms and remapped constants get placeholder bodies for the check and are emitted as external references afterwards ([`ExtractionCheck.v`](/theories/backends/ExtractionCheck.v)); their realization is trusted.

## CakeML

CakeML backend extracting to serialized CakeML AST 

Output — serialized AST. The CLI writes a `.cml` file.
The `.cml` file can be compiled using the [CakeML compiler](https://cakeml.org/) using the flags `--sexp=true --exclude_prelude=true --skip_type_inference=true`.

As for OCaml, the backend checks a precondition (`cakeml_check` in [`CakeMLBackend.v`](/theories/backends/CakeMLBackend.v)), compiles every program with `compile_cakeml`, and warns when the check fails (an error with `--strict-verified`). The check has three parts: the program has no axioms (constants without a body; this includes remapped constants, whose bodies the middle end drops), the precondition of the name annotation pass (the program is well formed for it: among others closed, without boxes and without primitive values), and `names_ok` of cakeml-backend's `CompileCorrect.v` on the annotated program, since the compiler keeps Rocq's names. `names_ok` asks that the printed names of the constants are pairwise distinct, and likewise those of the constructors; that local binders contain no `.`, so that they do not shadow a constant; and that the binders of each `match` branch are distinct and as many as the constructor's arguments. `extract_cakeml_verified` proves that output without a warning is the printed result of `cakeml_pipeline`, whose transform `compile_to_cakeml` carries cakeml-backend's compiler correctness theorem (`cakeml_correct_named_vrel`). [`PipelineCakeML.v`](/theories/PipelineCakeML.v) composes it with the middle end: `peregrine_untyped_cakeml` (and `peregrine_typed_cakeml` for typed input) states that when the middle end and the backend succeed without a warning and the input program evaluates to a first-order value `v`, the main expression of the `.cml` file evaluates, in CakeML's big-step semantics and after its datatype and `val` declarations, to a value related to `v`; `cakeml_output_correct_fo` gives the CakeML value itself when `v` is a tree of constructors. The theorems use CakeML's semantics as formalized in cakeml-backend; type inference, which `cake` skips, is not covered, and the generated datatype declarations are only read for their constructor names and arities.

## Rust

Rust backend extracting to surface level Rust code. The backend works on typed AST.
Untyped input is accepted as well: the middle-end first annotates it with types by Hindley-Milner inference ([EHindleyMilner.v](/theories/erasure/EHindleyMilner.v)), reconstructing the datatype signatures (type parameters, constructor field types) from how the constructors are used in the program. It is proved that erasing the annotations gives back the input and that the annotations are well scoped; the annotations themselves are unverified. When the program is not typable this way (dependent elimination, type-level computation, an inductive used at two incompatible field types, a constant used before its declaration, unsupported term forms such as primitives) peregrine fails with a message naming the constant and the types that did not unify; provide a typed program in that case. The reconstructed signature is the most general one consistent with the uses seen, so it can be more polymorphic than the source declaration (a record field may become a type parameter), and the body of an erased type parameter is typed `()`. Only type parameters become type parameters of the output: a parameter to which some constructor application passes a value (a syntactic criterion), or that no field type mentions (a `Prop` or phantom parameter), is dropped. Typed extraction drops value and `Prop` parameters too, but keeps phantom ones. `let`-bound and local fixpoint definitions are not generalised, so a `let`-bound function used at two types is rejected, and an axiom gets the type `forall a. a`. Postponed work, including a proof that the annotations type the terms, is tracked in [#79](https://github.com/peregrine-project/peregrine-tool/issues/79).
The backend is located in [`peregrine-project/rocq-typed-extraction`](https://github.com/peregrine-project/rocq-typed-extraction): the printer is [`rust/theories/RustExtract.v`](https://github.com/peregrine-project/rocq-typed-extraction/blob/74dcbc960a8d4fa04496b84d6447611159bd6c70/rust/theories/RustExtract.v) at the pinned commit, and Peregrine's wrapper is [`RustBackend.v`](/theories/backends/RustBackend.v). Typed erasure and the typed middle-end are proved (MetaRocq's `erasure/theories/Typed/`, Peregrine's `peregrine_typed_typed_fo`); the printer and the runtime crates are trusted ([review.md](review.md#rust)).

Output
* A single file; written to `<file>.rs` by the CLI.
* The generated Rust depends on [bumpalo](https://docs.rs/bumpalo/) v3 or later.
* Is compiled with the [Rust compiler](https://rust-lang.org/tools/install/)

### Numeric representations
`peregrine rust --rust-numbers=NUMBERS` selects the representation of `nat`, `positive`, `N` and `Z`. Each value is a backend configuration together with constant and inductive remappings ([theories/backends/](/theories/backends/)). The verbs `rust-gmp`, `rust-i64`, `rust-mixed`, `rust-mixed-narrow` and `rust-hybrid` are deprecated aliases of `rust --rust-numbers=gmp` and so on. `peregrine compile` with a configuration file uses no remapping unless the file gives one.

| `--rust-numbers` | `nat`/`positive`/`N`/`Z` | Operations | Remaps | Extra crate |
|----------|--------------------------|------------|--------|-------------|
| `peano` (default) | the inductive types, as extracted | the extracted functions | none | - |
| `gmp` | `&'a rug::Integer` (GMP) | GMP arithmetic | [RustGMPRemaps.v](/theories/backends/RustGMPRemaps.v) | [rug](https://docs.rs/rug/) 1 |
| `i64` | `i64` | native `i64` arithmetic, overflow not checked | [RustNativeRemaps.v](/theories/backends/RustNativeRemaps.v) | - |
| `mixed` | `&'a rug::Integer` | GMP, except `Nat.add`/`mul`/`sub`/`div`/`modulo`/`pow`/`eqb`/`leb`/`ltb` in `i64` | [RustMixedRemaps.v](/theories/backends/RustMixedRemaps.v) | rug 1 |
| `mixed-narrow` | `&'a rug::Integer` | GMP, except `Nat.div`/`modulo`/`pow` in `i64` | [RustMixedRemaps.v](/theories/backends/RustMixedRemaps.v) | rug 1 |
| `hybrid` | `Num<'a>`: one tagged word, a 63-bit integer when the value fits, else the address of an arena-allocated `rug::Integer` | tagged-word arithmetic with overflow checks, GMP on overflow or for a large argument | [RustHybridRemaps.v](/theories/backends/RustHybridRemaps.v) | rug 1 |

All but `peano` also remap `bool` to the Rust `bool` and `comparison` to `std::cmp::Ordering`. `peano` remaps nothing and produces what `peregrine compile` produces with an empty configuration.
The remapped operations are hand-written Rust strings; nothing about them is verified.

* `i64` computes in `i64` and does not check overflow: a result outside the `i64` range panics in a debug build and wraps around in a release build. `Nat.pow` casts its exponent to `u32`. Use it only for programs whose numbers stay in `i64`.
* `mixed` and `mixed-narrow` convert the arguments of the operations they run in `i64` with `to_i64().unwrap()`, which panics on an argument outside `i64`; the result of the `i64` operation is not checked, as for `i64`. [RustMixedCoherence.v](/theories/backends/RustMixedCoherence.v) proves, for a ZArith model of these operations, that they agree with the `nat` operations when arguments and result fit in `i64`; it says nothing about the emitted Rust.
* `hybrid` keeps a value in a tagged 63-bit word while it fits and computes exactly otherwise: an operation on small arguments uses `checked_*` arithmetic on the tagged words and moves to GMP on overflow, and a result that fits is stored as a small value again. Only large values are allocated, and a number takes 8 bytes, as in `i64`. [RustHybridCoherence.v](/theories/backends/RustHybridCoherence.v) proves, for a model of these operations over `Z`, that the fast paths, floor division, the comparisons, the eliminators and every remapped function agree with the Rocq definitions; it says nothing about the emitted Rust.
* The GMP eliminators of `gmp`, `mixed`, `mixed-narrow` and `hybrid` leak (`Box::leak`) the predecessor they compute; for `hybrid` only a large one.

## Elm

Elm backend extracting to surface level Elm code. The backend works on typed AST.
Untyped input is accepted and annotated as for [Rust](#rust).
The backend is located in [`peregrine-project/rocq-typed-extraction`](https://github.com/peregrine-project/rocq-typed-extraction).

Output
* A single file; written to `<file>.elm` by the CLI.
* The result has no external dependencies and is compiled with the [Elm compiler](https://guide.elm-lang.org/install/elm).

## Lean

Lean backend extracting to surface level Lean 4 code. It accepts both typed and untyped ASTs as input.
The backend is unverified. It is implemented in [`theories/lean/`](/theories/lean/) and [`theories/backends/LeanBackend.v`](/theories/backends/LeanBackend.v).

Output
* A single file; written to `<file>.lean` by the CLI.
* The generated Lean depends on the runtime library [`lean/Peregrine/Runtime.lean`](/lean/Peregrine/Runtime.lean).
* Is compiled with [Lake](https://lean-lang.org/install/), see [`lean/README.md`](/lean/README.md).

## F# (experimental)

Experimental F# backend extracting to surface level F# code. It accepts both typed and untyped ASTs as input.
The backend is unverified. It shares the intermediate representation and the compiler of the [Lean backend](#lean) ([`theories/lean/`](/theories/lean/)); its printer is [`theories/fsharp/PrintFSharp.v`](/theories/fsharp/PrintFSharp.v), and [`theories/backends/FSharpBackend.v`](/theories/backends/FSharpBackend.v) wraps both.

Output
* A single, self-contained `.fs` file, including an inlined runtime helper, so it has no external dependencies. Note the emitted file cannot run under `dotnet fsi` (scripts reject top-level `module` declarations); compile it inside a .NET project.
* Every value is printed as `obj`; source inductives become `[<RequireQualifiedAccess>]` discriminated unions, and nullary constants are wrapped in `Lazy<obj>` so they are not forced at module-init time.
* Compile and run with [`dotnet`](https://dotnet.microsoft.com/) in `Release` mode — `Debug` builds and `dotnet fsi` disable .NET tail calls. Deep non-tail recursion should run on a large-stack thread (the test harness uses a 512 MiB stack).
* Programs with primitive values (`tPrim`) are rejected at compile time. Constant remapping works as in the Lean backend: `re_const_s` is an F# expression taking curried `obj` arguments and returning `obj`, and `re_const_ext` names a module to open.
* A nested mutual fixpoint, which no current frontend produces, compiles to code that fails when it is evaluated.
* A top-level mutual fixpoint is emitted with the constant named after its first member, when that constant selects that member, as in the Lean backend. Other constants that select a member keep their name only if a member has it.

## Koka (experimental)

Experimental [Koka](https://koka-lang.github.io/) backend extracting to Koka source code. It accepts both typed and untyped ASTs as input.
The backend is unverified. It shares the intermediate representation and the compiler of the [Lean backend](#lean) ([`theories/lean/`](/theories/lean/)); its printer is [`theories/koka/PrintKoka.v`](/theories/koka/PrintKoka.v), and [`theories/backends/KokaBackend.v`](/theories/backends/KokaBackend.v) wraps both.

Output
* A single `.kk` file. Every value has type `any`; an identity `extern`, `pg_cast`, converts between `any` and the datatypes, so constructors are cast to `any` and a discriminant is cast to its datatype before a `match`. Functions return `pure any`, which allows general recursion and an incomplete match.
* Each source inductive becomes a Koka type whose fields have type `any`. Names are prefixed by their kind: `pg_` for functions, `v_` for locals, `t_` for types and `C_<type>_<index>_` for constructors.
* Nullary constants are `delayed` values, forced on first use.
* Compile with `koka -O2 -o <exe> <file>.kk`, after adding a `main`. Koka's runtime uses Perceus reference counting, including the reuse of unshared constructor cells.
* Programs with primitive values (`tPrim`) are rejected at compile time. Constant remapping works as in the Lean backend: `re_const_s` is a Koka expression applied to the arguments, of type `any`, and `re_const_ext` names a module to import.
* A nested mutual fixpoint, which no current frontend produces, compiles to code that fails when it is evaluated.

## Koka, typed (experimental)

`peregrine koka-typed` prints typed lambda-box as Koka with its types: each inductive becomes a Koka type with type parameters and typed fields, and each constant a function with its type scheme, so the program needs no casts and Koka's own optimizations see the real types. Untyped input is typed by Hindley-Milner inference first, as for Rust and Elm. The printer is [`theories/koka/PrintKokaTyped.v`](/theories/koka/PrintKokaTyped.v).

This is the Koka backend to use; the untyped `koka` verb is the fallback for the programs it rejects.

* Functions take as many arguments as their body has leading lambdas; a saturated call is a direct call, and any other use builds curried closures, which the arrow types denote. Every function returns `pure`.
* A monomorphic nullary constant is a `delayed` value; a polymorphic one is a nullary function.
* The backend rejects a program with a type it cannot express (`TAny`, a type variable applied to arguments), primitive values, projections and `lazy`; the untyped `koka` verb compiles those. Peregrine rejects cofixpoints for every backend.
* It also rejects nested groups of mutual fixpoints, and two names that differ only in case (`pg_x_fooBar` and `pg_x_foobar`), which Koka identifies.
* A remapped constant is called with its `re_const_arity` arguments, and its `re_const_ext`, if any, is imported.

## Debug backends

Backends used for debugging.

### AST

Output the AST after running the middle-end pipeline.
Useful for debugging the pipeline and for inspecting intermediate steps in the middle-end.
Implemented in [`theories/backends/ASTBackend.v`](/theories/backends/ASTBackend.v); used by `peregrine ast`.

Output — a single file written by the CLI to `<file>.ast` (default extension is preserved across IR choices).

### Eval

Evaluates the $\lambda_\square$ input using an interpreter.
Implemented in [`theories/backends/EvalBackend.v`](/theories/backends/EvalBackend.v); used by `peregrine eval`.

Output — a string containing the printed value. The CLI prints it on stdout.



# Backend support
TODO

# Writing a new backend

Adding a new backend to Peregrine consists of two tasks.

1) Writing the backend
   - Implementing translation from $\lambda_\square$ or $\lambda_\square^T$ to the target language
   - Implementing printing or serialization of the target language. To properly integrate with Peregrine the result of the backend must be a string or list of strings. 
   - Optionally handling optional features such as remapping or split extraction
2) Integrating with Peregrine
   - Declare option format and default options and implement serialization
   - Declare which transformations and optimizations are required, optional, or incompatible with the backend, and provide default options for passes
   - Declare which features are supported by the backend
   - Implement name sanitization for the backend if necessary
   - Add wrapper function calling the backend and add it to `run_backend` in [`Pipeline.v`](/theories/Pipeline.v)
