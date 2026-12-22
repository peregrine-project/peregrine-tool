# Peregrine
[![Build](https://github.com/peregrine-project/peregrine-tool/actions/workflows/build.yml/badge.svg)](https://github.com/peregrine-project/peregrine-tool/actions/workflows/build.yml)
[![GitHub](https://img.shields.io/github/license/peregrine-project/peregrine-tool)](https://github.com/peregrine-project/peregrine-tool/blob/master/LICENSE)

Peregrine extracts code from proof assistants. Its frontends erase Rocq, Agda and Lean programs to $\lambda_\square$ (LambdaBox), the untyped lambda calculus of MetaRocq's verified erasure. Its middle-end, written and partly verified in Rocq, validates and transforms $\lambda_\square$. Its backends then compile the result to C, WebAssembly, LLVM IR, OCaml, CakeML, Rust, Elm, Lean, F# or Koka.

See [overview.md](doc/overview.md) for the pipeline and [usage.md](doc/usage.md) for every command and option.


## Install
Peregrine needs OCaml 4.14 and [opam](https://opam.ocaml.org/doc/Install.html):
```bash
opam repo add rocq-released https://rocq-prover.org/opam/released
opam update
opam install rocq-peregrine
```
This installs the `peregrine` command and the Rocq frontend. The Agda and Lean frontends are installed separately (see [Frontends](#frontends)). To build from source, see [dev.md](doc/dev.md).


## Quick start
```
peregrine BACKEND INPUT [-o OUTPUT] [OPTIONS]
```
`INPUT` is a proof-assistant source file or a $\lambda_\square$ program. Peregrine picks the frontend from the extension, runs it, and compiles the result with `BACKEND`:

```bash
# Rocq: extract the definition `main` of Prog.v to C (Prog.c and Prog.h); the load
# path comes from the nearest _RocqProject or _CoqProject
peregrine c Prog.v --entry main

# Agda: extract the definitions marked {-# COMPILE AGDA2LAMBOX main #-} to OCaml (Prog.mlf)
peregrine ocaml Prog.agda

# Lean: extract `main` of Prog.lean, in a Lake project that requires LeanToLambdaBox, to Rust
peregrine rust Prog.lean --entry main -o prog.rs

# A lambda box program, written by any frontend, to WebAssembly
peregrine wasm prog.ast -o prog.wasm

# Run the frontend only, or evaluate the program without any target toolchain
peregrine erase Prog.v --entry main -o prog.ast
peregrine eval prog.ast
```

Every optimisation pass is verified, so there is a single optimisation level,
the default. `-O0` turns the default passes off, and each
pass has its own `--PASS` / `--no-PASS` switch (see [doc/usage.md](doc/usage.md)).


## Frontends

| Frontend | Input | Tool that Peregrine runs | Typed $\lambda_\square^T$ | Verification | Project |
|----------|-------|--------------------------|---------------------------|--------------|---------|
| Rocq | `.v` | `rocq compile` with the Peregrine plugin (installed with `rocq-peregrine`) | yes | verified erasure (MetaRocq) | [plugin/](plugin/) |
| Agda | `.agda`, `.lagda`, `.lagda.*` | `agda2lambox` | yes | unverified | [agda2lambox](https://github.com/agda/agda2lambox) |
| Lean | `.lean` | `lake env lean`, in a Lake project that requires LeanToLambdaBox | no; typed backends infer the types | partially verified | [lean-to-lambdabox](https://github.com/peregrine-project/lean-to-lambdabox) |

Any other file is read as a $\lambda_\square$ program ([format.md](doc/format.md)). See [usage.md](doc/usage.md#frontends) for frontend setup and options, and [frontends.md](doc/frontends.md) for how each frontend works.


## Backends

| Command | Output | Input | Needed to run the output | Verification |
|---------|--------|-------|--------------------------|--------------|
| `c` | `.c` and `.h` (Clight) | untyped | a C compiler and the CertiRocq runtime | the stages up to LambdaANF verified (CertiRocq); C code generation and printer unverified, see [review.md](doc/review.md#c) |
| `wasm` | `.wasm` | untyped | a Wasm engine with tail calls (e.g. Wasmtime, Node.js) | verified compiler (CertiRocq-Wasm); binary printer tested, not verified |
| `llvm` | `.ll` | untyped | clang 15 or later and the CertiRocq runtime | verified from $\lambda_\square$ to Vellvm syntax for programs with a first-order result, under a hypothesis on the runtime; printer unverified, see [review.md](doc/review.md#llvm) |
| `ocaml` | `.mlf` (Malfunction) | untyped | `malfunction` and the OCaml compiler | verified compiler to Malfunction (verified extraction, `CompileCorrect.compile_correct`), not composed with the middle-end theorem; the glue assumes the axiom `trust_coq_kernel`; Malfunction and the OCaml compiler are trusted, see [review.md](doc/review.md#ocaml) |
| `cakeml` | `.cml` | untyped | the CakeML compiler | verified compiler to CakeML's AST, composed with the middle end (`peregrine_untyped_cakeml`); printer and type inference unverified, see [backends.md](doc/backends.md#cakeml) |
| `rust` | `.rs` | typed (types of untyped input are inferred) | `rustc` or `cargo` and the `bumpalo` crate (`rug` for some `--rust-numbers`) | typed erasure verified; printer unverified |
| `elm` | `.elm` | typed (types of untyped input are inferred) | the Elm compiler | typed erasure verified; printer unverified |
| `lean` (experimental) | `.lean` | untyped | Lake and the runtime in [lean/](lean/) | unverified |
| `fsharp` (experimental) | `.fs` | untyped | the .NET SDK | unverified |
| `koka` (experimental) | `.kk` | untyped | the Koka compiler | unverified |
| `koka-typed` (experimental) | `.kk` | typed (types of untyped input are inferred) | the Koka compiler | unverified |
| `eval` | the value, printed | untyped | nothing | debugging tool |
| `ast` | `.ast` | either | nothing | debugging tool |

The middle-end is only partly verified. Some pipeline preconditions are admitted ([Transforms.v](theories/erasure/Transforms.v)). Peregrine does not support cofixpoints (coinductive types): it rejects programs that contain them. The optional passes rest on axioms ([middleend.md](doc/middleend.md#optional-passes)). For each backend's output and runtime requirements, see [backends.md](doc/backends.md).


## Documentation

| File | Contents |
|------|----------|
| [overview.md](doc/overview.md) | the pipeline, from the frontends through the middle-end to the backends |
| [usage.md](doc/usage.md) | every command and option of the `peregrine` CLI, and frontend setup |
| [frontends.md](doc/frontends.md) | how the Rocq, Agda and Lean frontends produce $\lambda_\square$ |
| [middleend.md](doc/middleend.md) | the middle-end: validation, the transformation passes, what is proved |
| [backends.md](doc/backends.md) | each backend: output, runtime requirements, what is proved |
| [format.md](doc/format.md) | the $\lambda_\square$ IR, the pipeline configuration and their S-expression format |
| [dev.md](doc/dev.md) | building from source, repository layout, tests |
| [dependencies.md](doc/dependencies.md) | every dependency with its repository and pin, the policy for forks, how to update a pin |
| [review.md](doc/review.md) | for reviewers: per frontend and backend, the trusted definitions to read and the proofs to skip |
| [test/README.md](test/README.md) | the test suite, its configurations and the rules for expected failures |
