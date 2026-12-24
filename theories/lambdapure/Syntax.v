(** * λpure: the syntax of Lean's impure LCNF at the [toImpure] stage

    The grammar of [proof/LcnfProof/Impure/FORMAT.md] of lean-to-lambdabox,
    the S-expression format written by [#export_impure]. Variables are
    numbered per declaration ([N]); names and string literals are
    bytestrings. *)

From Stdlib Require Import List NArith.
From MetaRocq.Utils Require Import bytestring.

Import ListNotations.

(** Equality of bytestrings. *)
Infix "=?" := String.eqb : bs_scope.

(** Impure types ([ImpureType] of [Lean/Compiler/LCNF/Types.lean]). *)
Inductive ty : Set :=
| TObj | TTObj | TTagged
| TU8 | TU16 | TU32 | TU64 | TUSize
| TFloat | TFloat32
| TErased | TVoid
| TOther (s : string).

(** The type of a binder: an impure type, marked [BEnum I t] when the mono
    type of the binder is the enumeration [I]. *)
Inductive btype : Set :=
| BTy (t : ty)
| BEnum (ind : string) (t : ty).

(** [ctor_info name cidx size usize ssize]. *)
Record ctor_info : Set := mk_ctor_info {
  ci_name  : string;
  ci_cidx  : N;
  ci_size  : N;   (* object fields *)
  ci_usize : N;   (* USize fields *)
  ci_ssize : N    (* bytes of the other scalar fields *)
}.

Inductive arg : Set :=
| AVar (x : N)
| AErased.

Inductive value : Set :=
| VLitNat (n : N)
| VLitStr (s : string)
| VLitU8 (n : N) | VLitU16 (n : N) | VLitU32 (n : N) | VLitU64 (n : N)
| VLitUSize (n : N)
| VErased
| VCtor (ci : ctor_info) (args : list arg)    (* the object fields only *)
| VOproj (i : N) (x : N)
| VUproj (i : N) (x : N)
| VSproj (n : N) (off : N) (x : N)
| VFap (f : string) (args : list arg)         (* full application of a global *)
| VPap (f : string) (args : list arg)         (* partial application of a global *)
| VAp (x : N) (args : list arg).              (* application of a closure *)

(** The head of a [cases] alternative. Alternatives bind nothing. *)
Inductive alt_head : Set :=
| AltCtor (ci : ctor_info)
| AltDefault.

Definition param : Set := N * btype.

Inductive code : Set :=
| CLet (x : N) (bt : btype) (v : value) (k : code)
| CJp (j : N) (ps : list param) (body : code) (k : code)
| CJmp (j : N) (args : list arg)
| CCases (x : N) (alts : list (alt_head * code))
| CRet (x : N)
| CUnreach
| CUset (x : N) (i : N) (y : N) (k : code)
| CSset (x : N) (n : N) (off : N) (y : N) (t : ty) (k : code).

Inductive decl : Set :=
| Decl (name : string) (ps : list param) (ret : ty) (body : code)
| ExternDecl (name : string) (ps : list param) (ret : ty).

Definition decl_name (d : decl) : string :=
  match d with Decl n _ _ _ | ExternDecl n _ _ => n end.

(** [extern name arity]; [None] for [unknown]. *)
Record extern : Set := mk_extern {
  ext_name  : string;
  ext_arity : option N
}.

Inductive field : Set :=
| FObject (i : N) (t : ty)
| FUSize (i : N)
| FScalar (bytes : N) (off : N) (t : ty)
| FErased
| FVoid.

Record constructor : Set := mk_constructor {
  cstr_name    : string;
  cstr_cidx    : N;
  cstr_nparams : N;
  cstr_nfields : N;
  cstr_info    : ctor_info;
  cstr_fields  : list field
}.

Record inductive : Set := mk_inductive {
  ind_name    : string;
  ind_nparams : N;
  ind_ty      : ty;
  ind_ctors   : list constructor
}.

(** The value of the entry, as printed by [#export_impure]. *)
Inductive result : Set :=
| RErased
| RNum (n : N)
| RStr (s : string)
| RObj (ci : ctor_info) (objs : list result) (scalars : list (N * N))
| RPap (f : string) (args : list result).

Record program : Set := mk_program {
  prog_entry      : string;
  prog_decls      : list decl;
  prog_externs    : list extern;
  prog_inductives : list inductive;
  prog_expected   : result
}.
