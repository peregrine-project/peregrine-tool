(** * A reader of the λpure S-expressions of [#export_impure]

    The S-expressions are parsed with CeresS ([parse_sexp], which decodes the
    backslash escapes of string atoms: quote, backslash, newline) and read into the syntax of
    [Syntax.v]. The recursive parts ([code], [result]) are read by structural
    recursion on the S-expression, so no guard checking is bypassed. *)

From Stdlib Require Import List NArith ZArith.
From MetaRocq.Utils Require Import bytestring.
From CeresBS Require Import Ceres.
From Peregrine.lambdapure Require Import Syntax.

Import ListNotations.
Local Open Scope bs_scope.

(** Errors are strings. *)
Definition rd (A : Type) := sum string A.

Definition rbind {A B} (m : rd A) (f : A -> rd B) : rd B :=
  match m with inl e => inl e | inr a => f a end.
Definition rret {A} (a : A) : rd A := inr a.
Definition rfail {A} (s : string) : rd A := inl s.

Local Notation "x <- m ;; k" := (rbind m (fun x => k)) (at level 61, m at next level, right associativity).

Fixpoint rmap {A B} (f : A -> rd B) (l : list A) : rd (list B) :=
  match l with
  | [] => rret []
  | a :: l => b <- f a ;; bs <- rmap f l ;; rret (b :: bs)
  end.

(** A short description of an S-expression, for error messages. *)
Definition show_sexp_head (e : sexp) : string :=
  match e with
  | Atom_ (Raw s) => s
  | Atom_ (Str s) => """" ++ s ++ """"
  | Atom_ (Num _) => "<number>"
  | List (Atom_ (Raw s) :: _) => "(" ++ s ++ " ...)"
  | List _ => "(...)"
  end.

Definition err {A} (what : string) (e : sexp) : rd A :=
  rfail ("lambdapure reader: expected " ++ what ++ ", got " ++ show_sexp_head e).

(** ** Atoms *)

Definition rd_N (e : sexp) : rd N :=
  match e with
  | Atom_ (Num z) => if (0 <=? z)%Z then rret (Z.to_N z) else err "a natural number" e
  | _ => err "a natural number" e
  end.

Definition rd_str (e : sexp) : rd string :=
  match e with
  | Atom_ (Str s) => rret s
  | _ => err "a string" e
  end.

Definition rd_list (e : sexp) : rd (list sexp) :=
  match e with
  | List l => rret l
  | _ => err "a list" e
  end.

(** ** Types *)

Definition rd_ty (e : sexp) : rd ty :=
  match e with
  | Atom_ (Raw s) =>
    if s =? "obj" then rret TObj
    else if s =? "tobj" then rret TTObj
    else if s =? "tagged" then rret TTagged
    else if s =? "u8" then rret TU8
    else if s =? "u16" then rret TU16
    else if s =? "u32" then rret TU32
    else if s =? "u64" then rret TU64
    else if s =? "usize" then rret TUSize
    else if s =? "float" then rret TFloat
    else if s =? "float32" then rret TFloat32
    else if s =? "erased" then rret TErased
    else if s =? "void" then rret TVoid
    else err "a type" e
  | List [Atom_ (Raw "other"); s] => s <- rd_str s ;; rret (TOther s)
  | _ => err "a type" e
  end.

Definition rd_btype (e : sexp) : rd btype :=
  match e with
  | List [Atom_ (Raw "enum"); i; t] => i <- rd_str i ;; t <- rd_ty t ;; rret (BEnum i t)
  | _ => t <- rd_ty e ;; rret (BTy t)
  end.

Definition rd_param (e : sexp) : rd param :=
  match e with
  | List [x; bt] => x <- rd_N x ;; bt <- rd_btype bt ;; rret (x, bt)
  | _ => err "a parameter" e
  end.

Definition rd_params (e : sexp) : rd (list param) :=
  l <- rd_list e ;; rmap rd_param l.

Definition rd_ctor_info (e : sexp) : rd ctor_info :=
  match e with
  | List [Atom_ (Raw "ctor_info"); n; c; s; u; ss] =>
    n <- rd_str n ;; c <- rd_N c ;; s <- rd_N s ;; u <- rd_N u ;; ss <- rd_N ss ;;
    rret (mk_ctor_info n c s u ss)
  | _ => err "a ctor_info" e
  end.

Definition rd_arg (e : sexp) : rd arg :=
  match e with
  | Atom_ (Raw "erased") => rret AErased
  | List [Atom_ (Raw "var"); x] => x <- rd_N x ;; rret (AVar x)
  | _ => err "an argument" e
  end.

Definition rd_args (e : sexp) : rd (list arg) :=
  l <- rd_list e ;; rmap rd_arg l.

(** ** Values *)

Definition rd_value (e : sexp) : rd value :=
  match e with
  | Atom_ (Raw "erased") => rret VErased
  | List [Atom_ (Raw "lit_nat"); n] => n <- rd_N n ;; rret (VLitNat n)
  | List [Atom_ (Raw "lit_str"); s] => s <- rd_str s ;; rret (VLitStr s)
  | List [Atom_ (Raw "lit_u8"); n] => n <- rd_N n ;; rret (VLitU8 n)
  | List [Atom_ (Raw "lit_u16"); n] => n <- rd_N n ;; rret (VLitU16 n)
  | List [Atom_ (Raw "lit_u32"); n] => n <- rd_N n ;; rret (VLitU32 n)
  | List [Atom_ (Raw "lit_u64"); n] => n <- rd_N n ;; rret (VLitU64 n)
  | List [Atom_ (Raw "lit_usize"); n] => n <- rd_N n ;; rret (VLitUSize n)
  | List [Atom_ (Raw "ctor"); ci; a] => ci <- rd_ctor_info ci ;; a <- rd_args a ;; rret (VCtor ci a)
  | List [Atom_ (Raw "oproj"); i; x] => i <- rd_N i ;; x <- rd_N x ;; rret (VOproj i x)
  | List [Atom_ (Raw "uproj"); i; x] => i <- rd_N i ;; x <- rd_N x ;; rret (VUproj i x)
  | List [Atom_ (Raw "sproj"); n; o; x] =>
    n <- rd_N n ;; o <- rd_N o ;; x <- rd_N x ;; rret (VSproj n o x)
  | List [Atom_ (Raw "fap"); f; a] => f <- rd_str f ;; a <- rd_args a ;; rret (VFap f a)
  | List [Atom_ (Raw "pap"); f; a] => f <- rd_str f ;; a <- rd_args a ;; rret (VPap f a)
  | List [Atom_ (Raw "ap"); x; a] => x <- rd_N x ;; a <- rd_args a ;; rret (VAp x a)
  | _ => err "a value" e
  end.

(** ** Code, by structural recursion on the S-expression *)

Fixpoint rd_code (e : sexp) : rd code :=
  match e with
  | Atom_ (Raw "unreach") => rret CUnreach
  | List [Atom_ (Raw "let"); x; bt; v; k] =>
    x <- rd_N x ;; bt <- rd_btype bt ;; v <- rd_value v ;; k <- rd_code k ;;
    rret (CLet x bt v k)
  | List [Atom_ (Raw "jp"); j; ps; b; k] =>
    j <- rd_N j ;; ps <- rd_params ps ;; b <- rd_code b ;; k <- rd_code k ;;
    rret (CJp j ps b k)
  | List [Atom_ (Raw "jmp"); j; a] => j <- rd_N j ;; a <- rd_args a ;; rret (CJmp j a)
  | List [Atom_ (Raw "cases"); x; List alts] =>
    x <- rd_N x ;;
    alts <- (fix rd_alts (l : list sexp) : rd (list (alt_head * code)) :=
               match l with
               | [] => rret []
               | List [Atom_ (Raw "alt"); ci; k] :: l =>
                 ci <- rd_ctor_info ci ;; k <- rd_code k ;; r <- rd_alts l ;;
                 rret ((AltCtor ci, k) :: r)
               | List [Atom_ (Raw "default"); k] :: l =>
                 k <- rd_code k ;; r <- rd_alts l ;; rret ((AltDefault, k) :: r)
               | a :: _ => err "an alternative" a
               end) alts ;;
    rret (CCases x alts)
  | List [Atom_ (Raw "ret"); x] => x <- rd_N x ;; rret (CRet x)
  | List [Atom_ (Raw "uset"); x; i; y; k] =>
    x <- rd_N x ;; i <- rd_N i ;; y <- rd_N y ;; k <- rd_code k ;; rret (CUset x i y k)
  | List [Atom_ (Raw "sset"); x; n; o; y; t; k] =>
    x <- rd_N x ;; n <- rd_N n ;; o <- rd_N o ;; y <- rd_N y ;; t <- rd_ty t ;;
    k <- rd_code k ;; rret (CSset x n o y t k)
  | _ => err "code" e
  end.

(** ** Declarations, externs, inductives *)

Definition rd_decl (e : sexp) : rd decl :=
  match e with
  | List [Atom_ (Raw "decl"); n; ps; t; b] =>
    n <- rd_str n ;; ps <- rd_params ps ;; t <- rd_ty t ;; b <- rd_code b ;;
    rret (Decl n ps t b)
  | List [Atom_ (Raw "extern_decl"); n; ps; t] =>
    n <- rd_str n ;; ps <- rd_params ps ;; t <- rd_ty t ;; rret (ExternDecl n ps t)
  | _ => err "a declaration" e
  end.

Definition rd_extern (e : sexp) : rd extern :=
  match e with
  | List [Atom_ (Raw "extern"); n; Atom_ (Raw "unknown")] =>
    n <- rd_str n ;; rret (mk_extern n None)
  | List [Atom_ (Raw "extern"); n; a] =>
    n <- rd_str n ;; a <- rd_N a ;; rret (mk_extern n (Some a))
  | _ => err "an extern" e
  end.

Definition rd_field (e : sexp) : rd field :=
  match e with
  | Atom_ (Raw "erased") => rret FErased
  | Atom_ (Raw "void") => rret FVoid
  | List [Atom_ (Raw "object"); i; t] => i <- rd_N i ;; t <- rd_ty t ;; rret (FObject i t)
  | List [Atom_ (Raw "usize"); i] => i <- rd_N i ;; rret (FUSize i)
  | List [Atom_ (Raw "scalar"); b; o; t] =>
    b <- rd_N b ;; o <- rd_N o ;; t <- rd_ty t ;; rret (FScalar b o t)
  | _ => err "a field" e
  end.

Definition rd_constructor (e : sexp) : rd constructor :=
  match e with
  | List [Atom_ (Raw "constructor"); n; c; np; nf; ci; fs] =>
    n <- rd_str n ;; c <- rd_N c ;; np <- rd_N np ;; nf <- rd_N nf ;;
    ci <- rd_ctor_info ci ;; fs <- rd_list fs ;; fs <- rmap rd_field fs ;;
    rret (mk_constructor n c np nf ci fs)
  | _ => err "a constructor" e
  end.

Definition rd_inductive (e : sexp) : rd inductive :=
  match e with
  | List [Atom_ (Raw "inductive"); n; np; t; cs] =>
    n <- rd_str n ;; np <- rd_N np ;; t <- rd_ty t ;; cs <- rd_list cs ;;
    cs <- rmap rd_constructor cs ;; rret (mk_inductive n np t cs)
  | _ => err "an inductive" e
  end.

(** ** Results *)

Fixpoint rd_result (e : sexp) : rd result :=
  match e with
  | Atom_ (Raw "erased") => rret RErased
  | List [Atom_ (Raw "num"); n] => n <- rd_N n ;; rret (RNum n)
  | List [Atom_ (Raw "str"); s] => s <- rd_str s ;; rret (RStr s)
  | List [Atom_ (Raw "obj"); ci; List objs; List scs] =>
    ci <- rd_ctor_info ci ;;
    objs <- (fix go (l : list sexp) : rd (list result) :=
               match l with
               | [] => rret []
               | a :: l => r <- rd_result a ;; rs <- go l ;; rret (r :: rs)
               end) objs ;;
    scs <- rmap (fun kv => match kv with
                           | List [k; v] => k <- rd_N k ;; v <- rd_N v ;; rret (k, v)
                           | _ => err "a scalar field" kv
                           end) scs ;;
    rret (RObj ci objs scs)
  | List [Atom_ (Raw "pap"); f; List args] =>
    f <- rd_str f ;;
    args <- (fix go (l : list sexp) : rd (list result) :=
               match l with
               | [] => rret []
               | a :: l => r <- rd_result a ;; rs <- go l ;; rret (r :: rs)
               end) args ;;
    rret (RPap f args)
  | _ => err "a result" e
  end.

(** ** Programs *)

Definition rd_tagged_list (tag : string) (e : sexp) : rd (list sexp) :=
  match e with
  | List (Atom_ (Raw t) :: l) => if t =? tag then rret l else err tag e
  | _ => err tag e
  end.

Definition rd_program (e : sexp) : rd program :=
  match e with
  | List [Atom_ (Raw "impure_program"); entry; ds; xs; is; ex] =>
    entry <- rd_str entry ;;
    ds <- rd_tagged_list "decls" ds ;; ds <- rmap rd_decl ds ;;
    xs <- rd_tagged_list "externs" xs ;; xs <- rmap rd_extern xs ;;
    is <- rd_tagged_list "inductives" is ;; is <- rmap rd_inductive is ;;
    ex <- rd_tagged_list "expected" ex ;;
    ex <- match ex with [r] => rd_result r | _ => rfail "lambdapure reader: expected one result" end ;;
    rret (mk_program entry ds xs is ex)
  | _ => err "an impure_program" e
  end.

(** Parse and read a program. *)
Definition program_of_string (s : string) : rd program :=
  match parse_sexp s with
  | inl _ => rfail "lambdapure reader: the input is not an S-expression"
  | inr e => rd_program e
  end.
