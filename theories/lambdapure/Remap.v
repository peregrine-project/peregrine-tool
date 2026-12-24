(** * The remapped constants of [lean-ir]

    A constant remapped to a Lean function [F] is a call of [F] in the λpure
    program, and its result is used at the type of the constant. The two types
    must then have the same constructors in the same order, and nothing in λ□
    says so. When they do not, the program computes a wrong value: [true] is
    the first constructor of Rocq's [bool] and the second of Lean's [Bool], so
    a Rocq comparison remapped to [Nat.decLt] exchanges the branches. The same
    holds for [comparison] ([Eq], [Lt], [Gt]) and Lean's [Ordering] ([lt],
    [eq], [gt]), for [sumbool] ([left] is the yes) and [Decidable], and for
    [nat], [positive], [N] and [Z], which are data types of the program and
    not Lean's numbers.

    [check_remaps] refuses a remapping that can have this fault, unless a
    custom attribute of the constant declares how the two types agree:

    - [lean_order]: the type of the constant has the representation of the
      result type of [F]: for an enumeration of Lean, as many constructors in
      Lean's order, all without arguments (a proof is an argument: CertiRocq
      numbers the constructors without arguments separately, so that one with a
      proof changes the order);
    - [lean_result I C0 C1 ...]: the result type of [F] is an enumeration and
      its [i]-th constructor is [Ci] of the inductive [I] of the program, whose
      arguments, if it has some, are proofs. The call is then to the
      declaration [OfANF.ret_wrapper], which converts.

    These are about the result. That the arguments and the numbers agree is
    known only for the operations of primitive integers in [exact_op]. For
    another constant it is assumed, with a warning, unless it is stated:

    - [lean_numbers]: on the arguments that the program passes, the constant
      computes what [F] does: its numbers are primitive integers, its other
      arguments are represented as Lean's, and no result wraps around. On a
      function that does not return [Bool], [lean_order] states this too.

    [OfANFTriv.prims_agreeT] has a case for the converted operations, so the
    theorem covers them. *)

From Stdlib Require Import List NArith Bool.
From MetaRocq.Utils Require Import bytestring MRString.
From MetaRocq.Common Require Import BasicAst Kernames.
From CertiRocq.Common Require Import AstCommon Pipeline_utils.
From CertiRocq.LambdaANF Require Import term toplevel.
From Peregrine.lambdapure Require Import Syntax Eval OfANF.

Import ListNotations.
Local Open Scope bs_scope.

(** ** Declarations *)

Inductive declaration : Set :=
| LeanOrder
| LeanResult (ind : string) (ctors : list string)
| LeanNumbers.

Definition is_space (b : Byte.byte) : bool := Byte.eqb b "032"%byte.

(** The words of a string, separated by spaces. *)
Fixpoint words (l : list Byte.byte) (cur : list Byte.byte) : list string :=
  let push ws := match cur with [] => ws | _ => String.parse (rev cur) :: ws end in
  match l with
  | [] => push []
  | b :: l => if is_space b then push (words l []) else words l (b :: cur)
  end.

(** [None]: an attribute that is not about [lean-ir]. *)
Definition parse_declaration (s : string) : option (string + declaration) :=
  match words (String.print s) [] with
  | [k] => if k =? "lean_order" then Some (inr LeanOrder)
           else if k =? "lean_numbers" then Some (inr LeanNumbers)
           else if k =? "lean_result" then Some (inl "lean_result needs an inductive and its constructors")
           else None
  | k :: ind :: cs =>
    if k =? "lean_result" then
      match cs with
      | [] => Some (inl "lean_result needs the constructors of the inductive")
      | _ => Some (inr (LeanResult ind cs))
      end
    else if (k =? "lean_order") || (k =? "lean_numbers") then Some (inl (k ++ " has no arguments"))
    else None
  | [] => None
  end.

(** The attribute [lean_numbers] of a constant. *)
Definition numbers_declared (attrs : list (kername * string)) (kn : kername) : bool :=
  existsb (fun '(kn', s) => eq_kername kn kn' &&
                            match parse_declaration s with Some (inr LeanNumbers) => true | _ => false end) attrs.

(** The declaration of the result of a constant; two are refused. *)
Fixpoint declaration_of (attrs : list (kername * string)) (kn : kername) : string + option declaration :=
  match attrs with
  | [] => inr None
  | (kn', s) :: attrs =>
    if eq_kername kn kn' then
      match parse_declaration s, declaration_of attrs kn with
      | None, r => r
      | Some (inl e), _ => inl e
      | Some (inr LeanNumbers), r => r
      | Some (inr d), inr None => inr (Some d)
      | Some (inr _), inr (Some _) => inl "two declarations"
      | Some (inr _), inl e => inl e
      end
    else declaration_of attrs kn
  end.

(** ** What is known of a Lean function *)

Definition last_component (s : string) : string :=
  String.parse (rev ((fix go (l : list Byte.byte) : list Byte.byte :=
    match l with
    | [] => []
    | b :: l => if Byte.eqb b "046"%byte then [] else b :: go l
    end) (rev (String.print s)))).

Definition one_of (l : list string) (s : string) : bool := existsb (String.eqb s) l.

(** The result of a builtin of [Eval.v]. *)
Inductive result_kind : Set :=
| RBool      (* Lean's [Bool] or [Decidable]: [0] or [1] *)
| RNumber    (* [Nat], a fixed-width integer, [Char]: a number *)
| ROther.    (* [Int], [Array], [List], the argument of [Quot.mk] *)

Definition bool_ops := ["beq"; "decEq"; "ble"; "decLe"; "blt"; "decLt"].

Definition result_kind_of (f : string) : result_kind :=
  if one_of bool_ops (last_component f) then RBool
  else match arrayPrimsI f with
       | Some _ => if f =? "Array.size" then RNumber else ROther
       | None =>
         match miscPrimsI f with
         | Some _ => ROther
         | None =>
           match intPrims f with
           | Some _ => if one_of ["Int.natAbs"; "Int.toNat"] f then RNumber else ROther
           | None => RNumber
           end
         end
       end.

(** Whether the constructor [c] of the program cannot be an argument of the
    builtin [f]: any constructor for the functions on numbers and strings, one
    that is not of Lean's [Int] for the functions on [Int]. *)
Definition bad_arg (f c : string) : bool :=
  match natPrims f, uintPrims f with
  | None, None =>
    if one_of ["String.decEq"; "Int.ofNat"; "Int.negSucc"] f then true
    else match intPrims f with Some _ => negb (one_of ["Int.ofNat"; "Int.negSucc"] c) | None => false end
  | _, _ => true
  end.

(** ** Use of a number as a constructor

    Without types, a number is recognised only where it is made: the result of
    a remapped constant that is examined or projected, and a constructor of the
    program given to a function on numbers. *)

Definition const_name (info : primitive) : string := string_of_kername (Pipeline_utils.prim_name info).

Definition use_error (info : primitive) (what : string) : string :=
  "lean-ir: the constant " ++ const_name info ++ " is remapped to Lean's " ++ prim_target info ++ ", " ++ what
  ++ ". The program represents this type by its constructors, Lean by a number, so the result would be wrong. "
  ++ "Remap only constants on primitive integers to functions on numbers.".

Definition order_error (info : primitive) : string :=
  "lean-ir: the constant " ++ const_name info ++ " is remapped to Lean's " ++ prim_target info
  ++ " and has the custom attribute lean_order, but a constructor of its result type has an argument (it can be a proof), "
  ++ "so that its constructors do not have the representation of Lean's Bool. Declare them with lean_result.".

(** [penv]: the primitives with the targets of the attribute file; [final]:
    with those that the program calls, converted by [lean_result]. *)
Section Uses.
Variable penv : prim_env.
Variable final : prim_env.
Variable cenv : ctor_env.

(** The primitive [p] returns Lean's [Bool], not converted. *)
Definition plain_bool (p : prim) : bool :=
  match M.get p final with
  | Some info => match impurePrims (prim_target info), result_kind_of (prim_target info) with
                 | Some _, RBool => true
                 | _, _ => false
                 end
  | None => false
  end.

Definition has_args (c : ctor_tag) : bool :=
  match M.get c cenv with Some i => negb (N.eqb (ctor_arity i) 0) | None => false end.

Definition orElse' {A} (o p : option A) : option A := match o with Some _ => o | None => p end.

(** The error of a match on [x] with the constructors [cs]. [nums]: the results
    of the remapped constants, with [true] for a [Bool] and [false] for a
    number. *)
Definition match_error (nums : M.t (primitive * bool)) (x : var) (cs : list ctor_tag) : option string :=
  if existsb (is_dec cenv) cs then None
  else match M.get x nums, cs with
       | Some (info, true), _ => if existsb has_args cs then Some (order_error info) else None
       | Some (info, false), _ :: _ => Some (use_error info "and its result is examined by a match")
       | _, _ => None
       end.

(** [objs]: the variables bound to a constructor, with its name. *)
Fixpoint misuse (nums : M.t (primitive * bool)) (objs : M.t string) (e : exp) : option string :=
  match e with
  | Econstr x c _ k =>
    misuse nums (match M.get c cenv with
                 | Some i => if is_dec cenv c then objs else M.set x (string_of_name (ctor_name i)) objs
                 | None => objs
                 end) k
  | Ecase x alts =>
    orElse' (match_error nums x (map fst alts))
      ((fix go (l : list (ctor_tag * exp)) := match l with [] => None | (_, k) :: l => orElse' (misuse nums objs k) (go l) end) alts)
  | Eproj _ c _ y k => orElse' (match_error nums y [c]) (misuse nums objs k)
  | Eletapp _ _ _ _ k => misuse nums objs k
  | Efun fds k => orElse' (misuse_fds nums objs fds) (misuse nums objs k)
  | Eprim_val _ _ k => misuse nums objs k
  | Eprim x p ys k =>
    match M.get p penv with
    | Some info =>
      let f := prim_target info in
      if existsb (fun y => match M.get y objs with Some c => bad_arg f c | None => false end) ys
      then Some (use_error info "and one of its arguments is a constructor")
      else
        let nums := match impurePrims f, result_kind_of f with
                    | Some _, RNumber => M.set x (info, false) nums
                    | _, _ => if plain_bool p then M.set x (info, true) nums else nums
                    end in
        misuse nums objs k
    | None => misuse nums objs k
    end
  | Eapp _ _ _ | Ehalt _ => None
  end
with misuse_fds (nums : M.t (primitive * bool)) (objs : M.t string) (fds : fundefs) : option string :=
  match fds with
  | Fnil => None
  | Fcons _ _ _ e fds => orElse' (misuse nums objs e) (misuse_fds nums objs fds)
  end.

(** The primitive operations of a term. *)
Fixpoint used_prims (e : exp) (s : M.t unit) : M.t unit :=
  match e with
  | Econstr _ _ _ k | Eproj _ _ _ _ k | Eletapp _ _ _ _ k | Eprim_val _ _ k => used_prims k s
  | Ecase _ alts =>
    (fix go (l : list (ctor_tag * exp)) (s : M.t unit) := match l with [] => s | (_, k) :: l => go l (used_prims k s) end) alts s
  | Efun fds k => used_prims k (used_prims_fds fds s)
  | Eprim _ p _ k => used_prims k (M.set p tt s)
  | Eapp _ _ _ | Ehalt _ => s
  end
with used_prims_fds (fds : fundefs) (s : M.t unit) : M.t unit :=
  match fds with
  | Fnil => s
  | Fcons _ _ _ e fds => used_prims_fds fds (used_prims e s)
  end.

(** ** The check *)

(** The tag of the constructor [c] of the inductive [ind]. *)
Definition find_ctor_tag (ind c : string) : string + ctor_tag :=
  match List.filter (fun '(_, i) => String.eqb (string_of_name (ctor_ind_name i)) ind &&
                                    String.eqb (string_of_name (ctor_name i)) c) (M.elements cenv) with
  | [(t, _)] => inr t
  | [] => inl ("the program does not use a constructor " ++ c ++ " of an inductive " ++ ind
               ++ " (if it uses no constructor of the result type, lean_order is right)")
  | _ => inl ("the program has several constructors " ++ c ++ " of inductives " ++ ind)
  end.

Fixpoint nodup_tags (l : list ctor_tag) : bool :=
  match l with [] => true | t :: l => negb (existsb (Pos.eqb t) l) && nodup_tags l end.

(** The new target of a constant, and whether it is assumed that the constant
    computes what the target does on the arguments of the program, or the
    target is one that the theorem does not cover. *)
Inductive verdict : Set :=
| Covered (target : string)
| Assumed (target : string)
| Uncovered (target : string).  (* not a builtin of Eval.v *)

(** The operations of Rocq's primitive integers. *)
Definition is_prim_int (kn : kername) : bool :=
  match fst kn with MPfile (m :: _) => m =? "PrimInt63" | _ => false end.

(** The operations of primitive integers that agree with a Lean function on
    all arguments (lemmas [of_Z_eqb] and so on of [Builtins.v]), up to the
    order of [Bool]. [add], [sub], [mul] and [lsl] are computed modulo [2^63]
    in Rocq, and not in Lean, neither on [Nat] nor on [UInt64]. *)
Definition exact_ops : list (string * list string) :=
  [("eqb", ["Nat.decEq"; "Nat.beq"; "UInt64.decEq"; "UInt64.beq"; "USize.decEq"; "USize.beq"]);
   ("ltb", ["Nat.decLt"; "Nat.blt"; "UInt64.decLt"; "UInt64.blt"; "USize.decLt"; "USize.blt"]);
   ("leb", ["Nat.decLe"; "Nat.ble"; "UInt64.decLe"; "UInt64.ble"; "USize.decLe"; "USize.ble"]);
   ("div", ["Nat.div"]); ("mod", ["Nat.mod"]); ("land", ["Nat.land"]); ("lor", ["Nat.lor"]);
   ("lxor", ["Nat.xor"]); ("lsr", ["Nat.shiftRight"])].

Definition exact_op (kn : kername) (f : string) : bool :=
  is_prim_int kn && existsb (fun '(o, fs) => String.eqb o (snd kn) && one_of fs f) exact_ops.

Definition starts_with (p s : string) : bool :=
  match strip (String.print p) (String.print s) with Some _ => true | None => false end.

Definition has_trivial_decidable : bool :=
  existsb (fun '(c, i) => String.eqb (string_of_name (ctor_name i)) "Decidable.intro" && is_dec cenv c) (M.elements cenv).

Definition convert (ar : nat) (f ind : string) (cs : list string) : string + string :=
  match mapM (find_ctor_tag ind) cs with
  | inl e => inl e
  | inr tags =>
    if negb (nodup_tags tags) then inl "lean_result names a constructor twice"
    else
      let t := ret_target ar tags f in
      (* the printed target must be read back as it was meant *)
      match ret_inner t with
      | Some (ar', tags', f') =>
        if Nat.eqb ar ar' && String.eqb f f' && forallb (fun '(a, b) => Pos.eqb a b) (combine tags tags')
           && Nat.eqb (length tags) (length tags')
        then inr t else inl ("cannot name the conversion of " ++ f)
      | None => inl ("cannot name the conversion of " ++ f)
      end
  end.

Definition undeclared (f what : string) : string :=
  "is remapped to Lean's " ++ f ++ ", " ++ what
  ++ ". Declare the result type with a custom attribute of the constant in the attribute file: "
  ++ """lean_result I C0 C1 ..."" converts the result, where Ci is the constructor of the inductive I "
  ++ "that corresponds to the i-th constructor of Lean's type (for Rocq's bool: ""lean_result bool false true""); "
  ++ """lean_order"" states that the type already has Lean's constructors in Lean's order, all without arguments".

(** [numbers]: the constant has the attribute [lean_numbers]. *)
Definition check_remap (info : primitive) (d : option declaration) (numbers : bool) : string + verdict :=
  let f := prim_target info in
  let ar := prim_arity info in
  let known t := if numbers || exact_op (Pipeline_utils.prim_name info) f then Covered t else Assumed t in
  if f =? "PG.quot_id" then
    match d with
    | Some _ => inl "is remapped to PG.quot_id, whose result needs no custom attribute"
    | None => if Nat.eqb ar 3 then inr (Covered f) else inl "is remapped to PG.quot_id, which has 3 arguments"
    end
  else
    match dec_inner f with
    | Some g =>
      if has_trivial_decidable then
        inl ("is remapped to " ++ f ++ ", which builds the structure Decidable.intro, but the program represents this "
             ++ "structure by its Bool. Use the target " ++ g ++ " with the attribute ""lean_order""")
      else if negb (Nat.eqb ar 2) then inl ("is remapped to " ++ f ++ ", which has 2 arguments")
      else
        match d, impurePrims g with
        | Some LeanOrder, _ => inr (Uncovered f)
        | _, _ => inl (undeclared f "which returns Lean's Bool in the structure Decidable.intro")
        end
    | None =>
      if starts_with "PG." f then inl ("is remapped to " ++ f ++ ", a name reserved for the declarations of the program")
      else
        match impurePrims f with
        | Some (arf, _) =>
          if negb (Nat.eqb ar arf) then
            inl ("is remapped with " ++ string_of_nat ar ++ " arguments to Lean's " ++ f ++ ", which has " ++ string_of_nat arf)
          else
            match result_kind_of f, d with
            | RBool, None =>
              inl (undeclared f "which returns Lean's Bool. The constructors of Bool are false, true in this order; in another order the branches of a match are exchanged")
            | RBool, Some LeanNumbers => inl "has no declaration of its result" (* [declaration_of] does not return it *)
            | RBool, Some LeanOrder => inr (known f)
            | RBool, Some (LeanResult ind cs) =>
              if Nat.eqb (length cs) 2 then
                match convert ar f ind cs with inl e => inl e | inr t => inr (known t) end
              else inl "lean_result must name two constructors for Lean's Bool, those for false and true"
            | _, Some (LeanResult _ _) => inl ("has the attribute lean_result, but the result of Lean's " ++ f ++ " is not an enumeration")
            | _, Some LeanOrder => inr (Covered f)
            | _, _ => inr (known f)
            end
        | None =>
          match d with
          | None | Some LeanNumbers => inl (undeclared f "whose result type peregrine does not know")
          | Some LeanOrder => inr (Uncovered f)
          | Some (LeanResult ind cs) =>
            match convert ar f ind cs with inl e => inl e | inr t => inr (Uncovered t) end
          end
        end
    end.

Definition set_target (info : primitive) (t : string) : primitive :=
  {| Pipeline_utils.prim_name := Pipeline_utils.prim_name info; prim_target := t;
     prim_arity := prim_arity info; prim_alloc := prim_alloc info |}.

(** The primitive environment with the converted targets, the constants whose
    type is assumed, and those whose target the theorem does not cover. Only
    the constants that the term uses are checked, and only they remain. *)
Fixpoint check_all (attrs : list (kername * string)) (used : M.t unit) (l : list (prim * primitive))
  : string + (prim_env * list string * list string) :=
  match l with
  | [] => inr (M.empty _, [], [])
  | (p, info) :: l =>
    match M.get p used with
    | None => check_all attrs used l
    | Some _ =>
      let here e := "lean-ir: the constant " ++ const_name info ++ " " ++ e ++ "." in
      match declaration_of attrs (Pipeline_utils.prim_name info) with
      | inl e => inl (here ("has a wrong custom attribute: " ++ e))
      | inr d =>
        match check_remap info d (numbers_declared attrs (Pipeline_utils.prim_name info)) with
        | inl e => inl (here e)
        | inr v =>
          match check_all attrs used l with
          | inl e => inl e
          | inr (penv, assumed, uncovered) =>
            inr match v with
                | Covered t => (M.set p (set_target info t) penv, assumed, uncovered)
                | Assumed t => (M.set p (set_target info t) penv, const_name info :: assumed, uncovered)
                | Uncovered t => (M.set p (set_target info t) penv, assumed, const_name info :: uncovered)
                end
          end
        end
      end
    end
  end.

End Uses.

Definition check_remaps (attrs : list (kername * string)) (penv : prim_env) (cenv : ctor_env) (e : exp)
  : string + (prim_env * list string * list string) :=
  match check_all cenv attrs (used_prims e (M.empty _)) (M.elements penv) with
  | inl err => inl err
  | inr (final, assumed, uncovered) =>
    match misuse penv final cenv (M.empty _) (M.empty _) e with
    | Some err => inl err
    | None => inr (final, assumed, uncovered)
    end
  end.

(** ** Tests *)

(** Every builtin that returns [Bool] is recognised by its name, on the
    builtins of the base types, and no other returns only [0] and [1]. *)
Definition uint_ops :=
  ["add"; "sub"; "mul"; "div"; "mod"; "land"; "lor"; "xor"; "shiftLeft"; "shiftRight"; "complement"; "neg"; "log2";
   "ofNat"; "toNat"; "toUInt8"; "toUInt16"; "toUInt32"; "toUInt64"; "toUSize";
   "decEq"; "beq"; "decLt"; "blt"; "decLe"; "ble"].
Definition nat_ops :=
  ["add"; "sub"; "mul"; "div"; "mod"; "pow"; "gcd"; "land"; "lor"; "xor"; "shiftLeft"; "shiftRight"; "pred"; "log2";
   "beq"; "decEq"; "ble"; "decLe"; "blt"; "decLt"].
Definition number_builtins : list string :=
  map (fun s => "Nat." ++ s) nat_ops ++ flat_map (fun ty => map (fun s => fst ty ++ "." ++ s) uint_ops) uintTypes.

(** The results on arguments among 0, 1, 2, 5, 64 and 200, where defined. *)
Definition samples : list N := [0; 1; 2; 5; 64; 200]%N.
Definition sample_results (f : string) : list N :=
  match impurePrims f with
  | Some (ar, g) =>
    flat_map (fun vs => match g vs with Some (INum n) => [n] | _ => [] end)
      (match ar with
       | 1 => map (fun a => [INum a]) samples
       | _ => flat_map (fun a => map (fun b => [INum a; INum b]) samples) samples
       end)
  | None => []
  end.

Example bool_builtins_recognised :
  forallb (fun f => match sample_results f with
                    | [] => false
                    | rs => Bool.eqb (forallb (fun n => N.leb n 1) rs)
                                     match result_kind_of f with RBool => true | _ => false end
                    end) number_builtins = true.
Proof. vm_compute. reflexivity. Qed.

Example ret_target_read :
  ret_inner (ret_target 2 [12; 7]%positive "Nat.decLt") = Some (2, [12; 7]%positive, "Nat.decLt").
Proof. vm_compute. reflexivity. Qed.

Example ret_target_read_other : ret_inner "PG.retry" = None /\ ret_inner "PG.ret2.F" = Some (2, [], "F").
Proof. split; vm_compute; reflexivity. Qed.

Example parse_declarations :
  map parse_declaration ["lean_order"; "lean_result bool false true"; "#[derive(Clone)]"; "lean_result bool"; "lean_numbers"] =
  [Some (inr LeanOrder); Some (inr (LeanResult "bool" ["false"; "true"])); None;
   Some (inl "lean_result needs the constructors of the inductive"); Some (inr LeanNumbers)].
Proof. vm_compute. reflexivity. Qed.

(** Cases on small terms: the constant [k] with the target [t] and two
    arguments, called on two free variables ([call]) or on two constructors
    with the tag 4 ([on_ctor]). The constructor environment gives its
    constructors the tags 2, 3, ... The outcomes: [1], an error; [2], accepted
    with a warning; [3], accepted without. *)
Section Cases.
  Definition user_const : kername := (MPfile ["Prog"], "f").
  Definition prim_const (s : string) : kername := (MPfile ["PrimInt63"; "Int63"], s).
  Definition ctor (nm ind : string) (it : positive) (ar ord : N) : ctor_ty_info :=
    {| ctor_name := nNamed nm; ctor_ind_name := nNamed ind; ctor_ind_tag := it; ctor_arity := ar; ctor_ordinal := ord |}.
  Definition env_of (l : list ctor_ty_info) : ctor_env :=
    snd (fold_left (fun '(t, m) i => (Pos.succ t, M.set t i m)) l (2%positive, M.empty _)).

  Definition outcome (k : kername) (t : string) (attrs : list string) (cenv : list ctor_ty_info) (e : exp) : nat :=
    match check_remaps (map (fun a => (k, a)) attrs) (M.set 1%positive (Pipeline_utils.mk_primitive k t 2 false) (M.empty _))
                       (env_of cenv) e with
    | inl _ => 1
    | inr (_, [], []) => 3
    | inr _ => 2
    end.

  Local Open Scope positive_scope.
  Definition call_then (k : exp) : exp := Eprim 23 1 [21; 22] k.
  Definition call : exp := call_then (Ehalt 23).
  Definition on_ctor : exp := Econstr 21 4 [] (Econstr 22 4 [] call).
  Definition matched : exp := call_then (Ecase 23 [(2, Ehalt 23); (3, Ehalt 23)]).
  Definition rbool := [ctor "true" "bool" 2 0 0; ctor "false" "bool" 2 0 1].
  Definition res := "lean_result bool false true".
  Local Close Scope positive_scope.

  (** Operations that wrap around, and one that returns no number. *)
  Example wrapping_ops :
    map (fun '(o, t) => outcome (prim_const o) t [] rbool call)
        [("add", "Nat.add"); ("sub", "Nat.sub"); ("mul", "Nat.mul"); ("lsl", "Nat.shiftLeft"); ("add", "UInt64.add");
         ("addc", "Nat.add"); ("land", "Nat.land"); ("mod", "Nat.mod")] = [2; 2; 2; 2; 2; 2; 3; 3]
    /\ outcome (prim_const "add") "Nat.add" ["lean_numbers"] rbool call = 3
    /\ outcome (prim_const "ltb") "Nat.decLt" [res] rbool call = 3.
  Proof. vm_compute. auto. Qed.

  (** [lean_order] on a type whose constructors have a proof: [No] has an
      argument, so that CertiRocq numbers [Yes] first. *)
  Example order_with_proofs :
    map (fun '(n, y, a) => outcome user_const "Nat.decLt" [a; "lean_numbers"]
                             [ctor "No" "dec" 2 n 0; ctor "Yes" "dec" 2 y 0] matched)
        [(1%N, 0%N, "lean_order"); (0%N, 1%N, "lean_order"); (1%N, 1%N, "lean_order"); (0%N, 0%N, "lean_order");
         (1%N, 0%N, "lean_result dec No Yes")] = [1; 1; 1; 3; 3].
  Proof. vm_compute. reflexivity. Qed.

  (** The declaration of the result says nothing of the arguments. *)
  Example arguments_assumed :
    outcome user_const "Nat.decLt" [res] rbool call = 2
    /\ outcome user_const "Nat.decLt" [res; "lean_numbers"] rbool call = 3
    /\ map (fun t => outcome user_const t [res] (rbool ++ [ctor "Z0" "Z" 3 0 0; ctor "Int.ofNat" "Int" 4 0 0]) on_ctor)
         ["Nat.decLt"; "Int.decLt"; "String.decEq"] = [1; 1; 1]
    /\ outcome user_const "Int.decLt" [res] (rbool ++ [ctor "Int.ofNat" "Int" 4 0 0]) on_ctor = 2.
  Proof. vm_compute. auto. Qed.
End Cases.
