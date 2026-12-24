(* The sources of the programs IntPrim, CompareInt, Decide, UnaryNat, UnaryMatch
   and UnaryHidden, with constants remapped to Lean functions on numbers. To
   regenerate them, from the root of the repository after building the plugin:

     rocq compile -Q plugin/theories Peregrine.Plugin -I plugin/src test/lambdapure/lean-ir/LeanRemap.v *)
From Peregrine.Plugin Require Import Loader.
From Corelib Require Import PrimInt63.

(* A comparison that is branched on, and comparisons stored in objects and
   passed to a closure. *)
Module IntPrim.
  Fixpoint sum (fuel : nat) (i acc : int) : int :=
    match fuel with
    | O => acc
    | S fuel => if PrimInt63.ltb i 10 then sum fuel (PrimInt63.add i 1) (PrimInt63.add acc (PrimInt63.mul i i)) else acc
    end.

  Fixpoint flags (l : list int) : list bool :=
    match l with
    | nil => nil
    | cons x l => cons (PrimInt63.eqb x 3) (flags l)
    end.

  Definition opaque_not (f : bool -> bool) (x y : int) : bool := f (PrimInt63.leb x y).

  Fixpoint count (l : list bool) : int :=
    match l with
    | nil => 0%int63
    | cons true l => PrimInt63.add 1 (count l)
    | cons false l => count l
    end.

  (* 0 + 1 + 4 + ... + 81 = 285; two 3s: 1000 * 2; negb (5 <= 4) = true: 1 more *)
  Definition main : int :=
    let l := cons 3%int63 (cons 4%int63 (cons 3%int63 nil)) in
    PrimInt63.add (sum 20 0 0)
      (PrimInt63.add (PrimInt63.mul 1000 (count (flags l)))
         (count (cons (opaque_not negb 5 4) nil))).
End IntPrim.

(* A result of type comparison, whose constructors are Eq, Lt, Gt. *)
Module CompareInt.
  Axiom lt_or_gt : int -> int -> comparison.   (* Lt or Gt *)
  Fixpoint code (l : list comparison) : int :=
    match l with
    | nil => 0%int63
    | cons c l => PrimInt63.add (PrimInt63.mul 10 (code l)) match c with Eq => 1 | Lt => 2 | Gt => 3 end
    end.
  (* [Lt; Gt]: 2 + 10 * 3 *)
  Definition main : int := code (cons (lt_or_gt 1 5) (cons (lt_or_gt 5 1) nil)).
End CompareInt.

(* A result of type sumbool: left is the yes, and the constructors have a
   proof as an erased field. *)
Module Decide.
  Axiom lt_dec : forall x y : int, {PrimInt63.ltb x y = true} + {PrimInt63.ltb x y = false}.
  Definition swap (A B : Prop) (d : {A} + {B}) : {B} + {A} :=
    match d with left a => right a | right b => left b end.
  Definition num (A B : Prop) (d : {A} + {B}) : int := if d then 1%int63 else 2%int63.
  (* 1 + 10 * 2 + 100 * 2 *)
  Definition main : int :=
    PrimInt63.add (num _ _ (lt_dec 1 5))
      (PrimInt63.add (PrimInt63.mul 10 (num _ _ (lt_dec 5 1)))
         (PrimInt63.mul 100 (num _ _ (swap _ _ (lt_dec 1 5))))).
End Decide.

(* Rocq's unary nat is not Lean's Nat. *)
Module UnaryNat.
  Definition main : nat := match Nat.sub 5 2 with O => 0 | S n => n end.
  Definition pred_sub (x y : nat) : nat := match Nat.sub x y with O => 0 | S n => n end.
End UnaryNat.

(* The same with a function between the operation and the match. *)
Module UnaryHidden.
  Fixpoint last (l : list nat) : nat := match l with nil => 0 | cons x nil => x | cons _ l => last l end.
  Definition main (l : list nat) : nat := match last (cons (Nat.sub (last l) (last l)) l) with O => 0 | S n => n end.
End UnaryHidden.

Peregrine Extract "test/lambdapure/lean-ir/IntPrim.ast" IntPrim.main.
Peregrine Extract "test/lambdapure/lean-ir/CompareInt.ast" CompareInt.main.
Peregrine Extract "test/lambdapure/lean-ir/Decide.ast" Decide.main.
Peregrine Extract "test/lambdapure/lean-ir/UnaryNat.ast" UnaryNat.main.
Peregrine Extract "test/lambdapure/lean-ir/UnaryMatch.ast" UnaryNat.pred_sub.
Peregrine Extract "test/lambdapure/lean-ir/UnaryHidden.ast" UnaryHidden.main.
