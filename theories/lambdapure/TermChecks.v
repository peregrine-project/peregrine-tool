(** * The computed conditions on a λANF term

    The boolean checks of the theorems on [OfANF.v] ([OfANFCheck.v],
    [OfANFNames.v]) and of the pipeline theorem ([AnfChecks.v]). This file has
    the definitions only and loads no proof of CertiRocq, so that the
    [lean-ir] backend can compute them; the lemmas are in the files named. *)

From Stdlib Require Import List NArith Bool.
From CertiRocq.LambdaANF Require Import term.
From Peregrine.lambdapure Require Import Syntax OfANF.

Import ListNotations.
Local Open Scope list_scope.

(** ** Distinct binders *)

Fixpoint bv_list (e : exp) : list var :=
  match e with
  | Econstr x _ _ e | Eproj x _ _ _ e | Eletapp x _ _ _ e | Eprim_val x _ e | Eprim x _ _ e =>
    x :: bv_list e
  | Ecase _ P => (fix go (P : list (ctor_tag * exp)) : list var :=
                    match P with [] => [] | (_, e) :: P => bv_list e ++ go P end) P
  | Efun B e => bv_fundefs B ++ bv_list e
  | Eapp _ _ _ | Ehalt _ => []
  end
with bv_fundefs (B : fundefs) : list var :=
  match B with
  | Fcons f _ xs e B => f :: xs ++ bv_list e ++ bv_fundefs B
  | Fnil => []
  end.

(** The elements of [l] are distinct and not in [seen]. *)
Fixpoint nodup_seen (seen : M.t unit) (l : list var) : bool :=
  match l with
  | [] => true
  | x :: l => match M.get x seen with Some _ => false | None => nodup_seen (M.set x tt seen) l end
  end.

Definition nodup_vars (l : list var) : bool := nodup_seen (M.empty _) l.

(** ** The parts of the term *)

(** The term of [of_anf]: the hoisted block and the main expression. *)
Definition top_fds (e : exp) : fundefs := match e with Efun fds _ => fds | _ => Fnil end.
Definition top_main (e : exp) : exp := match e with Efun _ e => e | e => e end.

Definition funs0 (B0 : fundefs) : M.t nat := funs_of B0 (M.empty _).

Fixpoint fnames (B : fundefs) : list var :=
  match B with Fnil => [] | Fcons f _ _ _ B => f :: fnames B end.

(** ** The constructor environment *)

Definition ncount (cenv : ctor_env) (ind : ind_tag) : N :=
  match M.get ind (nullary_counts cenv) with Some n => n | None => 0%N end.

Definition ord_pair_ok (a b : ctor_tag * ctor_ty_info) : bool :=
  let '(c1, i1) := a in let '(c2, i2) := b in
  negb (Pos.eqb (ctor_ind_tag i1) (ctor_ind_tag i2) &&
        Bool.eqb (N.eqb (ctor_arity i1) 0) (N.eqb (ctor_arity i2) 0) &&
        N.eqb (ctor_ordinal i1) (ctor_ordinal i2))
  || Pos.eqb c1 c2.

Definition ordinals_distinct_b (cenv : ctor_env) : bool :=
  let l := M.elements cenv in forallb (fun a => forallb (ord_pair_ok a) l) l.

Definition nullary_below_b (cenv : ctor_env) : bool :=
  forallb (fun '(c, i) => negb (N.eqb (ctor_arity i) 0) || N.ltb (ctor_ordinal i) (ncount cenv (ctor_ind_tag i)))
    (M.elements cenv).

(** ** The term *)

Definition ctor_wf_b (cenv : ctor_env) (c : ctor_tag) (n : nat) : bool :=
  match M.get c cenv with
  | Some i => N.eqb (ctor_arity i) (N.of_nat n)
  | None => Nat.eqb n 0
  end.

Fixpoint triv_ok_b (cenv : ctor_env) (e : exp) : bool :=
  match e with
  | Econstr _ c ys k => ctor_wf_b cenv c (length ys) && triv_ok_b cenv k
  | Ecase _ [(c, k)] => triv_ok_b cenv k
  | Ecase _ alts =>
    (fix go (l : list (ctor_tag * exp)) : bool :=
       match l with
       | [] => true
       | (c, k) :: l => negb (is_dec cenv c) && triv_ok_b cenv k && go l
       end) alts
  | Eproj _ c n _ k => (negb (is_dec cenv c) || N.eqb n 0) && triv_ok_b cenv k
  | Eletapp _ _ _ _ k => triv_ok_b cenv k
  | Efun fds k => triv_ok_b cenv k
  | Eprim_val _ _ k => triv_ok_b cenv k
  | Eprim _ _ _ k => triv_ok_b cenv k
  | Eapp _ _ _ | Ehalt _ => true
  end.

Definition pn_b (B0 : fundefs) (g : var) : bool :=
  match find_def g B0 with Some (_, xs, _) => negb (Nat.eqb (length xs) 0) | None => true end.

Fixpoint fds_check (cenv : ctor_env) (B0 B : fundefs) : bool :=
  match B with
  | Fnil => true
  | Fcons _ _ xs b B =>
    forallb (pn_b B0) (used_as_values (funs0 B0) b) && triv_ok_b cenv b && fds_check cenv B0 B
  end.

(** The hypotheses of [OfANFNames.of_anf_correct_checked2] on [cenv] and on
    the term (names of the block below [10^64], the bound of the printer of
    numbers). *)
Definition of_anf_check2 (cenv : ctor_env) (e : exp) : bool :=
  ordinals_distinct_b cenv && nullary_below_b cenv &&
  fds_check cenv (top_fds e) (top_fds e) && triv_ok_b cenv (top_main e) &&
  forallb (pn_b (top_fds e)) (used_as_values (funs0 (top_fds e)) (top_main e)) &&
  forallb (fun f => N.ltb (Npos f) (10 ^ 64)) (fnames (top_fds e)).

(** With the condition on the binders: all computed hypotheses
    ([OfANFNames.of_anf_correct_checked3]). *)
Definition of_anf_checks (cenv : ctor_env) (e : exp) : bool :=
  nodup_vars (bv_list e) && of_anf_check2 cenv e.
