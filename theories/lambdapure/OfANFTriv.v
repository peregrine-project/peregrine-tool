(** * Correctness of [of_anf] with the trivial structures

    The general form of [OfANFCorrect.v]: [of_exp] translates the
    constructors [Decidable.intro], [Subtype.mk], [Fin.mk], [Vector.mk]
    ([is_dec], arity 2) as Lean represents them, by their first field. An
    [Econstr x C [b; p]] binds nothing and renames [x] to [b], the
    projection of field 0 renames, a [case] with the one alternative [C] is
    that alternative. The relation [WT] relates [Vconstr C [a; p]] to the
    λpure value of [a] ([WT_triv]), and only so (the other rules require a
    tag that is not trivial); the environment relation reads a variable [x]
    at [Npos (rn ren x)].

    The renaming needs that a name of the renaming is not bound again
    below: the simulation carries [unique_bindings] of the term and the
    disjointness of the λANF environment from its bound variables. A
    projection of field 1 (the erased proof) and a [case] with a trivial
    constructor among several alternatives are excluded ([triv_ok]). *)

From Stdlib Require Import List NArith ZArith Bool Lia.
From MetaRocq.Utils Require Import bytestring.
From CertiRocq.Common Require Import AstCommon Pipeline_utils.
From CertiRocq.LambdaANF Require Import Ensembles_util term eval identifiers map_util List_util term_util toplevel.
From Peregrine.lambdapure Require Import Syntax Eval OfANF OfANFFacts OfANFCorrect.

Import ListNotations.
Local Open Scope list_scope.

Section Triv.
Variable penv : prim_env.
Variable cenv : ctor_env.
Variable B0 : fundefs.

Local Notation funs := (funs0 B0).
Local Notation dom := (name_in_fundefs B0).

(** The condition on the tags: constructor applications agree with [cenv]
    ([ctor_wf], hence a trivial constructor has two arguments); a trivial
    structure is projected only at field 0 and examined only by a [case]
    with its one alternative. *)
Fixpoint triv_ok (e : exp) : Prop :=
  match e with
  | Econstr _ c ys k => ctor_wf cenv c (length ys) /\ triv_ok k
  | Ecase _ [(c, k)] => triv_ok k
  | Ecase _ alts =>
    (fix go (l : list (ctor_tag * exp)) : Prop :=
       match l with
       | [] => True
       | (c, k) :: l => is_dec cenv c = false /\ triv_ok k /\ go l
       end) alts
  | Eproj _ c n _ k => (is_dec cenv c = true -> n = 0%N) /\ triv_ok k
  | Eletapp _ _ _ _ k => triv_ok k
  | Efun fds k => triv_ok k
  | Eprim_val _ _ k => triv_ok k
  | Eprim _ _ _ k => triv_ok k
  | Eapp _ _ _ | Ehalt _ => True
  end.

(** A function used as a value has a parameter (closure conversion adds the
    environment; dead-parameter elimination may empty the parameter list of
    a function that does not escape, which is then only called directly). *)
Definition params_nonempty (f : var) : Prop :=
  forall t xs e, find_def f B0 = Some (t, xs, e) -> xs <> [].

Inductive WT : val -> ival -> Prop :=
| WT_constr t vs ci ws sc :
    is_dec cenv t = false ->
    ci_cidx ci = ci_cidx (ci_of cenv t) -> Forall2 WT vs ws ->
    WT (Vconstr t vs) (ICtor ci ws sc)
| WT_enum t :
    is_dec cenv t = false ->
    WT (Vconstr t []) (INum (ci_cidx (ci_of cenv t)))
| WT_triv t a p w :
    is_dec cenv t = true -> WT a w -> WT (Vconstr t [a; p]) w
| WT_num p n :
    prim_value_N p = inr n -> WT (Vprim p) (INum n)
| WT_fun f :
    dom f -> params_nonempty f -> WT (Vfun (M.empty _) B0 f) (IPap (fun_name f) []).

(** The constructor [c] of the program with erased fields, as [ret_wrapper]
    returns it. *)
Definition enum_val (c : ctor_tag) (v : val) : Prop :=
  is_dec cenv c = false /\
  exists us, v = Vconstr c us /\ N.of_nat (length us) = ci_size (ci_of cenv c) /\
    Forall (fun u => exists b, u = Vconstr b [] /\ M.get b cenv = None) us.

(** What each primitive operation must satisfy, by the form of its target: a
    builtin, the identity of quotients, or a builtin [F] whose result [n], the
    index of a constructor of a Lean enumeration, is converted to the [n]-th
    constructor of the list in the target ([ret_inner]). *)
Definition prims_agreeT (pr : prims) : Prop :=
  forall p info f',
    M.get p penv = Some info -> M.get p pr = Some f' ->
    (exists ar g, impurePrims (prim_target info) = Some (ar, g) /\
      forall vs ws v, Forall2 WT vs ws -> f' vs = Some v ->
        ar = length ws /\ exists w, g ws = Some w /\ WT v w) \/
    (prim_target info = "PG.quot_id"%bs /\ forall vs v, f' vs = Some v -> exists a b, vs = [a; b; v]) \/
    (exists ar cs F g, ret_inner (prim_target info) = Some (ar, cs, F) /\ impurePrims F = Some (ar, g) /\
      forall vs ws v, Forall2 WT vs ws -> f' vs = Some v ->
        ar = length ws /\ exists n c, g ws = Some (INum (N.of_nat n)) /\ nth_error cs n = Some c /\ enum_val c v).

Definition RenvT (ren : M.t var) (S : list var) (rho : eval.env) (ρ : ienv) : Prop :=
  (forall f, dom f -> M.get f rho = Some (Vfun (M.empty _) B0 f)) /\
  (forall x v, ~ dom x -> M.get x rho = Some v ->
     exists w, ienv_find ρ (lp (rn ren x)) = Some w /\ WT v w) /\
  (forall f, List.In f S -> dom f /\ params_nonempty f /\ ienv_find ρ (lp f) = Some (IPap (fun_name f) [])) /\
  (forall f, dom f -> M.get f ren = None) /\
  (forall f w, dom f -> ienv_find ρ (lp f) = Some w -> w = IPap (fun_name f) []) /\
  (forall x y, M.get x ren = Some y -> M.get x rho <> None /\ M.get y rho <> None).

Definition fun_invT (P : iprog) (f : var) (xs : list var) (e : exp) : Prop :=
  (forall g, List.In g (used_as_values funs e) -> params_nonempty g) /\ NoDup xs /\
  (forall y, (List.In y xs \/ bound_var e y) -> ~ dom y) /\
  (forall y, List.In y xs -> ~ bound_var e y) /\
  unique_bindings e /\ triv_ok e /\
  exists c, of_exp penv cenv funs (M.empty _) e = inr c /\
    ip_decl P (fun_name f) = Some (Decl (fun_name f) (map (fun x => (lp x, tobj)) xs) TTObj
                                      (prologue funs e c)) /\
    ip_decl P (clo_name f) = Some (Decl (clo_name f) [] TObj
                                      (CLet 0 (BTy TObj) (VPap (fun_name f) []) (CRet 0))).

Definition global_invT (P : iprog) : Prop :=
  forall f t xs e, find_def f B0 = Some (t, xs, e) -> fun_invT P f xs e.

End Triv.

(** ** Lemmas *)

Lemma bind_params_relR (R : val -> ival -> Prop) xs vs ws r r' :
  NoDup xs -> set_lists xs vs r = Some r' -> Forall2 R vs ws ->
  forall x v, List.In x xs -> M.get x r' = Some v ->
  exists w, ienv_find (bind_params [] (map lp xs) ws) (lp x) = Some w /\ R v w.
Proof.
  unfold bind_params. rewrite app_nil_r.
  intros Hnd. revert vs ws r'. induction xs as [|x0 xs IH]; intros vs ws r' Hs HF x v Hin Hget;
    [destruct Hin |].
  destruct vs as [|v0 vs]; [discriminate |]. simpl in Hs.
  destruct (set_lists xs vs r) as [r1|] eqn:E1; [| discriminate]. inversion Hs; subst r'.
  inversion HF as [|? w0 ? ws' Hvw0 HF']; subst.
  inversion Hnd as [|? ? Hx0 Hnd']; subst.
  cbn [map combine rev]. rewrite ienv_find_app.
  rewrite M.gsspec in Hget. destruct (Coqlib.peq x x0) as [->|Hne].
  - inversion Hget; subst. rewrite ienv_find_notin.
    + cbn [ienv_find]. rewrite N.eqb_refl. exists w0. split; [reflexivity | exact Hvw0].
    + intros Hm. apply in_map_iff in Hm as [[a b] [Ha Hab]]. simpl in Ha.
      apply in_rev in Hab. apply in_combine_l in Hab. apply in_map_iff in Hab as [z [Hz Hzin]].
      subst. apply lp_inj in Hz. subst. contradiction.
  - destruct Hin as [-> | Hin]; [congruence |].
    destruct (IH Hnd' vs ws' r1 E1 HF' x v Hin Hget) as [w [Hw Hvw]].
    exists w. rewrite Hw. split; [reflexivity | exact Hvw].
Qed.

Lemma bind_params_notin xs ws y :
  ~ List.In y xs -> ienv_find (bind_params [] (map lp xs) ws) (lp y) = None.
Proof.
  intros Hn. unfold bind_params. rewrite app_nil_r. apply ienv_find_notin.
  intros Hm. apply in_map_iff in Hm as [[a b] [Ha Hab]]. simpl in Ha. subst a.
  apply in_rev, in_combine_l, in_map_iff in Hab as [z [Hz Hzin]].
  apply lp_inj in Hz. subst. contradiction.
Qed.

Lemma map_lp_rn ren ys : map lp_arg (map (rn ren) ys) = map (fun y => lp_arg (rn ren y)) ys.
Proof. induction ys; simpl; [reflexivity | now rewrite IHys]. Qed.

Lemma IPap_inj a b l l' : IPap a l = IPap b l' -> a = b.
Proof. intros H. injection H. intros _ E. exact E. Qed.

Lemma rn_none ren x : M.get x ren = None -> rn ren x = x.
Proof. unfold rn. intros ->. reflexivity. Qed.

(** ** The declaration that converts the result of an enumeration *)

Lemma ienv_find_combine_seq ws : forall k ρ i w,
  nth_error ws i = Some w ->
  ienv_find (rev (combine (map N.of_nat (seq k (length ws))) ws) ++ ρ) (N.of_nat (k + i)) = Some w.
Proof.
  induction ws as [|w0 ws IH]; intros k ρ i w Hi; [destruct i; discriminate |].
  cbn [length seq map combine rev]. rewrite <- app_assoc.
  destruct i as [|i].
  - simpl in Hi. inversion Hi; subst w0. rewrite Nat.add_0_r.
    rewrite ienv_find_app, ienv_find_notin; [simpl; now rewrite N.eqb_refl |].
    intros Hm. apply in_map_iff in Hm as [[a b] [Ha Hab]]. simpl in Ha. subst a.
    apply in_rev, in_combine_l, in_map_iff in Hab as [z [Hz Hzin]].
    apply Nat2N.inj in Hz. subst z. apply in_seq in Hzin. lia.
  - replace (k + S i) with (S k + i) by lia. apply IH. exact Hi.
Qed.

Lemma arg_vals_params ws : forall vs k ρ,
  (forall i w, nth_error vs i = Some w -> ienv_find ρ (N.of_nat (k + i)) = Some w) ->
  length vs = ws -> arg_vals ρ (map AVar (map N.of_nat (seq k ws))) = Ok vs.
Proof.
  induction ws as [|n IH]; intros vs k ρ H Hl; destruct vs as [|v vs]; try discriminate; [reflexivity |].
  cbn [seq map arg_vals arg_val].
  assert (H0 := H 0 v eq_refl). rewrite Nat.add_0_r in H0. rewrite H0. cbn [of_option res_bind].
  rewrite (IH vs (S k) ρ); [reflexivity | | simpl in Hl; lia].
  intros i w Hi. replace (S k + i) with (k + S i) by lia. apply H. exact Hi.
Qed.

Lemma ret_alts_fc cenv box res cs : forall i n c,
  nth_error cs n = Some c ->
  fc (i + N.of_nat n)%N (ret_alts cenv box res i cs) = Some (snd (ret_alt cenv box res 0 c)).
Proof.
  induction cs as [|c0 cs IH]; intros i n c Hn; [destruct n; discriminate |].
  cbn [ret_alts]. unfold ret_alt at 1. cbn [fc ci_cidx]. destruct n as [|n].
  - simpl in Hn. inversion Hn; subst c0. rewrite N.add_0_r, N.eqb_refl. reflexivity.
  - destruct (N.eqb_spec i (i + N.of_nat (S n))) as [E|_]; [lia |].
    replace (i + N.of_nat (S n))%N with (N.succ i + N.of_nat n)%N by lia. apply IH. exact Hn.
Qed.

Lemma arg_vals_repeat ρ x w n :
  ienv_find ρ x = Some w -> arg_vals ρ (repeat (AVar x) n) = Ok (repeat w n).
Proof. intros H. induction n as [|n IH]; [reflexivity |]. simpl. rewrite H. simpl. now rewrite IH. Qed.

Lemma evals_ret_wrapper cenv B0 P t ar cs F g ws n c v :
  ip_decl P t = Some (ret_wrapper cenv t ar cs F) ->
  prims_of P -> impurePrims F = Some (ar, g) -> ar = length ws ->
  g ws = Some (INum (N.of_nat n)) -> nth_error cs n = Some c -> enum_val cenv c v ->
  exists w, WT cenv B0 v w /\ evals (fun m => call_decl P m t ws) w.
Proof.
  intros Hd Hprims HF Har Hg Hn (Hdec & us & -> & Hlen & Hus).
  set (box := ICtor erased_ci [] []).
  exists (ICtor (ci_of cenv c) (repeat box (length us)) []). split.
  - constructor; [exact Hdec | reflexivity |].
    clear -Hus. induction Hus as [|u us (b & -> & Hb) Hus IH]; simpl; constructor; [| exact IH].
    constructor; [unfold is_dec; now rewrite Hb | unfold ci_of; now rewrite Hb | constructor].
  - destruct (Hprims _ _ HF) as [Hpd Hpp].
    unfold ret_wrapper in Hd. set (r := N.of_nat (S ar)) in *. set (bx := N.of_nat (S (S ar))) in *.
    set (rs := N.of_nat (S (S (S ar)))) in *.
    eapply evals_call_decl; [exact Hd | now rewrite !length_map, length_seq |].
    unfold param_vars. rewrite map_map, map_id.
    set (ρ := bind_params [] (map N.of_nat (seq 1 ar)) ws).
    eapply evals_CLet.
    { eapply evals_fap; [apply (arg_vals_params ar ws 1); [| now symmetry] |].
      - intros i w Hi. unfold ρ, bind_params. rewrite Har. now apply ienv_find_combine_seq.
      - eapply evals_call_prim; [exact Hpd | exact Hpp | exact Har | exact Hg]. }
    eapply evals_CLet; [apply (evals_ctor P _ erased_ci [] []); reflexivity |].
    eapply evals_CCases.
    { cbn [ienv_find]. destruct (N.eqb_spec r bx) as [E|_]; [unfold r, bx in E; lia |].
      rewrite N.eqb_refl. reflexivity. }
    { apply alt_for_tag_fc. exact (ret_alts_fc cenv bx rs cs 0 n c Hn). }
    cbn [ret_alt snd].
    eapply evals_CLet; [| apply evals_CRet; cbn [ienv_find]; now rewrite N.eqb_refl].
    replace (length us) with (N.to_nat (ci_size (ci_of cenv c))) by lia.
    apply evals_ctor; [apply arg_vals_repeat; cbn [ienv_find]; now rewrite N.eqb_refl |].
    rewrite repeat_length. lia.
Qed.

Lemma In_dedup_s s l : List.In s l -> List.In s (dedup_s l).
Proof.
  induction l as [|x l IH]; intros Hin; [destruct Hin |]. simpl.
  destruct (existsb (String.eqb x) (dedup_s l)) eqn:E.
  - destruct Hin as [-> | Hin]; [| exact (IH Hin)].
    apply existsb_exists in E as [y [Hy E]]. apply bs_eqb_true in E. now subst.
  - destruct Hin as [-> | Hin]; [now left | right; exact (IH Hin)].
Qed.

Lemma M_get_target penv p info :
  M.get p penv = Some info ->
  List.In (prim_target info) (dedup_s (map (fun '(_, pr) => prim_target pr) (M.elements penv))).
Proof.
  intros H. apply In_dedup_s, in_map_iff. exists (p, info). split; [reflexivity |].
  apply M.elements_correct, H.
Qed.

Lemma ret_wrapper_In penv cenv p info ar cs F :
  M.get p penv = Some info -> ret_inner (prim_target info) = Some (ar, cs, F) ->
  List.In (ret_wrapper cenv (prim_target info) ar cs F) (helpers penv cenv).
Proof.
  intros H Hr. right. apply in_flat_map. exists (prim_target info).
  split; [eapply M_get_target, H |]. unfold helper_of. rewrite Hr. now left.
Qed.

Lemma ret_inner_prim t g : ret_inner t = Some g -> impurePrims t = None.
Proof.
  unfold ret_inner. destruct t as [|a [|b t]]; [discriminate | |].
  - cbn -[Byte.eqb]. destruct (Byte.eqb "P"%byte a); discriminate.
  - cbn -[impurePrims Byte.eqb]. destruct (Byte.eqb "P"%byte a) eqn:Ea; [| discriminate].
    destruct (Byte.eqb "G"%byte b) eqn:Eb; [| discriminate].
    apply Byte.byte_dec_bl in Ea. apply Byte.byte_dec_bl in Eb. subst. intros _. apply impurePrims_PG.
Qed.

Section TrivSim.
Variable penv : prim_env.
Variable cenv : ctor_env.
Variable pr : prims.
Variable B0 : fundefs.
Variable P : iprog.

Hypothesis Hglob : global_invT penv cenv B0 P.
Hypothesis Hprims : prims_of P.
Hypothesis Hagree : prims_agreeT penv cenv B0 pr.
Hypothesis Hord : ordinals_distinct cenv.
Hypothesis Hnb : nullary_below cenv.
Hypothesis Hquot : ip_decl P "PG.quot_id"%bs = Some quot_id.
Hypothesis Hret : forall p info ar cs F,
  M.get p penv = Some info -> ret_inner (prim_target info) = Some (ar, cs, F) ->
  ip_decl P (prim_target info) = Some (ret_wrapper cenv (prim_target info) ar cs F).

Local Notation WT := (WT cenv B0).
Local Notation RenvT := (RenvT cenv B0).
Local Notation funs := (funs0 B0).
Local Notation dom := (name_in_fundefs B0).
Local Notation params_nonempty := (params_nonempty B0).
Local Notation of_exp := (of_exp penv cenv funs).
Local Notation fresh e := (forall y, bound_var e y -> ~ name_in_fundefs B0 y).

Lemma dom_dec f : {dom f} + {~ dom f}.
Proof.
  destruct (M.get f funs) eqn:E.
  - left. apply (funs_dom B0). congruence.
  - right. intros Hd. apply (funs_dom B0) in Hd. congruence.
Qed.

Lemma RenvT_incl ren S S' rho ρ : RenvT ren S rho ρ -> incl S' S -> RenvT ren S' rho ρ.
Proof.
  intros (Ha & Hb & Hc & Hd & He & Hg) Hi.
  split; [exact Ha | split; [exact Hb | split; [| split; [exact Hd | split; [exact He | exact Hg]]]]].
  intros f Hf. apply Hc, Hi, Hf.
Qed.

Lemma RenvT_set ren S rho ρ x v w :
  RenvT ren S rho ρ -> ~ dom x -> M.get x rho = None -> WT v w ->
  RenvT ren S (M.set x v rho) ((lp x, w) :: ρ).
Proof.
  intros (Ha & Hb & Hc & Hd & He & Hg) Hx Hxr Hvw. split; [| split; [| split; [| split; [| split]]]].
  - intros f Hf. rewrite M.gso by (intros ->; contradiction). apply Ha, Hf.
  - intros y u Hy Hget. rewrite M.gsspec in Hget. destruct (Coqlib.peq y x) as [->|Hne].
    + inversion Hget; subst. exists w.
      assert (Hr : M.get x ren = None).
      { destruct (M.get x ren) as [z|] eqn:E; [| reflexivity]. exfalso. apply (proj1 (Hg x z E)). exact Hxr. }
      rewrite rn_none by exact Hr. cbn [ienv_find]. rewrite N.eqb_refl. split; [reflexivity | exact Hvw].
    + destruct (Hb y u Hy Hget) as [w' [Hw' Hvw']]. exists w'. cbn [ienv_find].
      assert (Hneq : rn ren y <> x).
      { unfold rn. destruct (M.get y ren) as [z|] eqn:E.
        - intros ->. apply (proj2 (Hg y x E)). exact Hxr.
        - exact Hne. }
      destruct (N.eqb_spec (lp (rn ren y)) (lp x)) as [E|_]; [apply lp_inj in E; contradiction |].
      split; [exact Hw' | exact Hvw'].
  - intros f Hf. destruct (Hc f Hf) as [Hdf [Hpf Hfind]]. split; [exact Hdf | split; [exact Hpf |]]. cbn [ienv_find].
    destruct (N.eqb_spec (lp f) (lp x)) as [E|_]; [apply lp_inj in E; subst; contradiction | exact Hfind].
  - exact Hd.
  - intros f w' Hf Hfind. cbn [ienv_find] in Hfind.
    destruct (N.eqb_spec (lp f) (lp x)) as [E|_]; [apply lp_inj in E; subst; contradiction |].
    eapply He; eassumption.
  - intros a b Hab. destruct (Hg a b Hab) as [H1 H2].
    split; rewrite M.gsspec; destruct (Coqlib.peq _ x); congruence.
Qed.

Lemma RenvT_ren ren S rho ρ x z v w :
  RenvT ren S rho ρ -> ~ dom x -> M.get x rho = None -> M.get z rho <> None ->
  ienv_find ρ (lp z) = Some w -> WT v w ->
  RenvT (M.set x z ren) S (M.set x v rho) ρ.
Proof.
  intros (Ha & Hb & Hc & Hd & He & Hg) Hx Hxr Hzr Hz Hvw. split; [| split; [| split; [| split; [| split]]]].
  - intros f Hf. rewrite M.gso by (intros ->; contradiction). apply Ha, Hf.
  - intros y u Hy Hget. rewrite M.gsspec in Hget. unfold rn. rewrite M.gsspec.
    destruct (Coqlib.peq y x) as [->|Hne].
    + inversion Hget; subst. exists w. split; [exact Hz | exact Hvw].
    + exact (Hb y u Hy Hget).
  - exact Hc.
  - intros f Hf. rewrite M.gso by (intros ->; contradiction). apply Hd, Hf.
  - exact He.
  - intros a b Hab. rewrite M.gsspec in Hab. destruct (Coqlib.peq a x) as [->|Hne].
    + inversion Hab; subst. split; rewrite M.gsspec; destruct (Coqlib.peq _ x); congruence.
    + destruct (Hg a b Hab) as [H1 H2]. split; rewrite M.gsspec; destruct (Coqlib.peq _ x); congruence.
Qed.

Lemma RenvT_fun ren S rho ρ f :
  RenvT ren S rho ρ -> dom f -> params_nonempty f ->
  RenvT ren (f :: S) rho ((lp f, IPap (fun_name f) []) :: ρ).
Proof.
  intros (Ha & Hb & Hc & Hd & He & Hg) Hf Hpf. split; [exact Ha | split; [| split; [| split; [exact Hd | split; [| exact Hg]]]]].
  - intros y u Hy Hget. destruct (Hb y u Hy Hget) as [w [Hw Hvw]]. cbn [ienv_find].
    destruct (N.eqb_spec (lp (rn ren y)) (lp f)) as [E|_]; [| exists w; split; assumption].
    apply lp_inj in E. rewrite E in Hw. rewrite (He f w Hf Hw) in Hvw.
    exists (IPap (fun_name f) []). split; [reflexivity | exact Hvw].
  - intros g [<- | Hg']; cbn [ienv_find].
    + rewrite N.eqb_refl. split; [exact Hf | split; [exact Hpf | reflexivity]].
    + destruct (Hc g Hg') as [Hdg [Hpg Hfind]]. split; [exact Hdg | split; [exact Hpg |]].
      destruct (N.eqb_spec (lp g) (lp f)) as [E|_]; [apply lp_inj in E; subst; reflexivity | exact Hfind].
  - intros g w Hdg Hfind. cbn [ienv_find] in Hfind.
    destruct (N.eqb_spec (lp g) (lp f)) as [E|_]; [apply lp_inj in E; subst; congruence |].
    eapply He; eassumption.
Qed.

Lemma RenvT_lookup ren S rho ρ y v :
  RenvT ren S rho ρ -> M.get y rho = Some v -> (dom y -> List.In y S) ->
  exists w, ienv_find ρ (lp (rn ren y)) = Some w /\ WT v w.
Proof.
  intros (Ha & Hb & Hc & Hd & He & Hg) Hget HS.
  destruct (dom_dec y) as [Hdy|Hdy].
  - rewrite (rn_none ren y (Hd y Hdy)). rewrite (Ha y Hdy) in Hget. inversion Hget; subst.
    destruct (Hc y (HS Hdy)) as [_ [Hpy Hf]]. exists (IPap (fun_name y) []).
    split; [exact Hf | constructor; [exact Hdy | exact Hpy]].
  - apply Hb; assumption.
Qed.

Lemma RenvT_lookup_list ren S rho ρ ys vs :
  RenvT ren S rho ρ -> get_list ys rho = Some vs -> incl (fun_vals funs ys) S ->
  exists ws, arg_vals ρ (map (fun y => lp_arg (rn ren y)) ys) = Ok ws /\ Forall2 WT vs ws.
Proof.
  intros HR. revert vs. induction ys as [|y ys IH]; intros vs Hg Hi.
  - simpl in Hg. inversion Hg; subst. exists []. split; [reflexivity | constructor].
  - simpl in Hg. destruct (M.get y rho) as [v|] eqn:Ey; [| discriminate].
    destruct (get_list ys rho) as [vs'|] eqn:Eys; [| discriminate]. inversion Hg; subst.
    destruct (RenvT_lookup ren S rho ρ y v HR Ey) as [w [Hw Hvw]].
    { intros Hd. apply Hi, In_fun_vals; [left; reflexivity | exact Hd]. }
    destruct (IH vs' eq_refl) as [ws [Hws HF]].
    { intros z Hz. apply Hi. unfold fun_vals in *. simpl.
      apply filter_In in Hz as [Hz1 Hz2]. destruct (is_fun funs y); [right |]; apply filter_In; auto. }
    exists (w :: ws). rewrite map_cons, arg_vals_cons, arg_val_lp, Hw. cbn [of_option res_bind].
    match goal with |- context [res_bind ?a _] => replace a with (Ok ws : Eval.res (list ival)) by (symmetry; exact Hws) end.
    split; [reflexivity | constructor; assumption].
Qed.

Lemma RenvT_rn ren S rho ρ b :
  RenvT ren S rho ρ -> M.get b rho <> None -> M.get (rn ren b) rho <> None.
Proof.
  intros (_ & _ & _ & _ & _ & Hg) Hb. unfold rn. destruct (M.get b ren) as [z|] eqn:E; [| exact Hb].
  exact (proj2 (Hg b z E)).
Qed.

Lemma RenvT_entry xs vs ws rho'' :
  NoDup xs -> (forall y, List.In y xs -> ~ dom y) ->
  set_lists xs vs (def_funs B0 B0 (M.empty _) (M.empty _)) = Some rho'' ->
  Forall2 WT vs ws ->
  RenvT (M.empty _) [] rho'' (bind_params [] (map lp xs) ws).
Proof.
  intros Hnd Hfresh Hs HF. split; [| split; [| split; [| split; [| split]]]].
  - intros f Hf. erewrite <- set_lists_not_In; [| exact Hs |].
    + apply def_funs_eq, Hf.
    + intros Hin. exact (Hfresh f Hin Hf).
  - intros x v Hx Hget. rewrite rn_empty. destruct (In_dec Coqlib.peq x xs) as [Hin|Hnin].
    + eapply bind_params_relR; eassumption.
    + erewrite <- set_lists_not_In in Hget; [| exact Hs | exact Hnin].
      rewrite def_funs_neq in Hget by exact Hx. rewrite M.gempty in Hget. discriminate.
  - intros f [].
  - intros f _. apply M.gempty.
  - intros f w Hf Hfind. rewrite bind_params_notin in Hfind; [discriminate |].
    intros Hin. exact (Hfresh f Hin Hf).
  - intros a b Hab. rewrite M.gempty in Hab. discriminate.
Qed.

Lemma entry_dom xs vs rho'' y :
  set_lists xs vs (def_funs B0 B0 (M.empty _) (M.empty _)) = Some rho'' ->
  M.get y rho'' <> None -> List.In y xs \/ dom y.
Proof.
  intros Hs Hy. destruct (In_dec Coqlib.peq y xs) as [Hin|Hnin]; [now left |]. right.
  erewrite <- set_lists_not_In in Hy; [| exact Hs | exact Hnin].
  destruct (dom_dec y) as [Hd|Hd]; [exact Hd |].
  rewrite def_funs_neq in Hy by exact Hd. rewrite M.gempty in Hy. congruence.
Qed.

Lemma evals_cloT f t xs e ρ :
  params_nonempty f -> find_def f B0 = Some (t, xs, e) ->
  evals (fun m => eval_let P m ρ (VFap (clo_name f) [])) (IPap (fun_name f) []).
Proof.
  intros Hpf Hf. assert (Hne := Hpf t xs e Hf).
  destruct (Hglob f t xs e Hf) as (_ & _ & _ & _ & _ & _ & c & _ & Hd & Hc).
  apply (evals_fap P ρ (clo_name f) [] []); [reflexivity |].
  eapply evals_call_decl; [exact Hc | reflexivity |]. simpl.
  eapply evals_CLet; [| apply evals_CRet; simpl; reflexivity].
  exists 1. intros [|m] Hm; [lia |]. simpl. unfold arity. rewrite Hd. simpl.
  rewrite length_map. destruct xs; [congruence |]. reflexivity.
Qed.

Lemma prologue_simT L S rho ρ :
  RenvT (M.empty _) S rho ρ ->
  (forall f, List.In f L -> (exists t xs e, find_def f B0 = Some (t, xs, e)) /\ params_nonempty f) ->
  exists ρ', RenvT (M.empty _) (L ++ S) rho ρ' /\
    (forall y, ienv_find ρ y = None -> ~ List.In y (map lp L) -> ienv_find ρ' y = None) /\
    forall c w, evals (fun m => eval_code P m ρ' c) w -> evals (fun m => eval_code P m ρ (pro_code L c)) w.
Proof.
  revert S ρ. induction L as [|f L IH]; intros S ρ HR HL.
  - exists ρ. split; [exact HR | split; [intros; assumption | intros c w H; exact H]].
  - destruct (HL f (or_introl eq_refl)) as [(t & xs & e & Hf) Hpf].
    assert (Hd : dom f) by (eapply find_def_name_in_fundefs; eauto).
    destruct (IH (f :: S) ((lp f, IPap (fun_name f) []) :: ρ) (RenvT_fun _ _ _ _ f HR Hd Hpf))
      as [ρ' [HR' [Hnone Hev]]].
    { intros g Hg. apply HL. now right. }
    exists ρ'. split; [| split].
    + eapply RenvT_incl; [exact HR' |]. intros g Hg. simpl in Hg. apply in_or_app.
      destruct Hg as [<- | Hg]; [right; left; reflexivity |].
      apply in_app_or in Hg as [Hg|Hg]; [left; exact Hg | right; right; exact Hg].
    + intros y Hy Hn. apply Hnone; [| intros Hm; apply Hn; right; exact Hm].
      cbn [ienv_find]. destruct (N.eqb_spec y (lp f)) as [->|_]; [exfalso; apply Hn; left; reflexivity | exact Hy].
    + intros c w H. simpl. eapply evals_CLet; [eapply evals_cloT; [exact Hpf | exact Hf] |]. apply Hev, H.
Qed.

Definition simPT (rho : eval.env) (e : exp) (v : val) : Prop :=
  forall ren S ρ c, of_exp ren e = inr c -> triv_ok cenv e -> unique_bindings e -> fresh e ->
    (forall y, M.get y rho <> None -> ~ bound_var e y) ->
    incl (used_as_values funs e) S -> RenvT ren S rho ρ ->
    exists w, WT v w /\ evals (fun m => eval_code P m ρ c) w.

Lemma fun_call_simT f t xs e vs ws rho'' v :
  find_def f B0 = Some (t, xs, e) ->
  set_lists xs vs (def_funs B0 B0 (M.empty _) (M.empty _)) = Some rho'' ->
  Forall2 WT vs ws -> simPT rho'' e v ->
  exists w, WT v w /\ evals (fun m => call_decl P m (fun_name f) ws) w /\
    arity P (fun_name f) = Some (length ws) /\ (params_nonempty f -> ws <> []).
Proof.
  intros Hf Hs HF IH.
  destruct (Hglob f t xs e Hf) as (Hpv & Hnd & Hfr & Hxb & Hub & Htr & c & Hc & Hd & _).
  assert (Hl : length xs = length ws)
    by (transitivity (length vs); [eapply set_lists_length_eq; exact Hs | eapply Forall2_length; exact HF]).
  assert (HR0 := RenvT_entry xs vs ws rho'' Hnd (fun y Hy => Hfr y (ltac:(left; exact Hy))) Hs HF).
  destruct (prologue_simT (dedup (used_as_values funs e)) [] rho'' _ HR0) as [ρ' [HR' [_ Hev]]].
  { intros g Hg. rewrite In_dedup in Hg. split; [| exact (Hpv g Hg)].
    apply used_funs, funs_dom, name_find_def in Hg. exact Hg. }
  destruct (IH (M.empty _) (dedup (used_as_values funs e) ++ []) ρ' c Hc Htr Hub
              (fun y Hy => Hfr y (ltac:(right; exact Hy))))
    as [w [Hvw Hevw]].
  { intros y Hy. destruct (entry_dom xs vs rho'' y Hs Hy) as [Hin|Hdy].
    - apply Hxb, Hin.
    - intros Hb. exact (Hfr y (ltac:(right; exact Hb)) Hdy). }
  { intros g Hg. rewrite app_nil_r. apply In_dedup. exact Hg. }
  { exact HR'. }
  exists w. split; [exact Hvw | split; [| split]].
  - eapply evals_call_decl; [exact Hd | rewrite length_map; exact Hl |].
    unfold param_vars. rewrite map_map. apply Hev. exact Hevw.
  - unfold arity. rewrite Hd. simpl. now rewrite length_map.
  - intros Hpf. specialize (Hpf t xs e Hf). destruct xs, ws; simpl in Hl; congruence.
Qed.

Lemma call_simT ren S rho ρ f ys vs rho' fl f' t xs e rho'' v :
  RenvT ren S rho ρ ->
  M.get f rho = Some (Vfun rho' fl f') ->
  get_list ys rho = Some vs ->
  find_def f' fl = Some (t, xs, e) ->
  set_lists xs vs (def_funs fl fl rho' rho') = Some rho'' ->
  simPT rho'' e v ->
  incl ((match M.get f funs with
         | Some n => if Nat.eqb n (length ys) then [] else [f]
         | None => [] end) ++ fun_vals funs ys) S ->
  exists w, WT v w /\ evals (fun m => eval_let P m ρ (call funs (rn ren f) (map (rn ren) ys))) w.
Proof.
  intros HR Hget Hys Hf Hs IH Hi.
  destruct (RenvT_lookup_list ren S rho ρ ys vs HR Hys) as [ws [Hws HF]].
  { intros z Hz. apply Hi, in_or_app. now right. }
  rewrite <- map_lp_rn in Hws.
  (* the λpure closure of [f] *)
  assert (Hclo : rho' = M.empty _ /\ fl = B0 /\ dom f' /\
                 (List.In (rn ren f) (match M.get f funs with
                    | Some n => if Nat.eqb n (length ys) then [] else [f] | None => [] end) \/ ~ dom f ->
                  params_nonempty f' /\ ienv_find ρ (lp (rn ren f)) = Some (IPap (fun_name f') [])) /\
                 (dom (rn ren f) -> fun_name (rn ren f) = fun_name f')).
  { destruct HR as (Ha & Hb & Hc & Hd & He & Hg).
    destruct (dom_dec f) as [Hdf|Hdf].
    - rewrite (Ha f Hdf) in Hget. inversion Hget; subst rho' fl f'.
      rewrite (rn_none ren f (Hd f Hdf)).
      split; [reflexivity | split; [reflexivity | split; [exact Hdf | split]]].
      + intros [Hin | Hn]; [| contradiction].
        destruct (Hc f) as [_ Hfind]; [apply Hi, in_or_app; left; exact Hin | exact Hfind].
      + intros _. reflexivity.
    - destruct (Hb f _ Hdf Hget) as [wf [Hwf Hvw]].
      inversion Hvw as [| | | |g Hg' Hpg]; subst.
      split; [reflexivity | split; [reflexivity | split; [exact Hg' | split]]].
      + intros _. split; [exact Hpg | exact Hwf].
      + intros Hdr. specialize (He _ _ Hdr Hwf). symmetry. exact (IPap_inj _ _ _ _ He). }
  destruct Hclo as (-> & -> & Hdf' & Hlook & Hname).
  destruct (fun_call_simT f' t xs e vs ws rho'' v Hf Hs HF IH) as (w & Hvw & Hev & Har & Hne).
  exists w. split; [exact Hvw |].
  unfold call. destruct (M.get (rn ren f) funs) as [n|] eqn:E.
  - assert (Hdr : dom (rn ren f)) by (apply funs_dom; congruence).
    rewrite length_map.
    match goal with |- context [if ?b then _ else _] => destruct b eqn:En end.
    + eapply evals_fap; [exact Hws |]. rewrite (Hname Hdr). exact Hev.
    + assert (Hcl : params_nonempty f' /\ ienv_find ρ (lp (rn ren f)) = Some (IPap (fun_name f') [])).
      { apply Hlook. destruct (dom_dec f) as [Hdf|Hdf]; [left | right; exact Hdf].
        destruct HR as (_ & _ & _ & Hd & _). rewrite (rn_none ren f (Hd f Hdf)) in E |- *.
        rewrite E. match goal with |- context [if ?b then _ else _] => replace b with false by (symmetry; exact En) end.
        left. reflexivity. }
      destruct Hcl as [Hpf' Hfind].
      eapply evals_ap; [exact Hws | exact Hfind |]. apply evals_apply_pap; [exact Har | exact (Hne Hpf') | exact Hev].
  - assert (Hcl : params_nonempty f' /\ ienv_find ρ (lp (rn ren f)) = Some (IPap (fun_name f') [])).
    { apply Hlook. right. intros Hdf.
      destruct HR as (_ & _ & _ & Hd & _). rewrite (rn_none ren f (Hd f Hdf)) in E.
      apply funs_dom in Hdf. congruence. }
    destruct Hcl as [Hpf' Hfind].
    eapply evals_ap; [exact Hws | exact Hfind |]. apply evals_apply_pap; [exact Har | exact (Hne Hpf') | exact Hev].
Qed.

(** [case] *)
Definition RaltT (ren : M.t var) (a : ctor_tag * exp) (b : alt_head * code) : Prop :=
  fst b = AltCtor (ci_of cenv (fst a)) /\ of_exp ren (snd a) = inr (snd b).

Lemma case_selectT ren alts alts' t e :
  Forall2 (RaltT ren) alts alts' -> caseConsistent cenv alts t -> findtag alts t = Some e ->
  exists k, fc (ci_cidx (ci_of cenv t)) alts' = Some k /\ of_exp ren e = inr k.
Proof.
  intros HF. induction HF as [|[t1 e1] [h1 k1] alts alts' [Hh Hk] HF IH]; intros Hcc Hft;
    [discriminate |].
  simpl in Hh, Hk, Hft. subst h1. cbn [fc].
  destruct (M.elt_eq t1 t) as [->|Hne].
  - inversion Hft; subst. rewrite N.eqb_refl. eexists; split; [reflexivity | exact Hk].
  - inversion Hcc as [|info info' l' t0 t' e' Ht Ht1 Hind Hcc']; subst.
    destruct (N.eqb_spec (ci_cidx (ci_of cenv t1)) (ci_cidx (ci_of cenv t))) as [E|_].
    + exfalso. apply Hne. eapply ci_of_inj; eauto.
    + apply IH; assumption.
Qed.

Lemma of_exp_caseT ren x alts c :
  of_exp ren (Ecase x alts) = inr c -> triv_ok cenv (Ecase x alts) ->
  (exists c0 k, alts = [(c0, k)] /\ is_dec cenv c0 = true /\ of_exp ren k = inr c) \/
  (exists alts', c = CCases (lp (rn ren x)) alts' /\ Forall2 (RaltT ren) alts alts' /\
     forall c0 k, List.In (c0, k) alts -> is_dec cenv c0 = false).
Proof.
  intros Hc Hq.
  assert (Hgen : forall alts', mapM (fun '(c, k) =>
                    match of_exp ren k with
                    | inr k => inr (AltCtor (ci_of cenv c), k)
                    | inl err => inl err
                    end) alts = inr alts' -> Forall2 (RaltT ren) alts alts').
  { clear. induction alts as [|[t e] alts IH]; intros alts' H; simpl in H.
    - inversion H; constructor.
    - destruct (of_exp ren e) as [|k] eqn:E; [discriminate |].
      destruct (mapM _ alts) as [|l] eqn:E2; [discriminate |]. inversion H; subst.
      constructor; [split; simpl; auto | apply IH; reflexivity]. }
  destruct alts as [| [t e] [| [t2 e2] l]].
  - simpl in Hc. inversion Hc; subst. right. eexists; split; [reflexivity | split; [constructor | intros ? ? []]].
  - simpl in Hc. destruct (is_dec cenv t) eqn:Hdec.
    + left. exists t, e. auto.
    + destruct (of_exp ren e) as [|k] eqn:E; [discriminate |].
      inversion Hc; subst. right. eexists; split; [reflexivity | split].
      * constructor; [split; simpl; auto | constructor].
      * intros c0 k0 [Heq|[]]. inversion Heq; subst. exact Hdec.
  - right. cbn [OfANF.of_exp] in Hc.
    match type of Hc with
    | match ?m with _ => _ end = _ => destruct m as [|alts'] eqn:E; [discriminate |]
    end.
    inversion Hc; subst. exists alts'. split; [reflexivity | split; [apply Hgen; first [exact E | reflexivity] |]].
    simpl in Hq. destruct Hq as (H1 & _ & H2 & _ & H3).
    intros c0 k0 Hin. destruct Hin as [Heq|[Heq|Hin]]; [inversion Heq; subst; exact H1 | inversion Heq; subst; exact H2 |].
    clear -H3 Hin. induction l as [|[c' k'] l IH]; [destruct Hin |].
    destruct H3 as (H4 & _ & H5). destruct Hin as [Heq|Hin]; [inversion Heq; subst; exact H4 | apply IH; assumption].
Qed.

Lemma triv_ok_case x alts c k :
  triv_ok cenv (Ecase x alts) -> List.In (c, k) alts -> triv_ok cenv k.
Proof.
  intros Hq Hin. destruct alts as [| [t e] [| [t2 e2] l]]; [destruct Hin | |].
  - destruct Hin as [Heq|[]]. inversion Heq; subst. exact Hq.
  - simpl in Hq. destruct Hq as (_ & H1 & _ & H2 & H3).
    destruct Hin as [Heq|[Heq|Hin]]; [inversion Heq; subst; exact H1 | inversion Heq; subst; exact H2 |].
    clear -H3 Hin. induction l as [|[c' k'] l IH]; [destruct Hin |].
    destruct H3 as (_ & H4 & H5). destruct Hin as [Heq|Hin]; [inversion Heq; subst; exact H4 | apply IH; assumption].
Qed.

Lemma ub_case x alts c k : unique_bindings (Ecase x alts) -> List.In (c, k) alts -> unique_bindings k.
Proof.
  induction alts as [|[c' k'] alts IH]; intros Hub Hin; [destruct Hin |].
  inversion Hub; subst. destruct Hin as [Heq|Hin]; [inversion Heq; subst; assumption | apply IH; assumption].
Qed.

Lemma WT_tag t vs w :
  is_dec cenv t = false -> WT (Vconstr t vs) w -> option_bind tag_of (Some w) = Some (ci_cidx (ci_of cenv t)).
Proof. intros Hd H. inversion H; subst; simpl; congruence. Qed.

(** The invariant: the λANF environment is disjoint from the binders. *)
Lemma not_in_rho (rho : eval.env) e x :
  (forall y, M.get y rho <> None -> ~ bound_var e y) -> bound_var e x -> M.get x rho = None.
Proof. intros H Hx. destruct (M.get x rho) eqn:E; [| reflexivity]. exfalso. apply (H x); [congruence | exact Hx]. Qed.

Lemma inv_sub (rho : eval.env) e0 e :
  (forall y, M.get y rho <> None -> ~ bound_var e0 y) -> (forall y, bound_var e y -> bound_var e0 y) ->
  forall y, M.get y rho <> None -> ~ bound_var e y.
Proof. intros H Hs y Hy Hb. exact (H y Hy (Hs y Hb)). Qed.

Lemma inv_set (rho : eval.env) e0 e x v :
  (forall y, M.get y rho <> None -> ~ bound_var e0 y) -> (forall y, bound_var e y -> bound_var e0 y) ->
  ~ bound_var e x ->
  forall y, M.get y (M.set x v rho) <> None -> ~ bound_var e y.
Proof.
  intros H Hs Hx y Hy. rewrite M.gsspec in Hy. destruct (Coqlib.peq y x) as [->|Hne]; [exact Hx |].
  exact (inv_sub rho e0 e H Hs y Hy).
Qed.

Lemma is_dec_arity t : is_dec cenv t = true -> exists i, M.get t cenv = Some i /\ ctor_arity i = 2%N.
Proof.
  unfold is_dec. destruct (M.get t cenv) as [i|]; [| discriminate].
  intros H. apply andb_true_iff in H as [_ H]. apply N.eqb_eq in H. eauto.
Qed.

(** ** The simulation *)
Theorem simT rho e v k : bstep_e pr cenv rho e v k -> simPT rho e v.
Proof.
  intros Hb. induction Hb; intros ren S ρ cd Hc Hq Hub Hfr Hinv Hi HR; try subst rho'.
  - (* Econstr *)
    simpl in Hq. destruct Hq as [Hwf Hq]. inversion Hub as [? ? ? ? Hxe Hube| | | | | | | | |]; subst.
    assert (Hx : ~ dom x) by (apply Hfr; constructor).
    assert (Hxr : M.get x rho = None) by (eapply not_in_rho; [exact Hinv | constructor]).
    assert (Hinv' := inv_set rho _ e x (Vconstr t vs) Hinv (fun y Hy => Bound_Econstr2 _ _ _ _ _ Hy) Hxe).
    assert (Hfr' : fresh e) by (intros y Hy; apply Hfr; constructor; exact Hy).
    cbn [used_as_values] in Hi.
    destruct (is_dec cenv t) eqn:Hdec.
    + destruct (is_dec_arity t Hdec) as [i [Hti Har]]. unfold ctor_wf in Hwf. rewrite Hti, Har in Hwf.
      destruct ys as [| b [| p [| ? ?]]]; simpl in Hwf; try lia.
      cbn [OfANF.of_exp] in Hc. rewrite Hdec in Hc.
      simpl in H. destruct (M.get b rho) as [vb|] eqn:Eb; [| discriminate].
      destruct (M.get p rho) as [vp|] eqn:Ep; [| discriminate]. inversion H; subst vs.
      destruct (RenvT_lookup ren S rho ρ b vb HR Eb) as [wb [Hwb Hvwb]].
      { intros Hd. apply (incl_app_l _ _ _ Hi), In_fun_vals; [left; reflexivity | exact Hd]. }
      assert (Hrb : M.get (rn ren b) rho <> None) by (eapply RenvT_rn; [exact HR | congruence]).
      eapply IHHb; [exact Hc | exact Hq | exact Hube | exact Hfr' | exact Hinv' | exact (incl_app_r _ _ _ Hi) |].
      eapply RenvT_ren; [exact HR | exact Hx | exact Hxr | exact Hrb | exact Hwb |].
      constructor; assumption.
    + cbn [OfANF.of_exp] in Hc. rewrite Hdec in Hc.
      destruct (of_exp ren e) as [|k'] eqn:Ek; [discriminate |].
      inversion Hc; subst cd.
      destruct (RenvT_lookup_list ren S rho ρ ys vs HR H (incl_app_l _ _ _ Hi)) as [ws [Hws HF]].
      assert (Hvw : WT (Vconstr t vs) (ICtor (ci_of cenv t) ws [])) by (constructor; [exact Hdec | reflexivity | exact HF]).
      destruct (IHHb ren S _ k' Ek Hq Hube Hfr' Hinv' (incl_app_r _ _ _ Hi)
                  (RenvT_set ren S rho ρ x _ _ HR Hx Hxr Hvw)) as [w [Hw Hev]].
      exists w. split; [exact Hw |].
      eapply evals_CLet; [| exact Hev].
      apply evals_ctor; [exact Hws |].
      assert (Hl : length ws = length ys).
      { transitivity (length vs); [symmetry; eapply Forall2_length; exact HF |].
        symmetry. eapply get_list_length_eq. exact H. }
      unfold ctor_wf in Hwf. unfold ci_of. rewrite Hl.
      destruct (M.get t cenv); simpl; [now rewrite Hwf | now rewrite Hwf].
  - (* Eproj *)
    simpl in Hq. destruct Hq as [Hn0 Hq]. inversion Hub as [| ? ? ? ? ? Hxe Hube| | | | | | | |]; subst.
    assert (Hx : ~ dom x) by (apply Hfr; constructor).
    assert (Hxr : M.get x rho = None) by (eapply not_in_rho; [exact Hinv | constructor]).
    assert (Hinv' := inv_set rho _ e x v Hinv (fun z Hz => Bound_Eproj2 _ _ _ _ _ _ Hz) Hxe).
    assert (Hfr' : fresh e) by (intros z Hz; apply Hfr; constructor; exact Hz).
    cbn [used_as_values] in Hi.
    assert (Hy : ~ dom y).
    { intros Hd. destruct HR as [Ha _]. rewrite (Ha y Hd) in H. discriminate. }
    destruct (RenvT_lookup ren S rho ρ y _ HR H) as [wy [Hwy Hvwy]]; [intros Hd; contradiction |].
    cbn [OfANF.of_exp] in Hc. destruct (is_dec cenv t) eqn:Hdec.
    + rewrite (Hn0 eq_refl) in Hc, H0. simpl in Hc.
      inversion Hvwy as [? ? ? ? ? Hd' | ? Hd' | t' a p w' Hd' Haw | |]; subst; try congruence.
      simpl in H0. inversion H0; subst v.
      eapply IHHb; [exact Hc | exact Hq | exact Hube | exact Hfr' | exact Hinv' | exact (incl_app_r _ _ _ Hi) |].
      eapply RenvT_ren; [exact HR | exact Hx | exact Hxr | | exact Hwy | exact Haw].
      eapply RenvT_rn; [exact HR | congruence].
    + destruct (of_exp ren e) as [|k'] eqn:Ek; [discriminate |].
      inversion Hc; subst cd.
      inversion Hvwy as [t' vs' ci ws sc Hd' Hci HF | t' Hd' | t' a p w' Hd' Haw | |]; subst; try congruence.
      * destruct (nthN_Forall2 _ _ _ _ _ HF H0) as [w0 [Hw0 Hvw0]].
        destruct (IHHb ren S _ k' Ek Hq Hube Hfr' Hinv' (incl_app_r _ _ _ Hi)
                    (RenvT_set ren S rho ρ x _ _ HR Hx Hxr Hvw0)) as [w [Hw Hev]].
        exists w. split; [exact Hw |]. eapply evals_CLet; [| exact Hev].
        eapply evals_oproj; eassumption.
      * destruct n; discriminate.
  - (* Ecase *)
    assert (Hin := findtag_In_ cl t e H1).
    assert (Hfr' : fresh e) by (intros z Hz; apply Hfr; econstructor; [exact Hz | exact Hin]).
    assert (Hinv' := inv_sub rho _ e Hinv (fun z Hz => Bound_Ecase _ _ _ _ _ Hz Hin)).
    assert (Hube := ub_case y cl t e Hub Hin).
    assert (Hqe := triv_ok_case y cl t e Hq Hin).
    assert (Hie : incl (used_as_values funs e) S).
    { intros z Hz. apply Hi. cbn [used_as_values]. apply in_or_app. right.
      apply in_flat_map. exists (t, e). split; [exact Hin | exact Hz]. }
    destruct (of_exp_caseT ren y cl cd Hc Hq) as [(c0 & k0 & -> & Hd0 & Ek) | (alts' & -> & HF & Hnd)].
    + simpl in H1. destruct (M.elt_eq c0 t) as [->|]; [| discriminate]. inversion H1; subst k0.
      eapply IHHb; eassumption.
    + destruct (case_selectT ren cl alts' t e HF H0 H1) as [k' [Hk' Ek]].
      assert (Hdt := Hnd t e Hin).
      assert (Hy : ~ dom y).
      { intros Hd. destruct HR as [Ha _]. rewrite (Ha y Hd) in H. discriminate. }
      destruct (RenvT_lookup ren S rho ρ y _ HR H) as [wy [Hwy Hvwy]]; [intros Hd; contradiction |].
      destruct (IHHb ren S ρ k' Ek Hqe Hube Hfr' Hinv' Hie HR) as [w [Hw Hev]].
      exists w. split; [exact Hw |].
      eapply evals_CCases; [rewrite Hwy; exact (WT_tag _ _ _ Hdt Hvwy) | apply alt_for_tag_fc; exact Hk' | exact Hev].
  - (* Eapp *)
    cbn [OfANF.of_exp] in Hc. inversion Hc; subst cd. cbn [used_as_values] in Hi.
    destruct (call_simT ren S rho ρ f ys vs rho' fl f' t xs e rho'' v HR H H0 H1 H2
                (fun ren' S' ρ' c' => IHHb ren' S' ρ' c') Hi) as [w [Hw Hev]].
    exists w. split; [exact Hw |]. eapply evals_CLet; [exact Hev |]. apply evals_CRet. simpl. reflexivity.
  - (* Eletapp *)
    simpl in Hq. inversion Hub as [| | ? ? ? ? ? Hxe Hube| | | | | | |]; subst.
    assert (Hx : ~ dom x) by (apply Hfr; constructor).
    assert (Hxr : M.get x rho = None) by (eapply not_in_rho; [exact Hinv | constructor]).
    assert (Hinv' := inv_set rho _ e x v Hinv (fun z Hz => Bound_Eletapp2 _ _ _ _ _ _ Hz) Hxe).
    assert (Hfr' : fresh e) by (intros z Hz; apply Hfr; constructor; exact Hz).
    cbn [OfANF.of_exp] in Hc. destruct (of_exp ren e) as [|k'] eqn:Ek; [discriminate |].
    inversion Hc; subst cd. cbn [used_as_values] in Hi.
    destruct (call_simT ren S rho ρ f ys vs rho' fl f' t xs e_body rho'' v HR H H0 H1 H2
                (fun ren' S' ρ' c' => IHHb1 ren' S' ρ' c')) as [w [Hw Hev]].
    { intros z Hz. apply Hi. apply in_app_or in Hz as [Hz|Hz]; apply in_or_app; [now left |].
      right. apply in_or_app. now left. }
    destruct (IHHb2 ren S _ k' Ek Hq Hube Hfr' Hinv'
                ltac:(intros z Hz; apply Hi; apply in_or_app; right; apply in_or_app; right; exact Hz)
                (RenvT_set ren S rho ρ x _ _ HR Hx Hxr Hw)) as [w' [Hw' Hev']].
    exists w'. split; [exact Hw' |]. eapply evals_CLet; [exact Hev | exact Hev'].
  - (* Efun *)
    simpl in Hc. discriminate.
  - (* Eprim_val *)
    simpl in Hq. inversion Hub as [| | | | | | | ? ? ? Hxe Hube| |]; subst.
    assert (Hx : ~ dom x) by (apply Hfr; constructor).
    assert (Hxr : M.get x rho = None) by (eapply not_in_rho; [exact Hinv | constructor]).
    assert (Hinv' := inv_set rho _ e x (Vprim p) Hinv (fun z Hz => Bound_Eprim_val2 _ _ _ _ Hz) Hxe).
    assert (Hfr' : fresh e) by (intros z Hz; apply Hfr; constructor; exact Hz).
    cbn [OfANF.of_exp] in Hc.
    destruct (prim_value_N p) as [|n] eqn:Ep; [discriminate |].
    destruct (of_exp ren e) as [|k'] eqn:Ek; [discriminate |].
    inversion Hc; subst cd. cbn [used_as_values] in Hi.
    destruct (IHHb ren S _ k' Ek Hq Hube Hfr' Hinv' Hi
                (RenvT_set ren S rho ρ x _ (INum n) HR Hx Hxr (WT_num _ _ _ _ Ep))) as [w [Hw Hev]].
    exists w. split; [exact Hw |]. eapply evals_CLet; [apply evals_litnat | exact Hev].
  - (* Eprim *)
    simpl in Hq. inversion Hub as [| | | | | | | | ? ? ? ? Hxe Hube|]; subst.
    assert (Hx : ~ dom x) by (apply Hfr; constructor).
    assert (Hxr : M.get x rho = None) by (eapply not_in_rho; [exact Hinv | constructor]).
    assert (Hinv' := inv_set rho _ e x v Hinv (fun z Hz => Bound_Eprim2 _ _ _ _ _ Hz) Hxe).
    assert (Hfr' : fresh e) by (intros z Hz; apply Hfr; constructor; exact Hz).
    cbn [OfANF.of_exp] in Hc. unfold prim_name in Hc.
    destruct (M.get f penv) as [info|] eqn:Ep; [| discriminate].
    destruct (of_exp ren e) as [|k'] eqn:Ek; [discriminate |].
    inversion Hc; subst cd. cbn [used_as_values] in Hi.
    destruct (RenvT_lookup_list ren S rho ρ ys vs HR H (incl_app_l _ _ _ Hi)) as [ws [Hws HF]].
    assert (Hw0 : exists w0, WT v w0 /\ evals (fun m => call_decl P m (prim_target info) ws) w0).
    { destruct (Hagree f info f' Ep H0) as [(ar & g & Hg & Hfg) | [[Ht Hq3] | (ar & cs & F & g & Hri & Hg & Hfg)]].
      - destruct (Hfg vs ws v HF H1) as [Har [w0 [Hw0 Hvw0]]]. destruct (Hprims _ _ Hg) as [Hpd Hpp].
        exists w0. split; [exact Hvw0 | eapply evals_call_prim; eassumption].
      - destruct (Hq3 vs v H1) as (a & b & ->).
        inversion HF as [|? wa ? ws1 Ha HF1]; subst. inversion HF1 as [|? wb ? ws2 Hb' HF2]; subst.
        inversion HF2 as [|? wv ? ws3 Hv HF3]; subst. inversion HF3; subst.
        exists wv. split; [exact Hv |]. rewrite Ht.
        eapply evals_call_decl; [exact Hquot | reflexivity |]. apply evals_CRet. reflexivity.
      - destruct (Hfg vs ws v HF H1) as (Har & n1 & c1 & Hgn & Hnc & Hen).
        exact (evals_ret_wrapper cenv B0 P _ ar cs F g ws n1 c1 v(Hret f info ar cs F Ep Hri) Hprims Hg Har Hgn Hnc Hen). }
    destruct Hw0 as [w0 [Hvw0 Hev0]].
    destruct (IHHb ren S _ k' Ek Hq Hube Hfr' Hinv' (incl_app_r _ _ _ Hi)
                (RenvT_set ren S rho ρ x _ _ HR Hx Hxr Hvw0)) as [w [Hw Hev]].
    exists w. split; [exact Hw |]. eapply evals_CLet; [| exact Hev].
    eapply evals_fap; [exact Hws | exact Hev0].
  - (* Ehalt *)
    cbn [OfANF.of_exp] in Hc. inversion Hc; subst cd. cbn [used_as_values] in Hi.
    destruct (RenvT_lookup ren S rho ρ x v HR H) as [w [Hw Hvw]].
    { intros Hd. apply Hi, In_fun_vals; [left; reflexivity | exact Hd]. }
    exists w. split; [exact Hvw | apply evals_CRet; exact Hw].
Qed.

End TrivSim.

(** ** The theorem *)

Lemma ret_decls penv cenv p ds :
  names_distinct p -> prog_decls p = helpers penv cenv ++ ds ->
  forall q info ar cs F,
    M.get q penv = Some info -> ret_inner (prim_target info) = Some (ar, cs, F) ->
    ip_decl (iprog_of p) (prim_target info) = Some (ret_wrapper cenv (prim_target info) ar cs F).
Proof.
  intros Hnd Hp q info ar cs F Hq Hr. unfold iprog_of. cbn [ip_decl].
  rewrite (ret_inner_prim _ _ Hr).
  change (prim_target info) with (decl_name (ret_wrapper cenv (prim_target info) ar cs F)) at 1.
  apply find_decl_In; [exact Hnd |]. rewrite Hp. apply in_or_app. left.
  exact (ret_wrapper_In penv cenv q info ar cs F Hq Hr).
Qed.

(** The conditions on the hoisted term: the binder conditions of
    [OfANFCorrect.fds_ok], [unique_bindings] of each body and of the main
    expression, parameters not bound again in the body, and [triv_ok]. *)
Definition fds_okT (cenv : ctor_env) (B0 : fundefs) : Prop :=
  forall f t xs b, find_def f B0 = Some (t, xs, b) ->
    (forall g, List.In g (used_as_values (funs0 B0) b) -> params_nonempty B0 g) /\ NoDup xs /\
    (forall y, List.In y xs \/ bound_var b y -> ~ name_in_fundefs B0 y) /\
    (forall y, List.In y xs -> ~ bound_var b y) /\
    unique_bindings b /\ triv_ok cenv b.

Definition term_okT (cenv : ctor_env) (e : exp) : Prop :=
  fds_okT cenv (top_fds e) /\
  (forall y, bound_var (top_main e) y -> ~ name_in_fundefs (top_fds e) y) /\
  unique_bindings (top_main e) /\ triv_ok cenv (top_main e) /\
  (forall g, List.In g (used_as_values (funs0 (top_fds e)) (top_main e)) -> params_nonempty (top_fds e) g).

Theorem of_anf_correct pr penv cenv e p v k :
  ordinals_distinct cenv -> nullary_below cenv ->
  term_okT cenv e -> names_distinct p ->
  prims_agreeT penv cenv (top_fds e) pr ->
  of_anf penv cenv e = inr p ->
  bstep_e pr cenv (M.empty _) e v k ->
  exists fuel w, eval_decl (iprog_of p) fuel "pg_main" = Ok w /\ WT cenv (top_fds e) v w.
Proof.
  intros Hord Hnb [Hfds [Hfr [Hub [Hq Hpm]]]] Hnd Hag Hof Hb.
  destruct (of_anf_inv penv cenv e p Hof) as (ds & b & Hds & Hbody & Hp).
  set (B0 := top_fds e) in *. set (P := iprog_of p).
  assert (Hprims : prims_of P).
  { intros s bb H. unfold P, iprog_of. simpl. rewrite H. split; reflexivity. }
  assert (Hip : forall d, List.In d (prog_decls p) -> impurePrims (decl_name d) = None ->
                ip_decl P (decl_name d) = Some d).
  { intros d Hd Hn. unfold P, iprog_of. simpl. rewrite Hn. apply find_decl_In; assumption. }
  assert (Hglob : global_invT penv cenv B0 P).
  { intros f t xs bd Hf. destruct (Hfds f t xs bd Hf) as (Hne & Hnd' & Hfr' & Hxb & Hub' & Hq').
    destruct (decls_of_find penv cenv _ _ _ f t xs bd Hds Hf) as [c [Hc [H1 H2]]].
    split; [exact Hne | split; [exact Hnd' | split; [exact Hfr' | split; [exact Hxb | split; [exact Hub' | split; [exact Hq' |]]]]]].
    exists c. split; [exact Hc | split].
    - apply (Hip (Decl (fun_name f) _ _ _)); [| apply impurePrims_fun].
      rewrite Hp. apply in_or_app. right. apply in_or_app. now left.
    - apply (Hip (Decl (clo_name f) _ _ _)); [| apply impurePrims_clo].
      rewrite Hp. apply in_or_app. right. apply in_or_app. now left. }
  unfold body_of in Hbody.
  destruct (of_exp penv cenv (funs0 B0) (M.empty _) (top_main e)) as [|c] eqn:Hc; [discriminate |].
  inversion Hbody; subst b.
  assert (Hmain : ip_decl P "pg_main" = Some (Decl "pg_main" [] TTObj (prologue (funs0 B0) (top_main e) c))).
  { apply (Hip (Decl "pg_main" _ _ _)); [| exact impurePrims_main].
    rewrite Hp. apply in_or_app. right. apply in_or_app. right. now left. }
  set (rho0 := def_funs B0 B0 (M.empty _) (M.empty _)).
  assert (HR0 : RenvT cenv B0 (M.empty _) [] rho0 []).
  { split; [| split; [| split; [| split; [| split]]]].
    - intros f Hf. apply def_funs_eq, Hf.
    - intros x v' Hx Hget. unfold rho0 in Hget. rewrite def_funs_neq in Hget by exact Hx.
      rewrite M.gempty in Hget. discriminate.
    - intros f [].
    - intros f _. apply M.gempty.
    - intros f w Hf Hfind. discriminate.
    - intros a b' Hab. rewrite M.gempty in Hab. discriminate. }
  edestruct (prologue_simT penv cenv B0 P Hglob (dedup (used_as_values (funs0 B0) (top_main e))) [] rho0 [] HR0)
    as [ρ' [HR' [_ Hev]]].
  { intros g Hg. rewrite In_dedup in Hg. split; [| exact (Hpm g Hg)].
    apply used_funs, funs_dom, name_find_def in Hg. exact Hg. }
  assert (Hquot : ip_decl P "PG.quot_id"%bs = Some quot_id).
  { apply (Hip quot_id); [| reflexivity]. rewrite Hp. apply in_or_app. left. left. reflexivity. }
  assert (Hret := ret_decls penv cenv p _ Hnd Hp).
  edestruct (simT penv cenv pr B0 P Hglob Hprims Hag Hord Hnb Hquot Hret rho0 (top_main e) v k (bstep_top pr cenv e v k Hb)
               (M.empty _) (dedup (used_as_values (funs0 B0) (top_main e)) ++ []) ρ' c Hc Hq Hub Hfr)
    as [w [Hw Hevw]].
  { intros y Hy. destruct (dom_dec B0 y) as [Hd|Hd].
    - intros Hb'. exact (Hfr y Hb' Hd).
    - exfalso. apply Hy. unfold rho0. rewrite def_funs_neq by exact Hd. apply M.gempty. }
  { intros g Hg. rewrite app_nil_r. apply In_dedup, Hg. }
  { exact HR'. }
  destruct (Hev c w Hevw) as [n Hn].
  exists n, w. split; [| exact Hw].
  unfold eval_decl. rewrite Hmain. apply Hn. lia.
Qed.
