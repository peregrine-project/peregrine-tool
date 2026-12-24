(** * The checked interpreter refines the interpreter

    A run of the checked interpreter ([CEval.v]) that returns [Ok v] is a
    run of the interpreter of [Eval.v] (the transcription of Lean's
    interpreter) that returns [Ok (erase v)], with the same fuel. *)

From Stdlib Require Import List NArith ZArith Bool Lia.
From MetaRocq.Utils Require Import bytestring.
From Peregrine.lambdapure Require Import Syntax Eval ToANF CEval.

Import ListNotations.
Local Open Scope bs_scope.

Section Erase.
  Variables (p : program) (cd : cenv_data).
  Notation P := (iprog_of p).

  Lemma kfind_erase ρ x : ienv_find (erase_env ρ) x = option_map erase (kfind ρ x).
  Proof.
    induction ρ as [| [y w] ρ IH]; simpl; auto.
    destruct (N.eqb x y); auto.
  Qed.

  Lemma kvar_erase ρ x v : kvar ρ x = Ok v -> ienv_find (erase_env ρ) x = Some (erase v).
  Proof.
    unfold kvar. rewrite kfind_erase. destruct (kfind ρ x) as [w |]; simpl; [| discriminate].
    destruct (not_jp w); intros H; inversion H; subst; auto.
  Qed.

  Lemma kargs_erase ρ args vs : kargs ρ args = Ok vs -> arg_vals (erase_env ρ) args = Ok (map erase vs).
  Proof.
    revert vs. induction args as [| a args IH]; intros vs H; simpl in *.
    - inversion H; subst; reflexivity.
    - unfold res_bind in H. destruct (karg ρ a) as [w | |] eqn:Ea; try discriminate.
      destruct (kargs ρ args) as [ws | |] eqn:Eas; try discriminate. inversion H; subst.
      rewrite (IH ws eq_refl).
      destruct a as [x |]; simpl in Ea |- *.
      + rewrite (kvar_erase _ _ _ Ea). reflexivity.
      + inversion Ea; subst. reflexivity.
  Qed.

  Lemma map_combine_erase (ps : list N) vs :
    map (fun '(x, w) => (x, erase w)) (combine ps vs) = combine ps (map erase vs).
  Proof.
    revert vs. induction ps as [| x ps IH]; intros [| v vs]; simpl; auto. rewrite IH. reflexivity.
  Qed.

  Lemma kbind_erase ρ ps vs :
    erase_env (kbind ρ ps vs) = bind_params (erase_env ρ) ps (map erase vs).
  Proof.
    unfold kbind, bind_params, erase_env. rewrite map_app, map_rev.
    f_equal. f_equal. apply map_combine_erase.
  Qed.

  Lemma ktag_erase v t : ktag_of v = Some t -> tag_of (erase v) = Some t.
  Proof. destruct v; simpl; intros H; try discriminate; auto. Qed.

  Lemma kalt_alt alts t o k : kalt alts t = Some (o, k) -> alt_for_tag alts t = Some k.
  Proof.
    unfold kalt, alt_for_tag.
    assert (Hc : forall l, (fix find_ctor (l : list (alt_head * code)) : option code :=
                              match l with
                              | [] => None
                              | (AltCtor i, k) :: l => if N.eqb (ci_cidx i) t then Some k else find_ctor l
                              | _ :: l => find_ctor l
                              end) l =
                           option_map snd ((fix find_ctor (l : list (alt_head * code)) : option (option string * code) :=
                              match l with
                              | [] => None
                              | (AltCtor i, k) :: l => if N.eqb (ci_cidx i) t then Some (Some (ci_name i), k) else find_ctor l
                              | _ :: l => find_ctor l
                              end) l)).
    { induction l as [| [[ci |] k0] l IH]; simpl; auto. destruct (N.eqb (ci_cidx ci) t); auto. }
    assert (Hd : forall l, (fix find_default (l : list (alt_head * code)) : option code :=
                              match l with
                              | [] => None
                              | (AltDefault, k) :: _ => Some k
                              | _ :: l => find_default l
                              end) l =
                           option_map snd ((fix find_default (l : list (alt_head * code)) : option (option string * code) :=
                              match l with
                              | [] => None
                              | (AltDefault, k) :: _ => Some (None, k)
                              | _ :: l => find_default l
                              end) l)).
    { induction l as [| [[ci |] k0] l IH]; simpl; auto. }
    rewrite Hc, Hd.
    match goal with
    | |- match ?a with Some r => Some r | None => _ end = Some _ -> _ =>
      destruct a as [[o' k'] |]; simpl
    end.
    - intros H; inversion H; subst; auto.
    - intros H; rewrite H; reflexivity.
  Qed.

  Definition erase_sc (sc : list (N * kval)) : list (N * N) :=
    map (fun '(k, w) => (k, match w with KNum n | KEnum _ n => n | _ => 0%N end)) sc.

  Lemma kset_scalar_erase ρ x y key ρ' :
    kset_scalar ρ x y key = Ok ρ' -> set_scalar (erase_env ρ) x y key = Ok (erase_env ρ').
  Proof.
    unfold kset_scalar, set_scalar. rewrite !kfind_erase.
    destruct (kfind ρ x) as [[] |]; simpl; try discriminate;
      destruct (kfind ρ y) as [[] |]; simpl; try discriminate; intros H; inversion H; subst;
      simpl; rewrite map_app; reflexivity.
  Qed.

  Lemma kassoc_erase sc key :
    assocN (erase_sc sc) key = option_map (fun w => match w with KNum n | KEnum _ n => n | _ => 0%N end) (kassoc sc key).
  Proof.
    induction sc as [| [k w] sc IH]; simpl; auto. destruct (N.eqb key k); auto.
  Qed.

  Lemma kscalar_erase ρ y key w :
    kscalar (kfind ρ y) key = Ok w -> scalar_at (ienv_find (erase_env ρ) y) key = Ok (erase w).
  Proof.
    unfold kscalar, scalar_at. rewrite kfind_erase.
    destruct (kfind ρ y) as [[] |]; simpl; try discriminate.
    fold (erase_sc scalars). unfold erase_sc. rewrite <- map_rev. fold (erase_sc (rev scalars)).
    rewrite kassoc_erase.
    destruct (kassoc (rev scalars) key) as [[] |]; simpl; try discriminate; intros H; inversion H; subst; reflexivity.
  Qed.

  Lemma proj_check_erase κ y i ρ ci objs sc :
    proj_check cd κ y i (kfind ρ y) = Ok (ci, objs, sc) ->
    ienv_find (erase_env ρ) y = Some (ICtor ci (map erase objs) (erase_sc sc)).
  Proof.
    unfold proj_check. rewrite kfind_erase.
    destruct (kfind ρ y) as [[] |]; simpl; try discriminate.
    destruct (proj_ctor cd κ y i); [| discriminate].
    destruct (_ =? _); intros H; inversion H; subst; reflexivity.
  Qed.

  Lemma nth_opt_map {A B} (f : A -> B) l i : nth_opt (map f l) i = option_map f (nth_opt l i).
  Proof. unfold nth_opt. apply nth_error_map. Qed.

  (** [rekind] is a right inverse of [erase]. *)
  Fixpoint rekind_erase (r : ival) : forall kv, rekind r = Some kv -> erase kv = r.
  Proof.
    destruct r as [| n | s | ci objs sc | f args | env ps body]; simpl; intros kv H; try discriminate.
    - inversion H; reflexivity.
    - match type of H with context [if ?b then _ else _] => destruct b end; inversion H; reflexivity.
    - match type of H with context [if ?b then _ else _] => destruct b end; inversion H; reflexivity.
    - set (go := fix go (l : list ival) : option (list kval) :=
                   match l with
                   | [] => Some []
                   | v :: l => match rekind v, go l with Some w, Some ws => Some (w :: ws) | _, _ => None end
                   end) in H.
      assert (Hgo : forall l ws, go l = Some ws -> map erase ws = l).
      { induction l as [| v l IHl]; simpl; intros ws Hl.
        - inversion Hl; reflexivity.
        - destruct (rekind v) as [w |] eqn:Ev; [| discriminate].
          destruct (go l) as [ws' |] eqn:El; [| discriminate].
          inversion Hl; subst. simpl. rewrite (rekind_erase v w Ev), (IHl ws' eq_refl). reflexivity. }
      destruct (go objs) as [ws |] eqn:Eg; [| discriminate].
      destruct (forallb _ sc) eqn:Esc; inversion H; subst; clear H.
      simpl. rewrite (Hgo _ _ Eg). f_equal.
      rewrite map_map. clear. induction sc as [| [k n] sc IH]; simpl; auto. rewrite IH. reflexivity.
  Qed.

  Lemma kprim_erase f ar g vs r :
    kprim f = Some (ar, g) -> g vs = Some r ->
    exists g0, ip_prim P f = Some (ar, g0) /\ g0 (map erase vs) = Some (erase r).
  Proof.
    unfold kprim. simpl. destruct (impurePrims f) as [[ar0 g0] |]; [| discriminate].
    intros H Hg. inversion H; subst; clear H. exists g0. split; auto.
    destruct (kguard _ _ _); [| discriminate].
    destruct (forallb plain_data vs); [| discriminate].
    destruct (g0 (map erase vs)) as [r0 |]; [| discriminate].
    destruct r0; destruct (bool_builtin f); try discriminate;
      try (apply rekind_erase in Hg; rewrite Hg; reflexivity).
    all: match type of Hg with context [if ?b then _ else _] => destruct b end; inversion Hg; reflexivity.
  Qed.

  Lemma klit_erase bt m w : klit bt m = Ok w -> erase w = INum m.
  Proof.
    unfold klit. destruct bt; [destruct (small m) |]; intros H; inversion H; reflexivity.
  Qed.

  Local Ltac rinv H :=
    repeat match type of H with
    | res_bind ?m _ = Ok _ =>
      let E := fresh "E" in
      unfold res_bind at 1 in H; destruct m eqn:E; [| discriminate H | discriminate H]
    end.

  Theorem ceval_erase n :
    (forall ρ κ c v, ceval_code p cd n ρ κ c = Ok v -> eval_code P n (erase_env ρ) c = Ok (erase v)) /\
    (forall ρ κ bt v w, ceval_let p cd n ρ κ bt v = Ok w -> eval_let P n (erase_env ρ) v = Ok (erase w)) /\
    (forall f vs r, ccall p cd n f vs = Ok r -> call_decl P n f (map erase vs) = Ok (erase r)) /\
    (forall u vs r, capply p cd n u vs = Ok r -> apply_val P n (erase u) (map erase vs) = Ok (erase r)).
  Proof.
    induction n as [| n IH]; [repeat split; intros; discriminate |].
    destruct IH as (IHc & IHl & IHf & IHa).
    split; [| split; [| split]].
    - intros ρ κ c v H. destruct c; simpl in H |- *.
      + rinv H. rewrite (IHl _ _ _ _ _ E). simpl. apply (IHc _ _ _ _ H).
      + apply (IHc _ _ _ _ H).
      + rinv H. rewrite (kargs_erase _ _ _ E). simpl. rewrite kfind_erase.
        destruct (kfind ρ j) as [[] |]; simpl; try discriminate.
        destruct (Nat.eqb (length ps) (length a)) eqn:El; [| discriminate].
        apply Nat.eqb_eq in El.
        match goal with |- context [if ?b then _ else _] =>
          assert (Hb : b = true) by (apply Nat.eqb_eq; unfold param_vars; rewrite !length_map; exact El);
          rewrite Hb end.
        rewrite <- kbind_erase. apply (IHc _ _ _ _ H).
      + rewrite kfind_erase. destruct (kfind ρ x) as [w |]; [| discriminate]. simpl.
        destruct (cases_ok cd w alts); [| discriminate].
        destruct (ktag_of w) as [t |] eqn:Et; simpl in H; [| discriminate].
        rewrite (ktag_erase _ _ Et). simpl.
        destruct (kalt alts t) as [[o k] |] eqn:Ek; [| discriminate].
        rewrite (kalt_alt _ _ _ _ Ek).
        destruct o; apply (IHc _ _ _ _ H).
      + rewrite (kvar_erase _ _ _ H). reflexivity.
      + discriminate.
      + rinv H. rewrite (kset_scalar_erase _ _ _ _ _ E). simpl. apply (IHc _ _ _ _ H).
      + rinv H. rewrite (kset_scalar_erase _ _ _ _ _ E). simpl. apply (IHc _ _ _ _ H).
    - intros ρ κ bt v w H. destruct v; simpl in H |- *;
        try (rewrite (klit_erase _ _ _ H); reflexivity).
      + destruct (forallb _ _); [injection H as <-; reflexivity | discriminate].
      + inversion H; reflexivity.
      + rinv H. rewrite (kargs_erase _ _ _ E). simpl. rewrite length_map.
        destruct (N.eqb _ _); inversion H; reflexivity.
      + rinv H. destruct a as [[ci objs] sc]. rewrite (proj_check_erase _ _ _ _ _ _ _ E).
        unfold of_option in *. rewrite nth_opt_map. destruct (nth_opt objs i); inversion H; reflexivity.
      + rinv H. destruct a as [[ci objs] sc]. pose proof (proj_check_erase _ _ _ _ _ _ _ E) as Hy.
        apply kscalar_erase in H. exact H.
      + rinv H. destruct a as [[ci objs] sc]. pose proof (proj_check_erase _ _ _ _ _ _ _ E) as Hy.
        apply kscalar_erase in H. exact H.
      + rinv H. rewrite (kargs_erase _ _ _ E). simpl. apply (IHf _ _ _ H).
      + rinv H. rewrite (kargs_erase _ _ _ E). simpl. rewrite length_map.
        unfold CEval.P in H. destruct (arity (iprog_of p) f); [| discriminate].
        destruct (Nat.ltb _ _); inversion H; reflexivity.
      + rinv H. rewrite (kargs_erase _ _ _ E). simpl. rewrite kfind_erase.
        destruct (kfind ρ x) as [u |]; [| discriminate]. simpl. apply (IHa _ _ _ H).
    - intros f vs r H. cbn [ccall] in H. cbn [call_decl]. unfold CEval.P in H.
      destruct (ip_decl (iprog_of p) f) as [[nm ps rt body | nm ps rt] |]; try discriminate.
      + destruct (Nat.eqb (length ps) (length vs)) eqn:El; [| discriminate]. apply Nat.eqb_eq in El.
        match goal with |- context [if ?b then _ else _] =>
          assert (Hb : b = true) by (apply Nat.eqb_eq; rewrite length_map; exact El); rewrite Hb end.
        pose proof (IHc _ _ _ _ H) as Hc. rewrite kbind_erase in Hc. exact Hc.
      + destruct (kprim f) as [[ar g] |] eqn:Ek; [| discriminate].
        destruct (Nat.eqb ar (length vs)) eqn:El; [| discriminate]. apply Nat.eqb_eq in El.
        destruct (g vs) as [r0 |] eqn:Eg; simpl in H; [| discriminate]. injection H as <-.
        destruct (kprim_erase _ _ _ _ _ Ek Eg) as (g0 & Hip & Hg0).
        rewrite Hip.
        match goal with |- context [if ?b then _ else _] =>
          assert (Hb : b = true) by (apply Nat.eqb_eq; rewrite length_map; exact El); rewrite Hb end.
        rewrite Hg0. reflexivity.
    - intros u vs r H. cbn [capply] in H. cbn [apply_val]. unfold CEval.P in H. destruct vs as [| v vs].
      + inversion H; reflexivity.
      + destruct u; try discriminate. simpl erase. cbv beta iota.
        destruct (arity (iprog_of p) f) as [ar |]; [| discriminate].
        replace (app (map erase args) (map erase (v :: vs))) with (map erase (app args (v :: vs))) by apply map_app.
        rewrite length_map.
        destruct (Nat.ltb (length (app args (v :: vs))) ar).
        * inversion H; subst. reflexivity.
        * rinv H. rewrite firstn_map, (IHf _ _ _ E). simpl.
          rewrite skipn_map. apply (IHa _ _ _ H).
  Qed.

  Corollary ceval_decl_erase fuel c v :
    ceval_decl p cd fuel c = Ok v -> eval_decl P fuel c = Ok (erase v).
  Proof.
    unfold ceval_decl, eval_decl. simpl.
    destruct (match impurePrims c with Some _ => None | None => find_decl (prog_decls p) c end)
      as [[nm ps rt body | nm ps rt] |]; try discriminate.
    destruct ps.
    - intros H. destruct fuel; [discriminate |].
      apply (proj1 (ceval_erase (S fuel)) [] [] body v H).
    - intros H; inversion H; reflexivity.
  Qed.
End Erase.

(** The run of the checked interpreter gives the run of the interpreter. *)
Theorem ceval_prog_erase fuel p v :
  ceval_prog fuel p = Ok v -> eval_decl (iprog_of p) fuel (prog_entry p) = Ok (erase v).
Proof.
  unfold ceval_prog, ceval_program. intros H.
  unfold res_bind at 1 in H. destruct (ceval_values _ _ _ _); try discriminate.
  eapply ceval_decl_erase; eauto.
Qed.

(** ** Monotonicity in the fuel, determinism *)

Section Mono.
  Variables (p : program) (cd : cenv_data).

  Local Ltac lift IHc IHl IHf IHa :=
    repeat match goal with
    | H : ceval_code _ _ _ ?a ?b ?c = Ok _ |- context [ceval_code _ _ _ ?a ?b ?c] => rewrite (IHc _ _ _ _ H)
    | H : ceval_let _ _ _ ?a ?b ?c ?d = Ok _ |- context [ceval_let _ _ _ ?a ?b ?c ?d] => rewrite (IHl _ _ _ _ _ H)
    | H : ccall _ _ _ ?a ?b = Ok _ |- context [ccall _ _ _ ?a ?b] => rewrite (IHf _ _ _ H)
    | H : capply _ _ _ ?a ?b = Ok _ |- context [capply _ _ _ ?a ?b] => rewrite (IHa _ _ _ H)
    | |- context [res_bind (Ok _) _] => unfold res_bind at 1
    | H : res_bind ?x _ = Ok _ |- _ =>
      let E := fresh "E" in unfold res_bind at 1 in H; destruct x eqn:E; [| discriminate H | discriminate H]
    | H : (match ?x with _ => _ end) = Ok _ |- _ =>
      let E := fresh "E" in destruct x eqn:E; try discriminate H
    end.

  Theorem ceval_mono n : forall m, n <= m ->
    (forall ρ κ c v, ceval_code p cd n ρ κ c = Ok v -> ceval_code p cd m ρ κ c = Ok v) /\
    (forall ρ κ bt v w, ceval_let p cd n ρ κ bt v = Ok w -> ceval_let p cd m ρ κ bt v = Ok w) /\
    (forall f vs r, ccall p cd n f vs = Ok r -> ccall p cd m f vs = Ok r) /\
    (forall u vs r, capply p cd n u vs = Ok r -> capply p cd m u vs = Ok r).
  Proof.
    induction n as [| n IH]; intros m Hle; [repeat split; intros; discriminate |].
    destruct m as [| m]; [lia |].
    destruct (IH m ltac:(lia)) as (IHc & IHl & IHf & IHa).
    split; [| split; [| split]].
    - intros ρ κ c v H. destruct c; simpl in H |- *; lift IHc IHl IHf IHa; auto.
    - intros ρ κ bt v w H. destruct v; simpl in H |- *; lift IHc IHl IHf IHa; auto.
    - intros f vs r H. simpl in H |- *; lift IHc IHl IHf IHa; auto.
    - intros u vs r H. simpl in H |- *; lift IHc IHl IHf IHa; auto.
  Qed.

  Lemma ceval_code_det n1 n2 ρ κ c v1 v2 :
    ceval_code p cd n1 ρ κ c = Ok v1 -> ceval_code p cd n2 ρ κ c = Ok v2 -> v1 = v2.
  Proof.
    intros H1 H2.
    apply (proj1 (ceval_mono n1 (Nat.max n1 n2) ltac:(lia))) in H1.
    apply (proj1 (ceval_mono n2 (Nat.max n1 n2) ltac:(lia))) in H2.
    congruence.
  Qed.
End Mono.
