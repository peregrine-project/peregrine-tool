(** * The structure of the translated program

    [tr_facts] and [builtin_facts] (the facts about the output of
    [to_anf_tm] that the simulation uses) are proved from the definition of
    the translation, for every program that satisfies [wf_prog] and the
    decidable condition [tr_ok] below.

    [tr_ok] collects the facts that the translation does not check and that
    do not follow from it:
    * [gval_refs_in] for the bodies of the functions and of the values (a
      value refers only to values computed before it; this fails for values
      that refer to each other cyclically);
    * the arity of each builtin in the block is the arity of the builtin of
      the interpreter.
    It is computed from the globals ([anf_globals_of]), which are the globals
    that [to_anf_tm] allocates ([to_anf_globals]). *)

From Stdlib Require Import List NArith ZArith Bool Lia.
From MetaRocq.Utils Require Import bytestring.
From CertiRocq.LambdaANF Require Import term eval.
From Peregrine.lambdapure Require Import Syntax Eval ToANF CEval Correct Builtins.

Import ListNotations.
Local Open Scope bs_scope.
Local Open Scope list_scope.

Local Notation "x <- m ;; k" := (tbind m (fun x => k)) (at level 61, m at next level, right associativity).

(** ** The steps of [to_anf_tm], as separate definitions *)

Definition lfuns_tm : TM list_funs :=
  s <- fresh ;; l <- fresh ;; n <- fresh ;; st <- fresh ;; po <- fresh ;; rp <- fresh ;; pw <- fresh ;;
  is <- fresh ;; ig <- fresh ;; ia <- fresh ;;
  tret (mk_list_funs s l n st po rp pw is ig ia).

Definition has_body (d : decl) : bool := match decl_body d with Some _ => true | None => false end.

Definition inblock_of (p : program) : list string := closed_in_block (prog_decls p).

Definition paps_of (p : program) : list string :=
  dedup (flat_map (fun d => match decl_body d with Some b => code_paps b | None => [] end) (prog_decls p)).

Definition declared_of (p : program) : list string :=
  map decl_name (List.filter has_body (prog_decls p)).

Definition externs_of (p : program) : list string :=
  dedup (List.filter (fun n => negb (mem n (declared_of p)))
           (flat_map (fun d => match decl_body d with Some b => code_refs b | None => [] end) (prog_decls p))).

Definition fg_alloc (inblock paps : list string) (d : decl) : TM (string * ginfo) :=
  if is_closed d && negb (mem (decl_name d) inblock) then
    v <- fresh ;; tret (decl_name d, GVal v)
  else
    fv <- fresh ;;
    w <- (if Nat.leb 2 (decl_arity d) && mem (decl_name d) paps then fresh else tret fv) ;;
    tret (decl_name d, GFun fv (decl_arity d) w).

Definition eg_alloc (G0 : genv) (L : list_funs) (paps : list string) (n : string)
  : TM (list (string * ginfo)) :=
  match builtin_impl G0 L n with
  | Some (ar, _) =>
    fv <- fresh ;;
    w <- (if Nat.leb 2 ar && mem n paps then fresh else tret fv) ;;
    tret [(n, GFun fv ar w)]
  | None => tret []
  end.

(** The globals of the translation. *)
Definition anf_globals_tm (p : program) : TM (genv * list_funs) :=
  L <- lfuns_tm ;;
  fg <- tmap (fg_alloc (inblock_of p) (paps_of p)) (List.filter has_body (prog_decls p)) ;;
  eg <- tmap (eg_alloc (mk_genv [] (cd p)) L (paps_of p)) (externs_of p) ;;
  tret (mk_genv (fg ++ concat eg) (cd p), L).

Definition anf_globals_of (p : program) : option genv :=
  match anf_globals_tm p first_var with
  | inr ((G, _), _) => Some G
  | inl _ => None
  end.

(** ** The decidable condition *)

(** The values, in order, refer only to the values before them. *)
Fixpoint values_ok (G : genv) (ds : list decl) (vs bvs : list string) : bool :=
  match vs with
  | [] => true
  | c :: vs =>
    match find_decl ds c with
    | Some (Decl _ [] _ b) => gval_refs_in G bvs b
    | _ => false
    end && values_ok G ds vs (c :: bvs)
  end.

Definition tr_ok_G (p : program) (G : genv) : bool :=
  forallb (fun d => match d with
                   | Decl n _ _ b =>
                     match lookup (g_globals G) n with
                     | Some (GFun _ _ _) => gval_refs_in G [] b
                     | _ => true
                     end
                   | ExternDecl _ _ _ => true
                   end) (prog_decls p)
  && values_ok G (prog_decls p) (values_of p) []
  && forallb (fun '(n, gi) =>
                match gi with
                | GFun _ ar _ =>
                  match arity (CEval.P p) n with Some a => Nat.eqb a ar | None => false end
                | GVal _ => true
                end) (g_globals G).

Definition tr_ok (p : program) : bool :=
  match anf_globals_of p with Some G => tr_ok_G p G | None => false end.

(** ** Generic lemmas on the monad and on lists *)
Lemma NoDup_app_iff {A} (l1 l2 : list A) :
  NoDup (l1 ++ l2) <-> NoDup l1 /\ NoDup l2 /\ (forall a, In a l1 -> ~ In a l2) /\ (forall a, In a l2 -> ~ In a l1).
Proof.
  split.
  - intros H. split; [eapply NoDup_app_remove_r; exact H |]. split; [eapply NoDup_app_remove_l; exact H |].
    assert (Hd : forall a, In a l1 -> ~ In a l2).
    { induction l1 as [| x l1 IH]; simpl; [tauto |].
      inversion H as [| ? ? Hn Hnd]; subst. intros a [<- | Ha] Hb.
      - apply Hn. apply in_or_app. right. exact Hb.
      - exact (IH Hnd a Ha Hb). }
    split; [exact Hd |]. intros a Hb Ha. exact (Hd a Ha Hb).
  - intros (H1 & H2 & H3 & _). apply NoDup_app; assumption.
Qed.


Lemma tbind_inv {A B} (m : TM A) (f : A -> TM B) s b s' :
  tbind m f s = inr (b, s') -> exists a s1, m s = inr (a, s1) /\ f a s1 = inr (b, s').
Proof.
  unfold tbind. destruct (m s) as [e | [a s1]]; [discriminate | eauto].
Qed.

Lemma tret_inv {A} (a b : A) s s' : tret a s = inr (b, s') -> a = b /\ s = s'.
Proof. unfold tret. intros H. inversion H. auto. Qed.

Lemma fresh_inv s v s' : fresh s = inr (v, s') -> v = s /\ s' = Pos.succ s.
Proof. unfold fresh. intros H. inversion H. auto. Qed.

Lemma lookup_app {A} (l1 l2 : list (string * A)) k :
  lookup (l1 ++ l2) k = match lookup l1 k with Some a => Some a | None => lookup l2 k end.
Proof.
  induction l1 as [| [k' a'] l1 IH]; simpl; [reflexivity |].
  destruct (k =? k'); [reflexivity | exact IH].
Qed.

Lemma lookup_In {A} (l : list (string * A)) k a : lookup l k = Some a -> In (k, a) l.
Proof.
  induction l as [| [k0 a0] l IH]; simpl; [discriminate |].
  destruct (k =? k0) eqn:E; intros H.
  - inversion H; subst. left. f_equal. symmetry. apply bs_eqb_eq. exact E.
  - right. auto.
Qed.

Lemma lookup_None {A} (l : list (string * A)) k : ~ In k (map fst l) -> lookup l k = None.
Proof.
  induction l as [| [k0 a0] l IH]; simpl; [reflexivity |].
  intros Hn. destruct (k =? k0) eqn:E.
  - exfalso. apply Hn. left. symmetry. apply bs_eqb_eq. exact E.
  - apply IH. auto.
Qed.

Lemma lookup_In_nodup {A} (l : list (string * A)) k a :
  NoDup (map fst l) -> In (k, a) l -> lookup l k = Some a.
Proof.
  induction l as [| [k0 a0] l IH]; simpl; [tauto |].
  intros Hnd Hin. inversion Hnd as [| ? ? Hnin Hnd']; subst.
  destruct Hin as [E | Hin].
  - inversion E; subst. rewrite (proj2 (bs_eqb_eq k k) eq_refl). reflexivity.
  - destruct (k =? k0) eqn:E.
    + apply bs_eqb_eq in E. subst. exfalso. apply Hnin. apply in_map_iff. exists (k0, a). auto.
    + auto.
Qed.

Lemma mem_In s l : mem s l = true <-> In s l.
Proof.
  unfold mem. rewrite existsb_exists. split.
  - intros (x & Hx & E). apply bs_eqb_eq in E. subst. exact Hx.
  - intros H. exists s. split; [exact H | apply bs_eqb_eq; reflexivity].
Qed.

Lemma names_nodup_NoDup l : names_nodup l = true -> NoDup l.
Proof.
  induction l as [| x l IH]; simpl; [constructor |].
  intros H. apply andb_prop in H as [Hn H]. constructor; [| auto].
  intros Hin. apply (proj2 (mem_In x l)) in Hin. rewrite Hin in Hn. discriminate.
Qed.

Lemma dedup_In x l : In x (dedup l) <-> In x l.
Proof.
  induction l as [| y l IH]; simpl; [tauto |].
  destruct (mem y (dedup l)) eqn:E.
  - apply mem_In in E. rewrite IH. split; [auto | intros [<- | H]; [apply IH; exact E | exact H]].
  - simpl. rewrite IH. tauto.
Qed.

Lemma dedup_NoDup l : NoDup (dedup l).
Proof.
  induction l as [| y l IH]; simpl; [constructor |].
  destruct (mem y (dedup l)) eqn:E; [exact IH |].
  constructor; [| exact IH]. intros Hin. apply (proj2 (mem_In _ _)) in Hin. congruence.
Qed.

Lemma find_decl_In ds f d : find_decl ds f = Some d -> In d ds /\ decl_name d = f.
Proof.
  induction ds as [| d0 ds IH]; simpl; [discriminate |].
  destruct (decl_name d0 =? f) eqn:E; intros H.
  - inversion H; subst. split; [left; reflexivity | apply bs_eqb_eq; exact E].
  - destruct (IH H). auto.
Qed.

Lemma find_decl_nodup ds d :
  NoDup (map decl_name ds) -> In d ds -> find_decl ds (decl_name d) = Some d.
Proof.
  induction ds as [| d0 ds IH]; simpl; [tauto |].
  intros Hnd Hin. inversion Hnd as [| ? ? Hnin Hnd']; subst.
  destruct Hin as [<- | Hin].
  - rewrite (proj2 (bs_eqb_eq _ _) eq_refl). reflexivity.
  - destruct (decl_name d0 =? decl_name d) eqn:E.
    + apply bs_eqb_eq in E. exfalso. apply Hnin. rewrite E. apply in_map. exact Hin.
    + auto.
Qed.

Lemma find_find_decl ds n : find (fun d => decl_name d =? n) ds = find_decl ds n.
Proof. induction ds as [| d ds IH]; simpl; [reflexivity |]. destruct (decl_name d =? n); auto. Qed.

(** ** [find_def] in the block *)

Fixpoint fd_names (B : fundefs) : list var :=
  match B with Fcons f _ _ _ B => f :: fd_names B | Fnil => [] end.

Lemma find_def_names f (B : fundefs) d : find_def f B = Some d -> In f (fd_names B).
Proof.
  induction B as [g t xs e B IH |]; simpl; [| discriminate].
  destruct (M.elt_eq f g) as [-> | _]; [left; reflexivity | intros H; right; auto].
Qed.

Lemma find_def_some_names f (B : fundefs) : In f (fd_names B) -> exists t xs e, find_def f B = Some (t, xs, e).
Proof.
  induction B as [g t xs e B IH |]; simpl; [| tauto].
  destruct (M.elt_eq f g) as [-> | Hne]; [eauto |].
  intros [-> | H]; [congruence | auto].
Qed.

Lemma fd_names_app a b : fd_names (fundefs_app a b) = fd_names a ++ fd_names b.
Proof. induction a; simpl; congruence. Qed.

Lemma find_def_app f a b :
  find_def f (fundefs_app a b) = match find_def f a with Some d => Some d | None => find_def f b end.
Proof.
  induction a as [g t xs e a IH |]; simpl; [| reflexivity].
  destruct (M.elt_eq f g); [reflexivity | exact IH].
Qed.

Definition fl_name (x : var * fun_tag * list var * exp) : var :=
  let '(f, _, _, _) := x in f.

Lemma fd_names_of_list l : fd_names (fundefs_of_list l) = map fl_name l.
Proof. induction l as [| [[[f t] xs] e] l IH]; simpl; congruence. Qed.

Lemma find_def_of_list l f t xs e :
  NoDup (map fl_name l) -> In (f, t, xs, e) l -> find_def f (fundefs_of_list l) = Some (t, xs, e).
Proof.
  induction l as [| [[[g t'] xs'] e'] l IH]; simpl; [tauto |].
  intros Hnd Hin. inversion Hnd as [| ? ? Hnin Hnd']; subst.
  destruct Hin as [E | Hin].
  - inversion E; subst. destruct (M.elt_eq f f); [reflexivity | congruence].
  - destruct (M.elt_eq f g) as [-> | Hne].
    + exfalso. apply Hnin. apply in_map_iff. exists (g, t, xs, e). auto.
    + auto.
Qed.

Lemma find_def_of_list_None l f :
  ~ In f (map fl_name l) -> find_def f (fundefs_of_list l) = None.
Proof.
  induction l as [| [[[g t'] xs'] e'] l IH]; simpl; [reflexivity |].
  intros Hn. destruct (M.elt_eq f g) as [-> | Hne]; [exfalso; auto | auto].
Qed.

(** ** Variables of the globals *)

Definition gvars (gi : ginfo) : list var :=
  match gi with
  | GFun fv _ w => if Pos.eqb fv w then [fv] else [fv; w]
  | GVal x => [x]
  end.

Definition all_gvars (l : list (string * ginfo)) : list var := concat (map (fun e => gvars (snd e)) l).

(** [ranged s l s']: the variables of the globals [l] are distinct and
    allocated in [s .. s'), in order. *)
Inductive ranged : positive -> list (string * ginfo) -> positive -> Prop :=
| R_nil : forall s s', (s <= s')%positive -> ranged s [] s'
| R_cons : forall s e l s1 s',
    (s <= s1)%positive ->
    Forall (fun y => (s <= y)%positive /\ (y < s1)%positive) (gvars (snd e)) ->
    NoDup (gvars (snd e)) ->
    ranged s1 l s' -> ranged s (e :: l) s'.

Lemma ranged_le s l s' : ranged s l s' -> (s <= s')%positive.
Proof. induction 1; lia. Qed.

Lemma ranged_app s a s1 b s2 : ranged s a s1 -> ranged s1 b s2 -> ranged s (a ++ b) s2.
Proof.
  intros Ha Hb. induction Ha as [s s' Hle | s e l s1' s' Hle Hf Hnd Hr IH]; simpl.
  - revert Hb. inversion 1; subst.
    + constructor. lia.
    + econstructor; [| | eassumption | eassumption]; [lia |].
      eapply Forall_impl; [| eassumption]. simpl. intros; lia.
  - econstructor; eauto.
Qed.

Lemma ranged_vars s l s' : ranged s l s' ->
  NoDup (all_gvars l) /\ Forall (fun y => (s <= y)%positive /\ (y < s')%positive) (all_gvars l).
Proof.
  unfold all_gvars. induction 1 as [s s' Hle | s e l s1 s' Hle Hf Hnd Hr IH]; simpl.
  - split; constructor.
  - destruct IH as [IH1 IH2]. pose proof (ranged_le _ _ _ Hr) as Hle'. split.
    + apply NoDup_app; auto.
      * intros x Hx Hx'. rewrite Forall_forall in Hf, IH2.
        apply Hf in Hx. apply IH2 in Hx'. lia.
    + apply Forall_app. split.
      * eapply Forall_impl; [| exact Hf]. simpl; intros; lia.
      * eapply Forall_impl; [| exact IH2]. simpl; intros; lia.
Qed.

Lemma all_gvars_In l e x : In e l -> In x (gvars (snd e)) -> In x (all_gvars l).
Proof.
  intros He Hx. unfold all_gvars. apply in_concat. exists (gvars (snd e)). split; [| exact Hx].
  exact (in_map (fun e => gvars (snd e)) l e He).
Qed.

(** Two globals with a variable in common are the same. *)
Lemma gvars_unique l e1 e2 x :
  NoDup (all_gvars l) -> In e1 l -> In e2 l -> In x (gvars (snd e1)) -> In x (gvars (snd e2)) -> e1 = e2.
Proof.
  unfold all_gvars. induction l as [| e l IH]; simpl; [tauto |].
  intros Hnd H1 H2 Hx1 Hx2.
  pose proof Hnd as Hnd2. rewrite NoDup_app_iff in Hnd2. destruct Hnd2 as (_ & Hl & Hdis & _).
  destruct H1 as [<- | H1]; destruct H2 as [<- | H2]; auto.
  - exfalso. apply (Hdis x Hx1). apply in_concat. exists (gvars (snd e2)).
    split; [exact (in_map (fun e => gvars (snd e)) l e2 H2) | exact Hx2].
  - exfalso. apply (Hdis x Hx2). apply in_concat. exists (gvars (snd e1)).
    split; [exact (in_map (fun e => gvars (snd e)) l e1 H1) | exact Hx1].
Qed.

Lemma gvars_fv fv ar w : In fv (gvars (GFun fv ar w)).
Proof. simpl. destruct (Pos.eqb fv w); left; reflexivity. Qed.

Lemma gvars_w fv ar w : In w (gvars (GFun fv ar w)).
Proof.
  simpl. destruct (Pos.eqb fv w) eqn:E.
  - apply Pos.eqb_eq in E. subst. left. reflexivity.
  - right. left. reflexivity.
Qed.

Lemma gvars_GFun_inv x fv ar w : In x (gvars (GFun fv ar w)) -> x = fv \/ x = w.
Proof. simpl. destruct (Pos.eqb fv w); simpl; intuition. Qed.

(** ** The other steps of [to_anf_tm] *)

Definition fd_tr (G : genv) (p : program) (d : decl) : TM (list (var * fun_tag * list var * exp)) :=
  match d, lookup (g_globals G) (decl_name d) with
  | Decl n ps _ b, Some (GFun fv ar _) =>
    ps' <- tmap (fun _ => fresh) ps ;;
    e <- tr_code G (fold_left (fun σ '((x, bt), x') => with_enum (with_var σ x x') x bt) (combine ps ps') lenv0)
                   (mark_code (build_cenv (prog_inductives p)) (prog_decls p) b) ;;
    tret [(fv, ft ar, ps', e)]
  | _, _ => tret []
  end.

Definition bd_tr (G : genv) (L : list_funs) (x : string * ginfo) : TM (list (var * fun_tag * list var * exp)) :=
  let '(n, gi) := x in
  match gi, builtin_impl G L n with
  | GFun fv ar _, Some (_, mk) =>
    ps <- tmap (fun _ => fresh) (repeat tt ar) ;;
    e <- mk ps ;; tret [(fv, ft ar, ps, e)]
  | _, _ => tret []
  end.

Definition wr_tr (x : string * ginfo) : TM (list (var * fun_tag * list var * exp)) :=
  let '(n, gi) := x in
  match gi with
  | GFun fv ar w =>
    if negb (Pos.eqb fv w) then
      x1 <- fresh ;; e <- curried_body fv ar x1 ;; tret [(w, ft 1, [x1], e)]
    else tret []
  | GVal _ => tret []
  end.

Definition main_go (G : genv) (p : program) : list string -> TM exp :=
  fix main_go (vs : list string) : TM exp :=
  match vs with
  | [] =>
    match lookup (g_globals G) (prog_entry p) with
    | Some (GVal x) => tret (Ehalt x)
    | Some (GFun fv 0 _) => r <- fresh ;; tret (Eletapp r fv (ft 0) [] (Ehalt r))
    | Some (GFun fv (S ar) w) =>
      if Nat.eqb ar 0 || negb (Pos.eqb w fv) then tret (Ehalt w)
      else tfail "the entry is unknown"
    | _ => tfail "the entry is unknown"
    end
  | n :: vs =>
    match lookup (g_globals G) n, find (fun d => decl_name d =? n) (prog_decls p) with
    | Some (GVal x), Some (Decl _ [] _ b) =>
      tmp <- fresh ;; e <- tr_code G lenv0 (mark_code (build_cenv (prog_inductives p)) (prog_decls p) b) ;;
      rest <- main_go vs ;;
      tret (Efun (Fcons tmp (ft 0) [] e Fnil) (Eletapp x tmp (ft 0) [] rest))
    | _, _ => tfail (String.append "value without a declaration: " n)
    end
  end.

Definition G_of (p : program) (fg : list (string * ginfo)) (eg : list (list (string * ginfo))) : genv :=
  mk_genv (fg ++ concat eg) (cd p).

Lemma to_anf_tm_inv p s0 r s' :
  to_anf_tm p s0 = inr (r, s') ->
  exists L s1 fg s2 eg s3 fd s4 bd s5 wr s6 lf s7 ifn s8 main s9,
    lfuns_tm s0 = inr (L, s1) /\
    tmap (fg_alloc (inblock_of p) (paps_of p)) (List.filter has_body (prog_decls p)) s1 = inr (fg, s2) /\
    tmap (eg_alloc (mk_genv [] (cd p)) L (paps_of p)) (externs_of p) s2 = inr (eg, s3) /\
    tmap (fd_tr (G_of p fg eg) p) (prog_decls p) s3 = inr (fd, s4) /\
    tmap (bd_tr (G_of p fg eg) L) (concat eg) s4 = inr (bd, s5) /\
    tmap wr_tr (g_globals (G_of p fg eg)) s5 = inr (wr, s6) /\
    list_fundefs (G_of p fg eg) L s6 = inr (lf, s7) /\
    int_fundefs (G_of p fg eg) L s7 = inr (ifn, s8) /\
    main_go (G_of p fg eg) p (values_of p) s8 = inr (main, s9) /\
    snd (fst r) = Efun (fundefs_app (fundefs_of_list (concat fd ++ concat bd ++ concat wr))
                                    (fundefs_app lf ifn)) main.
Proof.
  intros H. unfold to_anf_tm in H. cbv zeta in H.
  apply tbind_inv in H as (L & s1 & E1 & H). cbv beta in H.
  apply tbind_inv in H as (fg & s2 & E2 & H). cbv beta in H.
  apply tbind_inv in H as (eg & s3 & E3 & H). cbv beta in H.
  apply tbind_inv in H as (fd & s4 & E4 & H). cbv beta in H.
  apply tbind_inv in H as (bd & s5 & E5 & H). cbv beta in H.
  apply tbind_inv in H as (wr & s6 & E6 & H). cbv beta in H.
  apply tbind_inv in H as (lf & s7 & E7 & H). cbv beta in H.
  apply tbind_inv in H as (ifn & s8 & E8 & H). cbv beta in H.
  apply tbind_inv in H as (main & s9 & E9 & H). cbv beta in H.
  apply tret_inv in H as [Hr _]. subst r.
  exists L, s1, fg, s2, eg, s3, fd, s4, bd, s5, wr, s6, lf, s7, ifn, s8, main, s9.
  split; [exact E1 |]. split; [exact E2 |]. split; [exact E3 |]. split; [exact E4 |].
  split; [exact E5 |]. split; [exact E6 |]. split; [exact E7 |]. split; [exact E8 |].
  split; [exact E9 | reflexivity].
Qed.

Lemma anf_globals_eq p s0 L s1 fg s2 eg s3 :
  s0 = first_var ->
  lfuns_tm s0 = inr (L, s1) ->
  tmap (fg_alloc (inblock_of p) (paps_of p)) (List.filter has_body (prog_decls p)) s1 = inr (fg, s2) ->
  tmap (eg_alloc (mk_genv [] (cd p)) L (paps_of p)) (externs_of p) s2 = inr (eg, s3) ->
  anf_globals_of p = Some (G_of p fg eg).
Proof.
  intros -> E1 E2 E3. unfold anf_globals_of, anf_globals_tm. unfold tbind at 1. rewrite E1.
  unfold tbind at 1. rewrite E2. unfold tbind at 1. rewrite E3. reflexivity.
Qed.

(** ** The allocation of the globals *)

Ltac tm_inv :=
  repeat match goal with
  | H : tbind _ _ _ = inr _ |- _ =>
      let a := fresh "a" in let s := fresh "s" in let E := fresh "E" in
      apply tbind_inv in H; destruct H as (a & s & E & H); cbv beta in H
  | H : fresh _ = inr _ |- _ => apply fresh_inv in H; destruct H as [? ?]; subst
  | H : tret _ _ = inr _ |- _ => apply tret_inv in H; destruct H as [? ?]; subst
  end.

Lemma lfuns_tm_inv s0 L s1 :
  lfuns_tm s0 = inr (L, s1) ->
  s1 = (s0 + 10)%positive /\
  [lf_snoc L; lf_len L; lf_nth L; lf_set L; lf_pop L; lf_rep L; lf_pow L; lf_isub L; lf_ineg L; lf_iadd L] =
  [s0; s0 + 1; s0 + 2; s0 + 3; s0 + 4; s0 + 5; s0 + 6; s0 + 7; s0 + 8; s0 + 9]%positive.
Proof.
  unfold lfuns_tm. intros H. tm_inv. simpl. split; [lia |].
  repeat (apply (f_equal2 (@cons positive)); [lia |]). reflexivity.
Qed.

Definition fg_spec (inb paps : list string) (d : decl) (e : string * ginfo) : Prop :=
  fst e = decl_name d /\
  match snd e with
  | GVal x => is_closed d && negb (mem (decl_name d) inb) = true
  | GFun fv ar w => is_closed d && negb (mem (decl_name d) inb) = false /\ ar = decl_arity d /\
                    (w = fv \/ (2 <= ar /\ w <> fv))
  end.

Ltac alloc_fin :=
  try solve [ reflexivity | assumption | lia | (left; reflexivity) | (right; split; [assumption | lia])
            | (repeat constructor; simpl; try tauto; lia)
            | (constructor; [simpl; intros [?H | []]; lia | constructor; [simpl; tauto | constructor]]) ].

Lemma fg_alloc_inv inb paps d s e s' :
  fg_alloc inb paps d s = inr (e, s') ->
  fg_spec inb paps d e /\ (s <= s')%positive /\
  Forall (fun y => (s <= y)%positive /\ (y < s')%positive) (gvars (snd e)) /\ NoDup (gvars (snd e)).
Proof.
  unfold fg_alloc. destruct (is_closed d && negb (mem (decl_name d) inb)) eqn:Ec; intros H.
  - tm_inv. unfold fg_spec. simpl. rewrite Ec. repeat split; alloc_fin.
  - apply tbind_inv in H as (fv & s1 & E1 & H). cbv beta in H. apply fresh_inv in E1 as [? ?]; subst.
    apply tbind_inv in H as (w & s2 & E2 & H). cbv beta in H. apply tret_inv in H as [<- ->].
    destruct (Nat.leb 2 (decl_arity d) && mem (decl_name d) paps) eqn:Ea.
    + apply fresh_inv in E2 as [? ?]; subst.
      apply andb_prop in Ea as [Ea _]. apply Nat.leb_le in Ea.
      assert (Hne : Pos.eqb s (Pos.succ s) = false) by (apply Pos.eqb_neq; lia).
      unfold fg_spec. simpl. rewrite Ec, Hne. repeat split; alloc_fin.
    + apply tret_inv in E2 as [? ?]; subst. idtac.
      unfold fg_spec. simpl. rewrite Ec, ?Pos.eqb_refl. repeat split; alloc_fin.
Qed.

Lemma fg_tmap_inv inb paps l s r s' :
  tmap (fg_alloc inb paps) l s = inr (r, s') ->
  ranged s r s' /\ Forall2 (fg_spec inb paps) l r.
Proof.
  revert s r s'. induction l as [| d l IH]; intros s r s' H; simpl in H.
  - apply tret_inv in H as [<- ->]. split; constructor. lia.
  - apply tbind_inv in H as (e & s1 & E1 & H). cbv beta in H.
    apply tbind_inv in H as (r' & s2 & E2 & H). cbv beta in H.
    apply tret_inv in H as [<- ->].
    destruct (fg_alloc_inv _ _ _ _ _ _ E1) as (Hs & Hle & Hf & Hnd).
    destruct (IH _ _ _ E2) as [Hr HF].
    split; [econstructor; eauto | constructor; auto].
Qed.

Definition eg_spec (G0 : genv) (L : list_funs) (l : list string) (e : string * ginfo) : Prop :=
  In (fst e) l /\
  exists fv ar w mk, snd e = GFun fv ar w /\ builtin_impl G0 L (fst e) = Some (ar, mk) /\
                     (w = fv \/ (2 <= ar /\ w <> fv)).

Lemma eg_tmap_inv G0 L paps l s r s' :
  tmap (eg_alloc G0 L paps) l s = inr (r, s') ->
  ranged s (concat r) s' /\ Forall (eg_spec G0 L l) (concat r).
Proof.
  revert s r s'. induction l as [| n l IH]; intros s r s' H; simpl in H.
  - apply tret_inv in H as [<- ->]. split; constructor. lia.
  - apply tbind_inv in H as (e & s1 & E1 & H). cbv beta in H.
    apply tbind_inv in H as (r' & s2 & E2 & H). cbv beta in H.
    apply tret_inv in H as [<- ->].
    destruct (IH _ _ _ E2) as [Hr HF].
    assert (HF' : Forall (eg_spec G0 L (n :: l)) (concat r')).
    { eapply Forall_impl; [| exact HF]. intros e' (Hin & Hx). split; [right; exact Hin | exact Hx]. }
    simpl. unfold eg_alloc in E1.
    destruct (builtin_impl G0 L n) as [[ar mk] |] eqn:Eb.
    + apply tbind_inv in E1 as (fv & s3 & E3 & E1). cbv beta in E1. apply fresh_inv in E3 as [? ?]; subst.
      apply tbind_inv in E1 as (w & s4 & E4 & E1). cbv beta in E1. apply tret_inv in E1 as [<- ->].
      destruct (Nat.leb 2 ar && mem n paps) eqn:Ea.
      * apply fresh_inv in E4 as [? ?]; subst.
        apply andb_prop in Ea as [Ea _]. apply Nat.leb_le in Ea.
        assert (Hne : Pos.eqb s (Pos.succ s) = false) by (apply Pos.eqb_neq; lia).
        split.
        -- econstructor; [| | | exact Hr]; simpl; rewrite ?Hne; try lia.
           ++ repeat constructor; lia.
           ++ constructor; [simpl; intros [H | []]; lia |]. constructor; [simpl; tauto | constructor].
        -- constructor; [| exact HF']. split; [left; reflexivity |].
           do 4 eexists. split; [reflexivity |]. split; [exact Eb |]. right. split; [exact Ea | lia].
      * apply tret_inv in E4 as [? ?]; subst.
        split.
        -- econstructor; [| | | exact Hr]; simpl; rewrite ?Pos.eqb_refl; try lia.
           ++ repeat constructor; lia.
           ++ repeat constructor; simpl; tauto.
        -- constructor; [| exact HF']. split; [left; reflexivity |].
           do 4 eexists. split; [reflexivity |]. split; [exact Eb |]. left. reflexivity.
    + apply tret_inv in E1 as [<- ->]. simpl. split; [exact Hr | exact HF'].
Qed.

(** ** The other functions of the block *)

Ltac tm_inv_pairs H :=
  repeat (apply tbind_inv in H; let a := fresh "a" in let s := fresh "s" in let E := fresh "E" in
          destruct H as (a & s & E & H); cbv beta in H;
          try (match type of H with context [match ?x with (_, _) => _ end] => destruct x end)).

Lemma list_fundefs_names G L s lf s' :
  list_fundefs G L s = inr (lf, s') ->
  fd_names lf = [lf_snoc L; lf_len L; lf_nth L; lf_set L; lf_pop L; lf_rep L; lf_pow L].
Proof.
  unfold list_fundefs. cbv zeta. intros H. tm_inv_pairs H.
  apply tret_inv in H as [<- _]. reflexivity.
Qed.

Lemma int_fundefs_names G L s ifn s' :
  int_fundefs G L s = inr (ifn, s') -> fd_names ifn = [lf_isub L; lf_ineg L; lf_iadd L].
Proof.
  unfold int_fundefs. intros H. tm_inv_pairs H.
  apply tret_inv in H as [<- _]. reflexivity.
Qed.

(** The curried wrapper. *)
Lemma cur_body_go fv n : forall k acc s b s',
  Forall (fun y => (y < s)%positive) (fv :: acc) -> NoDup (fv :: acc) ->
  (fix go (k : nat) (acc : list var) : TM exp :=
     match k with
     | O => r <- fresh ;; tret (Eletapp r fv (ft n) (rev acc) (Ehalt r))
     | S k =>
       g <- fresh ;; x <- fresh ;; b <- go k (x :: acc) ;;
       tret (Efun (Fcons g (ft 1) [x] b Fnil) (Ehalt g))
     end) k acc s = inr (b, s') ->
  cur_go fv n k acc b.
Proof.
  induction k as [| k IH]; intros acc s b s' Hlt Hnd H.
  - tm_inv. constructor.
  - apply tbind_inv in H as (g & s1 & E1 & H). cbv beta in H. apply fresh_inv in E1 as [-> ->].
    apply tbind_inv in H as (x & s2 & E2 & H). cbv beta in H. apply fresh_inv in E2 as [-> ->].
    apply tbind_inv in H as (b' & s3 & E3 & H). cbv beta in H. apply tret_inv in H as [<- ->].
    rewrite Forall_forall in Hlt.
    constructor.
    + eapply IH; [| | exact E3].
      * apply Forall_forall. intros y [<- | [<- | Hy]]; [specialize (Hlt fv (or_introl eq_refl)); lia | lia |].
        specialize (Hlt y (or_intror Hy)). lia.
      * inversion Hnd as [| ? ? Hn1 Hnd1]; subst.
        constructor; [| constructor; [| exact Hnd1]].
        -- intros [E | Hin]; [specialize (Hlt fv (or_introl eq_refl)); lia |].
           specialize (Hlt fv (or_introl eq_refl)). exfalso. apply Hn1. exact Hin.
        -- intros Hin. specialize (Hlt (Pos.succ s) (or_intror Hin)). lia.
    + inversion Hnd as [| ? ? Hn1 Hnd1]; subst.
      constructor; [| constructor; [| constructor; [exact Hn1 | exact Hnd1]]].
      * intros [E | [E | Hin]]; [lia | |].
        -- specialize (Hlt fv (or_introl eq_refl)). lia.
        -- specialize (Hlt s (or_intror Hin)). lia.
      * intros [E | Hin].
        -- specialize (Hlt fv (or_introl eq_refl)). lia.
        -- specialize (Hlt (Pos.succ s) (or_intror Hin)). lia.
Qed.

Lemma curried_body_cur_go fv n x1 s b s' :
  (fv < x1)%positive -> (x1 < s)%positive ->
  curried_body fv n x1 s = inr (b, s') -> cur_go fv n (n - 1) [x1] b.
Proof.
  intros H1 H2 H. unfold curried_body in H. eapply cur_body_go; [| | exact H].
  - repeat constructor; lia.
  - constructor; [simpl; intros [E | []]; lia | constructor; [simpl; tauto | constructor]].
Qed.

(** [mark_code] is the identity under [marks_noop]. *)
Lemma mark_enums_noop h : forall c, marks_noop h c = true -> mark_enums h c = c.
Proof.
  fix IH 1. intros c H. destruct c; cbn [marks_noop] in H; cbn [mark_enums].
  - destruct bt as [t | i t].
    + apply andb_prop in H as [H1 H2]. rewrite (IH c H2).
      destruct (small_lit v); [| reflexivity].
      destruct (lookupN h x); [discriminate H1 | reflexivity].
    + rewrite (IH c H). reflexivity.
  - apply andb_prop in H as [H1 H2]. rewrite (IH c1 H1), (IH c2 H2). reflexivity.
  - reflexivity.
  - f_equal. revert H. clear - IH. revert alts. fix IHl 1. intros [| [a k] l] Hl; [reflexivity |].
    apply andb_prop in Hl as [Hk Hl]. cbn [map]. rewrite (IH k Hk), (IHl l Hl). reflexivity.
  - reflexivity.
  - reflexivity.
  - rewrite (IH c H). reflexivity.
  - rewrite (IH c H). reflexivity.
Qed.

(** The arity of a builtin does not depend on the globals. *)
Lemma scalar_builtin_ar G G' f :
  option_map fst (scalar_builtin G f) = option_map fst (scalar_builtin G' f).
Proof.
  unfold scalar_builtin. cbv zeta.
  repeat (destruct (f =? _); [reflexivity |]).
  generalize uint_widths as l. induction l as [| [ty w] l IHl]; [reflexivity |].
  cbn - [String.eqb String.prefix String.substring String.length String.append].
  destruct (f =? _); [reflexivity |].
  destruct (String.prefix _ f); [| exact IHl].
  repeat (destruct (_ =? _); [reflexivity |]). exact IHl.
Qed.

Lemma array_builtin_ar G G' L L' f :
  option_map fst (array_builtin G L f) = option_map fst (array_builtin G' L' f).
Proof.
  unfold array_builtin. cbv zeta. repeat (destruct (f =? _); [reflexivity |]). reflexivity.
Qed.

Lemma int_builtin_ar G G' L L' f :
  option_map fst (int_builtin G L f) = option_map fst (int_builtin G' L' f).
Proof.
  unfold int_builtin. cbv zeta. repeat (destruct (f =? _); [reflexivity |]). reflexivity.
Qed.

Lemma builtin_impl_ar G G' L L' f :
  option_map fst (builtin_impl G L f) = option_map fst (builtin_impl G' L' f).
Proof.
  unfold builtin_impl.
  pose proof (scalar_builtin_ar G G' f) as H1.
  destruct (scalar_builtin G f) as [b |], (scalar_builtin G' f) as [b' |]; try discriminate H1; [exact H1 |].
  pose proof (array_builtin_ar G G' L L' f) as H2.
  destruct (array_builtin G L f) as [b |], (array_builtin G' L' f) as [b' |]; try discriminate H2; [exact H2 |].
  apply int_builtin_ar.
Qed.

Lemma builtin_impl_some G G' L L' f ar mk :
  builtin_impl G L f = Some (ar, mk) -> exists mk', builtin_impl G' L' f = Some (ar, mk').
Proof.
  intros H. pose proof (builtin_impl_ar G G' L L' f) as E. rewrite H in E.
  destruct (builtin_impl G' L' f) as [[ar' mk'] |]; [| discriminate E].
  injection E as <-. eauto.
Qed.

(** ** Lists *)

Lemma Forall2_In_l {A B} (R : A -> B -> Prop) l r a :
  Forall2 R l r -> In a l -> exists b, In b r /\ R a b.
Proof.
  induction 1 as [| x y l r Hxy HF IH]; [intros [] |].
  intros [<- | Ha]; [exists y; split; [left |]; auto |].
  destruct (IH Ha) as (b & Hb & Hr). exists b. split; [right |]; auto.
Qed.

Lemma Forall2_In_r {A B} (R : A -> B -> Prop) l r b :
  Forall2 R l r -> In b r -> exists a, In a l /\ R a b.
Proof.
  induction 1 as [| x y l r Hxy HF IH]; [intros [] |].
  intros [<- | Hb]; [exists x; split; [left |]; auto |].
  destruct (IH Hb) as (a & Ha & Hr). exists a. split; [right |]; auto.
Qed.

Lemma NoDup_map_filter {A B} (g : A -> B) (f : A -> bool) l :
  NoDup (map g l) -> NoDup (map g (List.filter f l)).
Proof.
  induction l as [| a l IH]; simpl; [constructor |].
  intros Hnd. inversion Hnd as [| ? ? Hn Hnd']; subst.
  destruct (f a); simpl; [| auto].
  constructor; [| auto]. intros Hin. apply Hn.
  apply in_map_iff in Hin as (x & <- & Hx). apply filter_In in Hx as [Hx _]. apply in_map. exact Hx.
Qed.

Lemma eg_tmap_names G0 L paps l s r s' :
  tmap (eg_alloc G0 L paps) l s = inr (r, s') -> NoDup l -> NoDup (map fst (concat r)).
Proof.
  revert s r s'. induction l as [| n l IH]; intros s r s' H Hnd; simpl in H.
  - apply tret_inv in H as [<- ->]. constructor.
  - apply tbind_inv in H as (e & s1 & E1 & H). cbv beta in H.
    apply tbind_inv in H as (r' & s2 & E2 & H). cbv beta in H.
    apply tret_inv in H as [<- ->].
    inversion Hnd as [| ? ? Hn Hnd']; subst.
    pose proof (IH _ _ _ E2 Hnd') as IH'.
    pose proof (proj2 (eg_tmap_inv _ _ _ _ _ _ _ E2)) as HF.
    simpl. unfold eg_alloc in E1.
    destruct (builtin_impl G0 L n) as [[ar mk] |].
    + tm_inv. destruct (Nat.leb 2 ar && mem n paps); tm_inv; simpl; constructor; auto;
        intros Hin; apply in_map_iff in Hin as (e & Ee & He); rewrite Forall_forall in HF;
        apply HF in He as [He _]; rewrite Ee in He; auto.
    + tm_inv. exact IH'.
Qed.

(** ** The bodies of the builtins allocate fresh variables *)

Ltac mono_b :=
  repeat first
    [ assumption
    | apply mono_tret | apply mono_fresh | apply mono_tfail | apply mono_opt
    | apply mono_tbind; [ | intros ? ]
    | apply mono_tmap; intros ?
    | progress cbv beta zeta
    | progress unfold binop, masked, mask1, nat_sub, nat_pred, nat_gcd, nat_log2, bool_tags, enum_tag, get_ctor,
                      int_tags, case_int, mk_of, mk_negs, p2, lit1, succ, call, halt_prim, bconst
    | match goal with
      | |- mono (match ?x with _ => _ end) => destruct x
      | |- mono (if ?x then _ else _) => destruct x
      | |- mono (match ?x with _ => _ end _) => destruct x
      end ].

Lemma mono_scalar_builtin G f ar mk ps : scalar_builtin G f = Some (ar, mk) -> mono (mk ps).
Proof.
  unfold scalar_builtin. cbv zeta.
  repeat (destruct (f =? _); [intros H; injection H as <- <-; mono_b |]).
  generalize uint_widths as l. induction l as [| [ty w] l IHl]; [discriminate |].
  cbn - [String.eqb String.prefix String.substring String.length String.append].
  destruct (f =? _); [intros H; injection H as <- <-; mono_b |].
  destruct (String.prefix _ f); [| exact IHl].
  repeat (destruct (_ =? _); [intros H; injection H as <- <-; mono_b |]). exact IHl.
Qed.

Lemma mono_array_builtin G L f ar mk ps : array_builtin G L f = Some (ar, mk) -> mono (mk ps).
Proof.
  unfold array_builtin. cbv zeta.
  repeat (destruct (f =? _); [intros H; injection H as <- <-; mono_b |]). discriminate.
Qed.

Lemma mono_int_builtin G L f ar mk ps : int_builtin G L f = Some (ar, mk) -> mono (mk ps).
Proof.
  unfold int_builtin. cbv zeta.
  repeat (destruct (f =? _); [intros H; injection H as <- <-; mono_b |]). discriminate.
Qed.

Lemma mono_builtin_impl G L f ar mk ps : builtin_impl G L f = Some (ar, mk) -> mono (mk ps).
Proof.
  unfold builtin_impl.
  destruct (scalar_builtin G f) as [[a m] |] eqn:E1; [intros H; injection H as <- <-; eapply mono_scalar_builtin; exact E1 |].
  destruct (array_builtin G L f) as [[a m] |] eqn:E2; [intros H; injection H as <- <-; eapply mono_array_builtin; exact E2 |].
  apply mono_int_builtin.
Qed.

Lemma mono_curried_body fv n x1 : mono (curried_body fv n x1).
Proof.
  unfold curried_body. generalize (n - 1) as k, [x1] as acc.
  induction k as [| k IH]; intros acc; mono_b. apply IH.
Qed.

Ltac mono_s :=
  repeat match goal with
  | |- mono (tbind _ _) => apply mono_tbind; [| intros ?]
  | |- mono (tret _) => apply mono_tret
  | |- mono fresh => apply mono_fresh
  | |- mono (tfail _) => apply mono_tfail
  | |- mono (opt_to_tm _ _) => apply mono_opt
  | |- mono (tmap _ _) => apply mono_tmap; intros ?
  | |- mono (match ?x with _ => _ end) => destruct x
  | |- mono (if ?x then _ else _) => destruct x
  | |- mono (get_ctor _ _) => unfold get_ctor
  | |- mono (bool_tags _) => unfold bool_tags
  | |- mono (enum_tag _ _ _) => unfold enum_tag
  | |- mono (int_tags _) => unfold int_tags
  | |- mono (lit1 _) => unfold lit1
  | |- mono (p2 _ _ _ _) => unfold p2
  | |- mono (succ _ _) => unfold succ
  | |- mono (call _ _ _) => unfold call
  | |- mono (mk_of _ _) => unfold mk_of
  | |- mono (mk_negs _ _) => unfold mk_negs
  | |- mono (case_int _ _ _ _) => unfold case_int
  | |- mono ((fun _ => _) _) => cbv beta
  | |- mono (let _ := _ in _) => cbv zeta
  end.
Lemma mono_list_fundefs G L : mono (list_fundefs G L).
Proof. unfold list_fundefs. mono_s. Qed.

Lemma mono_int_fundefs G L : mono (int_fundefs G L).
Proof.
  unfold int_fundefs, int_subnn_body, int_negof_body, int_add_body, case_int, int_tags, mk_of, mk_negs, p2, lit1, succ, call.
  mono_s.
Qed.

(** ** The steps after the globals *)

Section Steps.
  Variables (G : genv) (p : program) (L : list_funs) (slo : positive).

  Definition fd_spec (d : decl) (l : list (var * fun_tag * list var * exp)) : Prop :=
    match d, lookup (g_globals G) (decl_name d) with
    | Decl n ps _ b, Some (GFun fv ar _) =>
      exists ps' sa sb e sc,
        (slo <= sa)%positive /\ l = [(fv, ft ar, ps', e)] /\
        tmap (fun _ => fresh) ps sa = inr (ps', sb) /\
        tr_code G (jp_lenv lenv0 ps ps') (mark_code (build_cenv (prog_inductives p)) (prog_decls p) b) sb
          = inr (e, sc)
    | _, _ => l = []
    end.

  Lemma mono_fd_tr d : mono (fd_tr G p d).
  Proof.
    unfold fd_tr. destruct d; [| apply mono_tret].
    destruct (lookup _ _) as [[] |]; try apply mono_tret.
    apply mono_tbind; [apply mono_tmap; intros; apply mono_fresh | intros ps'].
    apply mono_tbind; [apply mono_tr_code | intros; apply mono_tret].
  Qed.

  Lemma fd_tmap_inv : forall l s r s',
    (slo <= s)%positive -> tmap (fd_tr G p) l s = inr (r, s') -> Forall2 fd_spec l r.
  Proof.
    induction l as [| d l IH]; intros s r s' Hs H; simpl in H.
    - apply tret_inv in H as [<- ->]. constructor.
    - apply tbind_inv in H as (e & s1 & E1 & H). cbv beta in H.
      apply tbind_inv in H as (r' & s2 & E2 & H). cbv beta in H.
      apply tret_inv in H as [<- ->].
      pose proof (mono_fd_tr d _ _ _ E1) as Hm.
      constructor; [| eapply IH; [| exact E2]; lia].
      unfold fd_spec. unfold fd_tr in E1.
      destruct d as [n ps rt b | n ps rt]; [| apply tret_inv in E1 as [<- _]; reflexivity].
      destruct (lookup (g_globals G) (decl_name (Decl n ps rt b))) as [[fv ar w | x] |];
        try (apply tret_inv in E1 as [<- _]; reflexivity).
      apply tbind_inv in E1 as (ps' & sa & Ea & E1). cbv beta in E1.
      apply tbind_inv in E1 as (e' & sb & Eb & E1). cbv beta in E1. apply tret_inv in E1 as [<- _].
      exists ps', s, sa, e', sb. auto.
  Qed.

  Definition bd_spec (x : string * ginfo) (l : list (var * fun_tag * list var * exp)) : Prop :=
    match x with
    | (n, GFun fv ar _) =>
      match builtin_impl G L n with
      | Some (_, mk) =>
        exists ps sa sb b sc, (slo <= sa)%positive /\ l = [(fv, ft ar, ps, b)] /\
          tmap (fun _ => fresh) (repeat tt ar) sa = inr (ps, sb) /\ mk ps sb = inr (b, sc)
      | None => l = []
      end
    | _ => l = []
    end.

  Lemma mono_bd_tr x : mono (bd_tr G L x).
  Proof.
    unfold bd_tr. destruct x as [n [fv ar w | x]]; [| apply mono_tret].
    destruct (builtin_impl G L n) as [[ar' mk] |] eqn:Eb; [| apply mono_tret].
    apply mono_tbind; [apply mono_tmap; intros; apply mono_fresh | intros ps].
    apply mono_tbind; [eapply mono_builtin_impl; exact Eb | intros; apply mono_tret].
  Qed.

  Lemma bd_tmap_inv : forall l s r s',
    (slo <= s)%positive -> tmap (bd_tr G L) l s = inr (r, s') -> Forall2 bd_spec l r.
  Proof.
    induction l as [| x l IH]; intros s r s' Hs H; simpl in H.
    - apply tret_inv in H as [<- ->]. constructor.
    - apply tbind_inv in H as (e & s1 & E1 & H). cbv beta in H.
      apply tbind_inv in H as (r' & s2 & E2 & H). cbv beta in H.
      apply tret_inv in H as [<- ->].
      pose proof (mono_bd_tr x _ _ _ E1) as Hm.
      constructor; [| eapply IH; [| exact E2]; lia].
      unfold bd_tr in E1. unfold bd_spec. destruct x as [n gi].
      destruct gi as [fv ar w | x]; [| apply tret_inv in E1 as [<- _]; reflexivity].
      destruct (builtin_impl G L n) as [[ar' mk] |]; [| apply tret_inv in E1 as [<- _]; reflexivity].
      apply tbind_inv in E1 as (ps & sa & Ea & E1). cbv beta in E1.
      apply tbind_inv in E1 as (b & sb & Eb & E1). cbv beta in E1. apply tret_inv in E1 as [<- _].
      exists ps, s, sa, b, sb. auto.
  Qed.

  Definition wr_spec (x : string * ginfo) (l : list (var * fun_tag * list var * exp)) : Prop :=
    match x with
    | (_, GFun fv ar w) =>
      if negb (Pos.eqb fv w) then
        exists sa b sb, (slo <= sa)%positive /\ l = [(w, ft 1, [sa], b)] /\
                        curried_body fv ar sa (Pos.succ sa) = inr (b, sb)
      else l = []
    | _ => l = []
    end.

  Lemma mono_wr_tr x : mono (wr_tr x).
  Proof.
    unfold wr_tr. destruct x as [n [fv ar w | x]]; [| apply mono_tret].
    destruct (negb (Pos.eqb fv w)); [| apply mono_tret].
    apply mono_tbind; [apply mono_fresh | intros x1].
    apply mono_tbind; [apply mono_curried_body | intros; apply mono_tret].
  Qed.

  Lemma wr_tmap_inv : forall l s r s',
    (slo <= s)%positive -> tmap wr_tr l s = inr (r, s') -> Forall2 wr_spec l r.
  Proof.
    induction l as [| x l IH]; intros s r s' Hs H; simpl in H.
    - apply tret_inv in H as [<- ->]. constructor.
    - apply tbind_inv in H as (e & s1 & E1 & H). cbv beta in H.
      apply tbind_inv in H as (r' & s2 & E2 & H). cbv beta in H.
      apply tret_inv in H as [<- ->].
      pose proof (mono_wr_tr x _ _ _ E1) as Hm.
      constructor; [| eapply IH; [| exact E2]; lia].
      unfold wr_tr in E1. unfold wr_spec. destruct x as [n gi].
      destruct gi as [fv ar w | x]; [| apply tret_inv in E1 as [<- _]; reflexivity].
      destruct (negb (Pos.eqb fv w)); [| apply tret_inv in E1 as [<- _]; reflexivity].
      apply tbind_inv in E1 as (x1 & sa & Ea & E1). cbv beta in E1. apply fresh_inv in Ea as [? ?]; subst.
      apply tbind_inv in E1 as (b & sb & Eb & E1). cbv beta in E1. apply tret_inv in E1 as [<- _].
      exists s, b, sb. auto.
  Qed.
End Steps.

Lemma fg_spec_names inb paps l r : Forall2 (fg_spec inb paps) l r -> map fst r = map decl_name l.
Proof.
  intros HF. induction HF as [| d e l' r' Hs HF IH]; [reflexivity |].
  destruct Hs as [He _]. simpl. rewrite He, IH. reflexivity.
Qed.

(** ** Well-formedness *)

Section Wf.
  Variable p : program.
  Hypothesis Hwf : wf_prog p = true.

  Lemma wf_names : NoDup (map decl_name (prog_decls p)).
  Proof.
    unfold wf_prog in Hwf. repeat (apply andb_prop in Hwf as [Hwf ?]). apply names_nodup_NoDup. assumption.
  Qed.

  Lemma wf_decl d : In d (prog_decls p) -> decl_wf (build_cenv (prog_inductives p)) (prog_decls p) d = true.
  Proof.
    unfold wf_prog in Hwf. apply andb_prop in Hwf as [Hwf _]. apply andb_prop in Hwf as [_ Hwf].
    rewrite forallb_forall in Hwf. apply Hwf.
  Qed.

  Lemma wf_noprim n ps rt b : In (Decl n ps rt b) (prog_decls p) -> impurePrims n = None.
  Proof.
    intros H. apply wf_decl in H. cbn [decl_wf] in H. apply andb_prop in H as [H _].
    destruct (impurePrims n); [discriminate H | reflexivity].
  Qed.

  Lemma wf_mark n ps rt b : In (Decl n ps rt b) (prog_decls p) ->
    mark_code (build_cenv (prog_inductives p)) (prog_decls p) b = b.
  Proof.
    intros H. apply wf_decl in H. cbn [decl_wf] in H. apply andb_prop in H as [_ H].
    unfold mark_code. apply mark_enums_noop. exact H.
  Qed.

  Lemma wf_ip_decl d : In d (prog_decls p) -> has_body d = true ->
    ip_decl (CEval.P p) (decl_name d) = Some d.
  Proof.
    intros Hin Hb. destruct d as [n ps rt b | n ps rt]; [| discriminate Hb].
    unfold CEval.P, iprog_of. cbn [ip_decl decl_name]. rewrite (wf_noprim n ps rt b Hin).
    exact (find_decl_nodup _ _ wf_names Hin).
  Qed.

  Lemma ip_decl_inv f d : ip_decl (CEval.P p) f = Some d ->
    impurePrims f = None /\ In d (prog_decls p) /\ decl_name d = f.
  Proof.
    unfold CEval.P, iprog_of. cbn [ip_decl].
    destruct (impurePrims f); [discriminate |]. intros H. apply find_decl_In in H. tauto.
  Qed.
End Wf.

(** ** The structure *)

Section Structure.
  Variables (p : program) (L : list_funs) (s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 : positive)
            (fg : list (string * ginfo)) (eg : list (list (string * ginfo)))
            (fd bd wr : list (list (var * fun_tag * list var * exp))) (lf ifn : fundefs) (main : exp).

  Local Notation G := (G_of p fg eg).
  Local Notation ds := (prog_decls p).
  Local Notation B := (fundefs_app (fundefs_of_list (concat fd ++ concat bd ++ concat wr)) (fundefs_app lf ifn)).

  Hypothesis Hwf : wf_prog p = true.
  Hypothesis Hok : tr_ok_G p G = true.
  Hypothesis E1 : lfuns_tm s0 = inr (L, s1).
  Hypothesis E2 : tmap (fg_alloc (inblock_of p) (paps_of p)) (List.filter has_body ds) s1 = inr (fg, s2).
  Hypothesis E3 : tmap (eg_alloc (mk_genv [] (cd p)) L (paps_of p)) (externs_of p) s2 = inr (eg, s3).
  Hypothesis E4 : tmap (fd_tr G p) ds s3 = inr (fd, s4).
  Hypothesis E5 : tmap (bd_tr G L) (concat eg) s4 = inr (bd, s5).
  Hypothesis E6 : tmap wr_tr (g_globals G) s5 = inr (wr, s6).
  Hypothesis E7 : list_fundefs G L s6 = inr (lf, s7).
  Hypothesis E8 : int_fundefs G L s7 = inr (ifn, s8).
  Hypothesis E9 : main_go G p (values_of p) s8 = inr (main, s9).

  Lemma HGg : g_globals G = fg ++ concat eg.
  Proof. reflexivity. Qed.

  Lemma Hfg : ranged s1 fg s2 /\ Forall2 (fg_spec (inblock_of p) (paps_of p)) (List.filter has_body ds) fg.
  Proof. exact (fg_tmap_inv _ _ _ _ _ _ E2). Qed.

  Lemma Heg : ranged s2 (concat eg) s3 /\ Forall (eg_spec (mk_genv [] (cd p)) L (externs_of p)) (concat eg).
  Proof. exact (eg_tmap_inv _ _ _ _ _ _ _ E3). Qed.

  Lemma Hranged : ranged s1 (g_globals G) s3.
  Proof. rewrite HGg. eapply ranged_app; [apply Hfg | apply Heg]. Qed.

  Lemma Hvars : NoDup (all_gvars (g_globals G)) /\
                Forall (fun y => (s1 <= y)%positive /\ (y < s3)%positive) (all_gvars (g_globals G)).
  Proof. exact (ranged_vars _ _ _ Hranged). Qed.

  Lemma gvar_bound e x : In e (g_globals G) -> In x (gvars (snd e)) -> (s1 <= x)%positive /\ (x < s3)%positive.
  Proof.
    intros He Hx. pose proof (proj2 Hvars) as H. rewrite Forall_forall in H.
    apply H. eapply all_gvars_In; eauto.
  Qed.

  Lemma g_unique e1 e2 x : In e1 (g_globals G) -> In e2 (g_globals G) ->
    In x (gvars (snd e1)) -> In x (gvars (snd e2)) -> e1 = e2.
  Proof. intros. eapply gvars_unique; eauto. apply Hvars. Qed.

  Lemma Hs1 : s1 = (s0 + 10)%positive /\
    [lf_snoc L; lf_len L; lf_nth L; lf_set L; lf_pop L; lf_rep L; lf_pow L; lf_isub L; lf_ineg L; lf_iadd L] =
    [s0; s0 + 1; s0 + 2; s0 + 3; s0 + 4; s0 + 5; s0 + 6; s0 + 7; s0 + 8; s0 + 9]%positive.
  Proof. exact (lfuns_tm_inv _ _ _ E1). Qed.

  Lemma map_fst_fg : map fst fg = declared_of p.
  Proof. unfold declared_of. exact (fg_spec_names _ _ _ _ (proj2 Hfg)). Qed.

  Lemma externs_not_declared n : In n (externs_of p) -> ~ In n (declared_of p).
  Proof.
    unfold externs_of. rewrite dedup_In. rewrite filter_In. intros [_ H] Hin.
    apply (proj2 (mem_In _ _)) in Hin. rewrite Hin in H. discriminate.
  Qed.

  Lemma Hnames : NoDup (map fst (g_globals G)).
  Proof.
    rewrite HGg, map_app. apply NoDup_app.
    - rewrite map_fst_fg. unfold declared_of. apply NoDup_map_filter. exact (wf_names p Hwf).
    - eapply eg_tmap_names; [exact E3 | apply dedup_NoDup].
    - intros x Hx Hx'. rewrite map_fst_fg in Hx.
      apply in_map_iff in Hx' as (e & <- & He).
      pose proof (proj2 Heg) as HF. rewrite Forall_forall in HF. destruct (HF e He) as [Hin _].
      exact (externs_not_declared _ Hin Hx).
  Qed.

  Lemma lookup_G f gi : In (f, gi) (g_globals G) -> lookup (g_globals G) f = Some gi.
  Proof. apply lookup_In_nodup. exact Hnames. Qed.

  Lemma decl_lookup d : In d ds -> has_body d = true ->
    exists gi, In (decl_name d, gi) fg /\ fg_spec (inblock_of p) (paps_of p) d (decl_name d, gi) /\
               lookup (g_globals G) (decl_name d) = Some gi.
  Proof.
    intros Hin Hb.
    destruct (Forall2_In_l _ _ _ d (proj2 Hfg) ltac:(apply filter_In; auto)) as ([n gi] & He & Hs).
    pose proof Hs as [Hn _]. simpl in Hn. subst n.
    exists gi. split; [exact He |]. split; [exact Hs |].
    apply lookup_G. rewrite HGg. apply in_or_app. left. exact He.
  Qed.

  Lemma lookup_cases f gi : lookup (g_globals G) f = Some gi ->
    (exists d, In d ds /\ has_body d = true /\ decl_name d = f /\ In (f, gi) fg /\
               fg_spec (inblock_of p) (paps_of p) d (f, gi)) \/
    (In (f, gi) (concat eg) /\ eg_spec (mk_genv [] (cd p)) L (externs_of p) (f, gi)).
  Proof.
    intros H. apply lookup_In in H. rewrite HGg in H. apply in_app_or in H as [H | H].
    - left. destruct (Forall2_In_r _ _ _ _ (proj2 Hfg) H) as (d & Hd & Hs).
      apply filter_In in Hd as [Hd Hb]. pose proof Hs as [Hn _]. simpl in Hn.
      exists d. auto.
    - right. split; [exact H |]. pose proof (proj2 Heg) as HF. rewrite Forall_forall in HF. auto.
  Qed.

  (** The states. *)
  Lemma Hs34 : (s3 <= s4)%positive.
  Proof. eapply mono_tmap; [intros; apply mono_fd_tr | exact E4]. Qed.

  Lemma Hs45 : (s4 <= s5)%positive.
  Proof. eapply mono_tmap; [intros; apply mono_bd_tr | exact E5]. Qed.

  Lemma Hs56 : (s5 <= s6)%positive.
  Proof. eapply mono_tmap; [intros; apply mono_wr_tr | exact E6]. Qed.

  Lemma Hs12 : (s1 <= s3)%positive.
  Proof. exact (ranged_le _ _ _ Hranged). Qed.

  Lemma Hs1_pos : (s0 < s1)%positive.
  Proof. rewrite (proj1 Hs1). lia. Qed.

  Lemma Hfd : Forall2 (fd_spec G p s3) ds fd.
  Proof. eapply fd_tmap_inv; [| exact E4]. lia. Qed.

  Lemma Hbd : Forall2 (bd_spec G L s3) (concat eg) bd.
  Proof. eapply bd_tmap_inv; [| exact E5]. pose proof Hs34. lia. Qed.

  Lemma Hwr : Forall2 (wr_spec s3) (g_globals G) wr.
  Proof. eapply wr_tmap_inv; [| exact E6]. pose proof Hs34. pose proof Hs45. lia. Qed.

  (** The names of the block. *)
  Lemma owner_fd y : In y (map fl_name (concat fd)) ->
    exists d ar w, In d ds /\ has_body d = true /\ lookup (g_globals G) (decl_name d) = Some (GFun y ar w).
  Proof.
    intros Hy. apply in_map_iff in Hy as ([[[f t] xs] e] & Hf & Hin). simpl in Hf. subst f.
    apply in_concat in Hin as (l & Hl & Hin).
    destruct (Forall2_In_r _ _ _ _ Hfd Hl) as (d & Hd & Hs). unfold fd_spec in Hs.
    destruct d as [n ps rt b | n ps rt]; [| subst l; destruct Hin].
    destruct (lookup (g_globals G) (decl_name (Decl n ps rt b))) as [[fv ar w | x] |] eqn:El;
      try (subst l; destruct Hin).
    destruct Hs as (ps' & sa & sb & e' & sc & _ & -> & _).
    destruct Hin as [Hin | []]. injection Hin as -> _ _ _.
    exists (Decl n ps rt b), ar, w. auto.
  Qed.

  Lemma owner_bd y : In y (map fl_name (concat bd)) -> exists n ar w, In (n, GFun y ar w) (concat eg).
  Proof.
    intros Hy. apply in_map_iff in Hy as ([[[f t] xs] e] & Hf & Hin). simpl in Hf. subst f.
    apply in_concat in Hin as (l & Hl & Hin).
    destruct (Forall2_In_r _ _ _ _ Hbd Hl) as ([n gi] & Hd & Hs). unfold bd_spec in Hs.
    destruct gi as [fv ar w | x]; [| subst l; destruct Hin].
    destruct (builtin_impl G L n) as [[ar' mk] |]; [| subst l; destruct Hin].
    destruct Hs as (ps & sa & sb & b & sc & _ & -> & _).
    destruct Hin as [Hin | []]. injection Hin as -> _ _ _. eauto.
  Qed.

  Lemma owner_wr y : In y (map fl_name (concat wr)) ->
    exists n fv ar, In (n, GFun fv ar y) (g_globals G) /\ fv <> y.
  Proof.
    intros Hy. apply in_map_iff in Hy as ([[[f t] xs] e] & Hf & Hin). simpl in Hf. subst f.
    apply in_concat in Hin as (l & Hl & Hin).
    destruct (Forall2_In_r _ _ _ _ Hwr Hl) as ([n gi] & Hd & Hs). unfold wr_spec in Hs.
    destruct gi as [fv ar w | x]; [| subst l; destruct Hin].
    destruct (Pos.eqb fv w) eqn:Ew; simpl in Hs; [subst l; destruct Hin |].
    destruct Hs as (sa & b & sb & _ & -> & _).
    destruct Hin as [Hin | []]. injection Hin as -> _ _ _.
    exists n, fv, ar. split; [exact Hd |]. apply Pos.eqb_neq. exact Ew.
  Qed.

  Lemma In_G_concat_eg e : In e (concat eg) -> In e (g_globals G).
  Proof. intros H. rewrite HGg. apply in_or_app. right. exact H. Qed.

  Lemma In_G_fg e : In e fg -> In e (g_globals G).
  Proof. intros H. rewrite HGg. apply in_or_app. left. exact H. Qed.

  Lemma nodup_fd_gen : forall l r, Forall2 (fd_spec G p s3) l r -> NoDup (map decl_name l) ->
    NoDup (map fl_name (concat r)).
  Proof.
    intros l r HF. induction HF as [| d l ds' r Hs HF IH]; intros Hnd; [constructor |].
    simpl in Hnd. inversion Hnd as [| ? ? Hn Hnd']; subst. simpl. rewrite map_app.
    unfold fd_spec in Hs.
    destruct d as [n ps rt b | n ps rt]; [| subst l; simpl; apply IH; exact Hnd'].
    destruct (lookup (g_globals G) (decl_name (Decl n ps rt b))) as [[fv ar w | x] |] eqn:El;
      try (subst l; simpl; apply IH; exact Hnd').
    destruct Hs as (ps' & sa & sb & e' & sc & _ & -> & _). simpl.
    constructor; [| apply IH; exact Hnd'].
    intros Hin. apply in_map_iff in Hin as ([[[f t] xs] e] & Hf & Hin). simpl in Hf. subst f.
    apply in_concat in Hin as (l' & Hl' & Hin).
    destruct (Forall2_In_r _ _ _ _ HF Hl') as (d' & Hd' & Hs'). unfold fd_spec in Hs'.
    destruct d' as [n' ps2 rt' b' | n' ps2 rt']; [| subst l'; destruct Hin].
    destruct (lookup (g_globals G) (decl_name (Decl n' ps2 rt' b'))) as [[fv' ar' w' | x'] |] eqn:El';
      try (subst l'; destruct Hin).
    destruct Hs' as (? & ? & ? & ? & ? & _ & -> & _). destruct Hin as [Hin | []]. injection Hin as -> _ _ _.
    apply lookup_In in El, El'.
    pose proof (g_unique _ _ fv El El' (gvars_fv _ _ _) (gvars_fv _ _ _)) as Eq.
    injection Eq as Eq _ _. apply Hn. simpl in Eq |- *. rewrite Eq.
    apply in_map with (f := decl_name) in Hd'. exact Hd'.
  Qed.

  Lemma nodup_fd : NoDup (map fl_name (concat fd)).
  Proof. eapply nodup_fd_gen; [exact Hfd | exact (wf_names p Hwf)]. Qed.

  Lemma nodup_bd_gen : forall l r, Forall2 (bd_spec G L s3) l r -> NoDup (all_gvars l) ->
    NoDup (map fl_name (concat r)).
  Proof.
    intros l r HF. induction HF as [| [n gi] l ds' r Hs HF IH]; intros Hnd; [constructor |].
    unfold all_gvars in Hnd. simpl in Hnd. pose proof Hnd as Hnd2.
    apply NoDup_app_remove_l in Hnd2.
    simpl. rewrite map_app. unfold bd_spec in Hs.
    destruct gi as [fv ar w | x]; [| subst l; simpl; apply IH; exact Hnd2].
    destruct (builtin_impl G L n) as [[ar' mk] |]; [| subst l; simpl; apply IH; exact Hnd2].
    destruct Hs as (ps & sa & sb & b & sc & _ & -> & _). simpl.
    constructor; [| apply IH; exact Hnd2].
    intros Hin. apply in_map_iff in Hin as ([[[f t] xs] e] & Hf & Hin). simpl in Hf. subst f.
    apply in_concat in Hin as (l' & Hl' & Hin).
    destruct (Forall2_In_r _ _ _ _ HF Hl') as ([n' gi'] & Hd' & Hs'). unfold bd_spec in Hs'.
    destruct gi' as [fv' ar2 w' | x']; [| subst l'; destruct Hin].
    destruct (builtin_impl G L n') as [[ar3 mk'] |]; [| subst l'; destruct Hin].
    destruct Hs' as (? & ? & ? & ? & ? & _ & -> & _). destruct Hin as [Hin | []]. injection Hin as -> _ _ _.
    rewrite NoDup_app_iff in Hnd. destruct Hnd as (_ & _ & Hdis & _).
    apply (Hdis fv (gvars_fv _ _ _)). apply (all_gvars_In _ (n', GFun fv ar2 w')); [exact Hd' | apply gvars_fv].
  Qed.

  Lemma nodup_bd : NoDup (map fl_name (concat bd)).
  Proof.
    eapply nodup_bd_gen; [exact Hbd |].
    exact (proj1 (ranged_vars _ _ _ (proj1 Heg))).
  Qed.

  Lemma nodup_wr_gen : forall l r, Forall2 (wr_spec s3) l r -> NoDup (all_gvars l) ->
    NoDup (map fl_name (concat r)).
  Proof.
    intros l r HF. induction HF as [| [n gi] l ds' r Hs HF IH]; intros Hnd; [constructor |].
    unfold all_gvars in Hnd. simpl in Hnd. pose proof Hnd as Hnd2.
    apply NoDup_app_remove_l in Hnd2.
    simpl. rewrite map_app. unfold wr_spec in Hs.
    destruct gi as [fv ar w | x]; [| subst l; simpl; apply IH; exact Hnd2].
    destruct (Pos.eqb fv w) eqn:Ew; simpl in Hs; [subst l; simpl; apply IH; exact Hnd2 |].
    destruct Hs as (sa & b & sb & _ & -> & _). simpl.
    constructor; [| apply IH; exact Hnd2].
    intros Hin. apply in_map_iff in Hin as ([[[f t] xs] e] & Hf & Hin). simpl in Hf. subst f.
    apply in_concat in Hin as (l' & Hl' & Hin).
    destruct (Forall2_In_r _ _ _ _ HF Hl') as ([n' gi'] & Hd' & Hs'). unfold wr_spec in Hs'.
    destruct gi' as [fv' ar2 w' | x']; [| subst l'; destruct Hin].
    destruct (Pos.eqb fv' w'); simpl in Hs'; [subst l'; destruct Hin |].
    destruct Hs' as (? & ? & ? & _ & -> & _). destruct Hin as [Hin | []]. injection Hin as -> _ _ _.
    rewrite NoDup_app_iff in Hnd. destruct Hnd as (_ & _ & Hdis & _).
    apply (Hdis w (gvars_w _ _ _)). apply (all_gvars_In _ (n', GFun fv' ar2 w)); [exact Hd' | apply gvars_w].
  Qed.

  Lemma nodup_wr : NoDup (map fl_name (concat wr)).
  Proof. eapply nodup_wr_gen; [exact Hwr | exact (proj1 Hvars)]. Qed.

  Lemma decl_not_extern d e : In d ds -> has_body d = true -> In e (concat eg) -> fst e <> decl_name d.
  Proof.
    intros Hd Hb He Heq. pose proof (proj2 Heg) as HF. rewrite Forall_forall in HF.
    destruct (HF e He) as [Hin _]. apply (externs_not_declared _ Hin).
    rewrite Heq. unfold declared_of. apply in_map. apply filter_In. auto.
  Qed.

  Lemma Hblock_nodup : NoDup (map fl_name (concat fd ++ concat bd ++ concat wr)).
  Proof.
    rewrite !map_app. apply NoDup_app; [exact nodup_fd | apply NoDup_app; [exact nodup_bd | exact nodup_wr |] |].
    - intros y Hb Hw.
      destruct (owner_bd y Hb) as (n & ar & w & He).
      destruct (owner_wr y Hw) as (n' & fv & ar' & He' & Hne).
      pose proof (g_unique _ _ y (In_G_concat_eg _ He) He' (gvars_fv _ _ _) (gvars_w _ _ _)) as Eq.
      injection Eq as _ -> _ ->. apply Hne. reflexivity.
    - intros y Hf Hbw. apply in_app_or in Hbw as [Hb | Hw].
      + destruct (owner_fd y Hf) as (d & ar & w & Hd & Hbd & El).
        destruct (owner_bd y Hb) as (n & ar' & w' & He).
        apply lookup_In in El.
        pose proof (g_unique _ _ y El (In_G_concat_eg _ He) (gvars_fv _ _ _) (gvars_fv _ _ _)) as Eq.
        apply (decl_not_extern d _ Hd Hbd He). rewrite <- Eq. reflexivity.
      + destruct (owner_fd y Hf) as (d & ar & w & Hd & Hbd & El).
        destruct (owner_wr y Hw) as (n' & fv & ar' & He' & Hne).
        apply lookup_In in El.
        pose proof (g_unique _ _ y El He' (gvars_fv _ _ _) (gvars_w _ _ _)) as Eq.
        injection Eq as _ -> _ ->. apply Hne. reflexivity.
  Qed.

  Lemma find_def_block f t xs e :
    In (f, t, xs, e) (concat fd ++ concat bd ++ concat wr) -> find_def f B = Some (t, xs, e).
  Proof.
    intros Hin. rewrite find_def_app. rewrite (find_def_of_list _ _ _ _ _ Hblock_nodup Hin). reflexivity.
  Qed.

  Lemma block_names_bound f : In f (fd_names B) -> (f < s3)%positive.
  Proof.
    rewrite fd_names_app, fd_names_of_list, fd_names_app.
    rewrite (list_fundefs_names _ _ _ _ _ E7), (int_fundefs_names _ _ _ _ _ E8).
    intros H. apply in_app_or in H as [H | H].
    - rewrite !map_app in H. apply in_app_or in H as [H | H]; [| apply in_app_or in H as [H | H]].
      + destruct (owner_fd f H) as (d & ar & w & _ & _ & El). apply lookup_In in El.
        exact (proj2 (gvar_bound _ _ El (gvars_fv _ _ _))).
      + destruct (owner_bd f H) as (n & ar & w & He).
        exact (proj2 (gvar_bound _ _ (In_G_concat_eg _ He) (gvars_fv _ _ _))).
      + destruct (owner_wr f H) as (n & fv & ar & He & _).
        exact (proj2 (gvar_bound _ _ He (gvars_w _ _ _))).
    - destruct Hs1 as [Hs Hl]. pose proof Hs12.
      assert (HL : In f [lf_snoc L; lf_len L; lf_nth L; lf_set L; lf_pop L; lf_rep L; lf_pow L; lf_isub L; lf_ineg L; lf_iadd L]).
      { simpl in H |- *. intuition. }
      rewrite Hl in HL. simpl in HL. lia.
  Qed.

  Lemma lfuns_names_low f : In f (fd_names (fundefs_app lf ifn)) -> (f < s1)%positive.
  Proof.
    rewrite fd_names_app, (list_fundefs_names _ _ _ _ _ E7), (int_fundefs_names _ _ _ _ _ E8).
    intros H. destruct Hs1 as [Hs Hl].
    assert (HL : In f [lf_snoc L; lf_len L; lf_nth L; lf_set L; lf_pop L; lf_rep L; lf_pow L; lf_isub L; lf_ineg L; lf_iadd L]).
    { simpl in H |- *. intuition. }
    rewrite Hl in HL. simpl in HL. lia.
  Qed.

  (** *** [glob_facts] *)

  Lemma Hfun_def f fv ar w : lookup (g_globals G) f = Some (GFun fv ar w) -> find_def_some B fv.
  Proof.
    intros El. unfold find_def_some. apply find_def_some_names.
    rewrite fd_names_app, fd_names_of_list. apply in_or_app. left. rewrite !map_app.
    destruct (lookup_cases _ _ El) as [(d & Hd & Hb & Hn & Hin & Hs) | (Hin & Hs)].
    - apply in_or_app. left.
      destruct (Forall2_In_l _ _ _ _ Hfd Hd) as (l & Hl & Hs').
      unfold fd_spec in Hs'. destruct d as [n ps rt b | n ps rt]; [| discriminate Hb].
      simpl in Hn. subst n. cbn [decl_name] in Hs'. rewrite El in Hs'.
      destruct Hs' as (ps' & sa & sb & e & sc & _ & -> & _).
      apply in_map_iff. exists (fv, ft ar, ps', e). split; [reflexivity |].
      apply in_concat. exists [(fv, ft ar, ps', e)]. split; [exact Hl | left; reflexivity].
    - apply in_or_app. right. apply in_or_app. left.
      destruct (Forall2_In_l _ _ _ _ Hbd Hin) as (l & Hl & Hs').
      destruct Hs as (_ & fv' & ar' & w' & mk & Eg & Eb & _). injection Eg as <- <- <-.
      cbn [fst] in Eb. destruct (builtin_impl_some _ G _ L _ _ _ Eb) as (mk' & Eb').
      unfold bd_spec in Hs'. rewrite Eb' in Hs'.
      destruct Hs' as (ps & sa & sb & b & sc & _ & -> & _).
      apply in_map_iff. exists (fv, ft ar, ps, b). split; [reflexivity |].
      apply in_concat. exists [(fv, ft ar, ps, b)]. split; [exact Hl | left; reflexivity].
  Qed.

  Lemma Hspec_w f fv ar w : lookup (g_globals G) f = Some (GFun fv ar w) -> w = fv \/ (2 <= ar /\ w <> fv).
  Proof.
    intros El. destruct (lookup_cases _ _ El) as [(d & _ & _ & _ & _ & (_ & _ & _ & Hw)) | (_ & Hs)].
    - exact Hw.
    - destruct Hs as (_ & fv' & ar' & w' & mk & Eg & _ & Hw). injection Eg as <- <- <-. exact Hw.
  Qed.

  Lemma Hwrapper f fv ar w : lookup (g_globals G) f = Some (GFun fv ar w) -> w <> fv ->
    exists x1 b, find_def w B = Some (ft 1, [x1], b) /\ cur_go fv ar (ar - 1) [x1] b /\ x1 <> fv.
  Proof.
    intros El Hne. pose proof (lookup_In _ _ _ El) as Hin.
    destruct (Forall2_In_l _ _ _ _ Hwr Hin) as (l & Hl & Hs). unfold wr_spec in Hs.
    assert (Hb : Pos.eqb fv w = false) by (apply Pos.eqb_neq; congruence).
    rewrite Hb in Hs. simpl in Hs. destruct Hs as (sa & b & sb & Hsa & -> & Hc).
    pose proof (gvar_bound _ _ Hin (gvars_fv _ _ _)) as [_ Hfv].
    exists sa, b. split; [| split].
    - apply find_def_block. apply in_or_app. right. apply in_or_app. right.
      apply in_concat. exists [(w, ft 1, [sa], b)]. split; [exact Hl | left; reflexivity].
    - eapply curried_body_cur_go; [| | exact Hc]; lia.
    - lia.
  Qed.

  Lemma Harity f fv ar w : lookup (g_globals G) f = Some (GFun fv ar w) -> arity (CEval.P p) f = Some ar.
  Proof.
    intros El. apply lookup_In in El. unfold tr_ok_G in Hok.
    apply andb_prop in Hok as [_ H3]. rewrite forallb_forall in H3. specialize (H3 _ El). cbv beta iota in H3.
    destruct (arity (CEval.P p) f) as [a |]; [| discriminate H3]. apply Nat.eqb_eq in H3. subst. reflexivity.
  Qed.

  Lemma Hglob : glob_facts p G B s3.
  Proof.
    split.
    - intros f t xs e H. apply block_names_bound. eapply find_def_names. exact H.
    - intros f gi El. destruct gi as [fv ar w | x].
      + split; [eapply Hfun_def; exact El |]. split.
        * destruct (Pos.eq_dec w fv) as [-> | Hne]; [eapply Hfun_def; exact El |].
          destruct (Hwrapper _ _ _ _ El Hne) as (x1 & b & Hf & _). do 3 eexists. exact Hf.
        * split; [eapply Harity; exact El |].
          intros Hne. destruct (Hspec_w _ _ _ _ El) as [Hw | [H2 _]]; [congruence |].
          split; [exact H2 |]. exact (Hwrapper _ _ _ _ El Hne).
      + pose proof (lookup_In _ _ _ El) as Hin.
        assert (Hx : In x (gvars (snd (f, GVal x)))) by (left; reflexivity).
        split; [exact (proj2 (gvar_bound _ _ Hin Hx)) |]. split; [| split].
        * intros (t & xs & e & Hf). apply find_def_names in Hf.
          rewrite fd_names_app, fd_names_of_list in Hf. apply in_app_or in Hf as [Hf | Hf].
          -- rewrite !map_app in Hf. apply in_app_or in Hf as [Hf | Hf]; [| apply in_app_or in Hf as [Hf | Hf]].
             ++ destruct (owner_fd x Hf) as (d & ar & w & _ & _ & El'). apply lookup_In in El'.
                pose proof (g_unique _ _ x Hin El' Hx (gvars_fv _ _ _)). discriminate.
             ++ destruct (owner_bd x Hf) as (n & ar & w & He).
                pose proof (g_unique _ _ x Hin (In_G_concat_eg _ He) Hx (gvars_fv _ _ _)). discriminate.
             ++ destruct (owner_wr x Hf) as (n & fv & ar & He & _).
                pose proof (g_unique _ _ x Hin He Hx (gvars_w _ _ _)). discriminate.
          -- apply lfuns_names_low in Hf. pose proof (gvar_bound _ _ Hin Hx). lia.
        * intros f' El'. apply lookup_In in El'.
          pose proof (g_unique _ _ x Hin El' Hx Hx) as Eq. injection Eq as ->. reflexivity.
        * destruct (lookup_cases _ _ El) as [(d & Hd & Hb & Hn & _ & (_ & Hc)) | (_ & Hs)].
          -- cbn [snd] in Hc. apply andb_prop in Hc as [Hc _].
             destruct d as [nm ps rt body | nm ps rt]; [| discriminate Hb].
             destruct ps; [| discriminate Hc]. exists nm, rt, body.
             rewrite <- Hn. exact (wf_ip_decl p Hwf _ Hd Hb).
          -- destruct Hs as (_ & ? & ? & ? & ? & Eg & _). discriminate Eg.
  Qed.

  (** *** [decl_facts] *)

  Lemma Hdecl : decl_facts p G B s3.
  Proof.
    intros f n ps rt body fv ar w Hip El.
    destruct (ip_decl_inv p _ _ Hip) as (Hprim & Hd & Hn). simpl in Hn. subst n.
    assert (Hb : has_body (Decl f ps rt body) = true) by reflexivity.
    split; [| split].
    - destruct (lookup_cases _ _ El) as [(d & Hd' & Hb' & Hn' & _ & (_ & Hs)) | (Hin & _)].
      + cbn [snd] in Hs. destruct Hs as (_ & -> & _).
        assert (Ed : d = Decl f ps rt body).
        { pose proof (find_decl_nodup _ _ (wf_names p Hwf) Hd') as E1'.
          pose proof (find_decl_nodup _ _ (wf_names p Hwf) Hd) as E2'.
          simpl in E2'. rewrite Hn' in E1'. congruence. }
        subst d. reflexivity.
      + exfalso. exact (decl_not_extern _ _ Hd Hb Hin eq_refl).
    - unfold tr_ok_G in Hok. apply andb_prop in Hok as [Hok' _]. apply andb_prop in Hok' as [H1 _].
      rewrite forallb_forall in H1. specialize (H1 _ Hd). cbv beta iota in H1. rewrite El in H1. exact H1.
    - destruct (Forall2_In_l _ _ _ _ Hfd Hd) as (l & Hl & Hs).
      unfold fd_spec in Hs. cbn [decl_name] in Hs. rewrite El in Hs.
      destruct Hs as (ps' & sa & sb & e & sc & Hsa & -> & Ht & Hc).
      rewrite (wf_mark p Hwf _ _ _ _ Hd) in Hc.
      exists ps', e, sa, sb, sc. split; [| split; [exact Hsa | split; [exact Ht | exact Hc]]].
      apply find_def_block. apply in_or_app. left.
      apply in_concat. exists [(fv, ft ar, ps', e)]. split; [exact Hl | left; reflexivity].
  Qed.

  (** *** [main_rel] *)

  Lemma Hmain_go : forall vs bvs s m s',
    main_go G p vs s = inr (m, s') -> (s3 <= s)%positive ->
    values_ok G ds vs bvs = true ->
    (forall x, lookup (g_globals G) (prog_entry p) = Some (GVal x) -> In (prog_entry p) vs \/ mem (prog_entry p) bvs = true) ->
    main_rel p G s3 vs bvs m.
  Proof.
    induction vs as [| c vs IH]; intros bvs s m s' H Hs Hv Hent; unfold main_go in H; fold (main_go G p) in H.
    - destruct (lookup (g_globals G) (prog_entry p)) as [[fv [| ar] w | x] |] eqn:El; try discriminate H.
      + tm_inv. eapply MR_fun_entry. exact El.
      + destruct (Nat.eqb ar 0 || negb (Pos.eqb w fv)) eqn:Eb; [| discriminate H].
        tm_inv. eapply MR_pap_entry; [exact El |].
        apply orb_prop in Eb as [Eb | Eb]; [right; apply Nat.eqb_eq; exact Eb |].
        left. intros ->. rewrite Pos.eqb_refl in Eb. discriminate Eb.
      + tm_inv. eapply MR_val_entry; [exact El |]. destruct (Hent x eq_refl) as [[] | Hm]. exact Hm.
    - cbn [values_ok] in Hv. apply andb_prop in Hv as [Hv1 Hv2].
      rewrite find_find_decl in H.
      destruct (lookup (g_globals G) c) as [[fv ar w | x] |] eqn:El; try discriminate H.
      destruct (find_decl ds c) as [[nm [| pp ps] rt body | nm ps rt] |] eqn:Ef; try discriminate H.
      apply tbind_inv in H as (tmp & sa & Ea & H). cbv beta in H. apply fresh_inv in Ea as [? ?]; subst.
      apply tbind_inv in H as (ec & sb & Eb & H). cbv beta in H.
      apply tbind_inv in H as (rest & sc & Ec & H). cbv beta in H. apply tret_inv in H as [<- _].
      destruct (find_decl_In _ _ _ Ef) as [Hd Hn]. simpl in Hn. subst nm.
      pose proof (mono_tr_code G _ _ _ _ _ Eb) as Hm.
      rewrite (wf_mark p Hwf _ _ _ _ Hd) in Eb.
      eapply MR_value; [exact El | | exact Hv1 | exact Hs | exact Eb |].
      + exact (wf_ip_decl p Hwf _ Hd eq_refl).
      + eapply IH; [exact Ec | lia | exact Hv2 |].
        intros x' Ex. destruct (Hent x' Ex) as [[<- | Hin] | Hm'].
        * right. simpl. rewrite (proj2 (bs_eqb_eq _ _) eq_refl). reflexivity.
        * left. exact Hin.
        * right. simpl. rewrite Hm'. apply orb_true_r.
  Qed.

  Lemma entry_in_values x : lookup (g_globals G) (prog_entry p) = Some (GVal x) -> In (prog_entry p) (values_of p).
  Proof.
    intros El. destruct (lookup_cases _ _ El) as [(d & Hd & Hb & Hn & _ & (_ & Hc)) | (_ & Hs)].
    - cbn [snd] in Hc. apply andb_prop in Hc as [Hc1 Hc2].
      unfold values_of, value_order. cbv zeta.
      assert (Hval : mem (prog_entry p) (map decl_name (List.filter is_closed ds)) &&
                     negb (mem (prog_entry p) (closed_in_block ds)) = true).
      { rewrite <- Hn. apply andb_true_intro. split; [| exact Hc2].
        apply mem_In. apply in_map. apply filter_In. auto. }
      rewrite Hval. cbn [Nat.add]. simpl.
      match goal with |- In _ (if mem ?n ?a then ?a else ?a ++ [?n]) => destruct (mem n a) eqn:Em end.
      + apply mem_In. exact Em.
      + apply in_or_app. right. left. reflexivity.
    - destruct Hs as (_ & ? & ? & ? & ? & Eg & _). discriminate Eg.
  Qed.

  Lemma Hmain : main_rel p G s3 (values_of p) [] main.
  Proof.
    pose proof Hs34. pose proof Hs45. pose proof Hs56.
    pose proof (mono_list_fundefs _ _ _ _ _ E7). pose proof (mono_int_fundefs _ _ _ _ _ E8).
    eapply Hmain_go; [exact E9 | lia | |].
    - unfold tr_ok_G in Hok. apply andb_prop in Hok as [Hok' _]. apply andb_prop in Hok' as [_ Hv2]. exact Hv2.
    - intros x El. left. eapply entry_in_values. exact El.
  Qed.

  Lemma Hextern f gi : lookup (g_globals G) f = Some gi -> ip_decl (CEval.P p) f = None ->
    In f (externs_of p).
  Proof.
    intros El Hip. destruct (lookup_cases _ _ El) as [(d & Hd & Hb & Hn & _ & _) | (_ & Hs)].
    - exfalso. rewrite <- Hn in Hip. rewrite (wf_ip_decl p Hwf _ Hd Hb) in Hip. discriminate Hip.
    - exact (proj1 Hs).
  Qed.

  (** *** [builtin_facts] *)

  Lemma Hbuiltin : builtin_facts p G B.
  Proof.
    intros f fv ar w El Hip.
    destruct (lookup_cases _ _ El) as [(d & Hd & Hb & Hn & _ & _) | (Hin & Hs)].
    - exfalso. rewrite <- Hn in Hip. rewrite (wf_ip_decl p Hwf _ Hd Hb) in Hip. discriminate Hip.
    - destruct Hs as (_ & fv' & ar' & w' & mk & Eg & Eb & _). injection Eg as <- <- <-.
      cbn [fst] in Eb. destruct (builtin_impl_some _ G _ L _ _ _ Eb) as (mk' & Eb').
      destruct (Forall2_In_l _ _ _ _ Hbd Hin) as (l & Hl & Hs).
      unfold bd_spec in Hs. rewrite Eb' in Hs.
      destruct Hs as (ps & sa & sb & b & sc & _ & -> & Ht & Hmk).
      destruct (tmap_fresh_range _ _ _ _ Ht) as (Hlen & _ & Hrange & Hnd).
      exists L, ar, mk', ps, b, sb, sc. split; [exact Eb' |]. split.
      + apply find_def_block. apply in_or_app. right. apply in_or_app. left.
        apply in_concat. exists [(fv, ft ar, ps, b)]. split; [exact Hl | left; reflexivity].
      + split; [rewrite Hlen; apply repeat_length |]. split; [exact Hnd |]. split; [| exact Hmk].
        eapply Forall_impl; [| exact Hrange]. simpl. intros y [_ Hy]. exact Hy.
  Qed.
  (** *** The builtins and the list functions, with the [L] of the translation *)

  Lemma Hbuiltin_L f fv ar w : lookup (g_globals G) f = Some (GFun fv ar w) -> ip_decl (CEval.P p) f = None ->
    exists ar' mk ps b sa sb sc, builtin_impl G L f = Some (ar', mk) /\
      find_def fv B = Some (ft ar, ps, b) /\ (s3 <= sa)%positive /\
      tmap (fun _ => fresh) (repeat tt ar) sa = inr (ps, sb) /\ mk ps sb = inr (b, sc).
  Proof.
    intros El Hip.
    destruct (lookup_cases _ _ El) as [(d & Hd & Hb & Hn & _ & _) | (Hin & Hs)].
    - exfalso. rewrite <- Hn in Hip. rewrite (wf_ip_decl p Hwf _ Hd Hb) in Hip. discriminate Hip.
    - destruct Hs as (_ & fv' & ar' & w' & mk & Eg & Eb & _). injection Eg as <- <- <-.
      cbn [fst] in Eb. destruct (builtin_impl_some _ G _ L _ _ _ Eb) as (mk' & Eb').
      destruct (Forall2_In_l _ _ _ _ Hbd Hin) as (l & Hl & Hs).
      unfold bd_spec in Hs. rewrite Eb' in Hs.
      destruct Hs as (ps & sa & sb & b & sc & Hsa & -> & Ht & Hmk).
      exists ar, mk', ps, b, sa, sb, sc. split; [exact Eb' |]. split.
      + apply find_def_block. apply in_or_app. right. apply in_or_app. left.
        apply in_concat. exists [(fv, ft ar, ps, b)]. split; [exact Hl | left; reflexivity].
      + auto.
  Qed.

  Lemma Hlow_find f : (f < s1)%positive -> find_def f B = find_def f (fundefs_app lf ifn).
  Proof.
    intros Hf. rewrite find_def_app. rewrite find_def_of_list_None; [reflexivity |].
    intros H. rewrite !map_app in H. apply in_app_or in H as [H | H]; [| apply in_app_or in H as [H | H]].
    - destruct (owner_fd f H) as (d & ar & w & _ & _ & El). apply lookup_In in El.
      pose proof (gvar_bound _ _ El (gvars_fv _ _ _)). lia.
    - destruct (owner_bd f H) as (n & ar & w & He).
      pose proof (gvar_bound _ _ (In_G_concat_eg _ He) (gvars_fv _ _ _)). lia.
    - destruct (owner_wr f H) as (n & fv & ar & He & _).
      pose proof (gvar_bound _ _ He (gvars_w _ _ _)). lia.
  Qed.
End Structure.

(** ** The theorem of task 1 *)

Theorem to_anf_structure (p : program) env e prs :
  wf_prog p = true -> tr_ok p = true -> to_anf p = inr ((env, e), prs) ->
  exists G B main, e = Efun B main /\ tr_facts p G B main /\ builtin_facts p G B /\
                   anf_globals_of p = Some G /\
                   (forall f gi, lookup (g_globals G) f = Some gi -> ip_decl (CEval.P p) f = None ->
                                 In f (externs_of p)).
Proof.
  intros Hwf Hok Hto. unfold to_anf in Hto.
  destruct (to_anf_tm p first_var) as [err | [r s']] eqn:Et; [discriminate Hto |].
  injection Hto as Hr. subst r.
  destruct (to_anf_tm_inv _ _ _ _ Et)
    as (L & s1 & fg & s2 & eg & s3 & fd & s4 & bd & s5 & wr & s6 & lf & s7 & ifn & s8 & main & s9 &
        E1 & E2 & E3 & E4 & E5 & E6 & E7 & E8 & E9 & He).
  simpl in He.
  pose proof (anf_globals_eq p _ L s1 fg s2 eg s3 eq_refl E1 E2 E3) as Hg.
  unfold tr_ok in Hok. rewrite Hg in Hok.
  exists (G_of p fg eg), (fundefs_app (fundefs_of_list (concat fd ++ concat bd ++ concat wr)) (fundefs_app lf ifn)), main.
  split; [exact He |]. split; [| split; [| split; [exact Hg |]]].
  - split; [reflexivity |]. exists s3. split; [| split].
    + eapply Hglob; eassumption.
    + eapply Hdecl; eassumption.
    + eapply Hmain; eassumption.
  - eapply Hbuiltin; eassumption.
  - intros f gi El Hip. eapply Hextern; eassumption.
Qed.

(** [H_to_anf] of [Correct.v], up to the constructor environment, for the
    programs of [wf_prog] and [tr_ok]. *)
Corollary tr_facts_of_wf (p : program) env e prs :
  wf_prog p = true -> tr_ok p = true -> to_anf p = inr ((env, e), prs) ->
  exists G B main, e = Efun B main /\ tr_facts p G B main.
Proof.
  intros Hwf Hok Hto. destruct (to_anf_structure p env e prs Hwf Hok Hto) as (G & B & main & He & Ht & _).
  eauto.
Qed.

(** [to_anf_structure] with the list functions of the block and the bodies
    of the builtins (for [ArrayClose.v]). *)
Theorem to_anf_structure_L (p : program) env e prs :
  wf_prog p = true -> tr_ok p = true -> to_anf p = inr ((env, e), prs) ->
  exists G B main L gb s6 lf s7 ifn,
    e = Efun B main /\ tr_facts p G B main /\ anf_globals_of p = Some G /\ g_cd G = cd p /\
    (forall f gi, lookup (g_globals G) f = Some gi -> ip_decl (CEval.P p) f = None -> In f (externs_of p)) /\
    (forall f fv ar w, lookup (g_globals G) f = Some (GFun fv ar w) -> ip_decl (CEval.P p) f = None ->
       exists ar' mk ps b sa sb sc, builtin_impl G L f = Some (ar', mk) /\
         find_def fv B = Some (ft ar, ps, b) /\ (gb <= sa)%positive /\
         tmap (fun _ => fresh) (repeat tt ar) sa = inr (ps, sb) /\ mk ps sb = inr (b, sc)) /\
    list_fundefs G L s6 = inr (lf, s7) /\ (gb <= s6)%positive /\
    (forall f, (f < first_var + 10)%positive -> find_def f B = find_def f (fundefs_app lf ifn)) /\
    [lf_snoc L; lf_len L; lf_nth L; lf_set L; lf_pop L; lf_rep L; lf_pow L; lf_isub L; lf_ineg L; lf_iadd L] =
    [first_var; first_var + 1; first_var + 2; first_var + 3; first_var + 4; first_var + 5;
     first_var + 6; first_var + 7; first_var + 8; first_var + 9]%positive /\
    (first_var + 10 <= gb)%positive.
Proof.
  intros Hwf Hok Hto. unfold to_anf in Hto.
  destruct (to_anf_tm p first_var) as [err | [r s']] eqn:Et; [discriminate Hto |].
  injection Hto as Hr. subst r.
  destruct (to_anf_tm_inv _ _ _ _ Et)
    as (L & s1 & fg & s2 & eg & s3 & fd & s4 & bd & s5 & wr & s6 & lf & s7 & ifn & s8 & main & s9 &
        E1 & E2 & E3 & E4 & E5 & E6 & E7 & E8 & E9 & He).
  simpl in He.
  pose proof (anf_globals_eq p _ L s1 fg s2 eg s3 eq_refl E1 E2 E3) as Hg.
  unfold tr_ok in Hok. rewrite Hg in Hok.
  destruct (lfuns_tm_inv _ _ _ E1) as [Hs1 HL].
  exists (G_of p fg eg), (fundefs_app (fundefs_of_list (concat fd ++ concat bd ++ concat wr)) (fundefs_app lf ifn)),
    main, L, s3, s6, lf, s7, ifn.
  split; [exact He |]. split.
  { split; [reflexivity |]. exists s3. split; [| split].
    - eapply Hglob; eassumption.
    - eapply Hdecl; eassumption.
    - eapply Hmain; eassumption. }
  split; [exact Hg |]. split; [reflexivity |]. split.
  { intros f gi El Hip. eapply Hextern; eassumption. }
  split.
  { intros f fv ar w El Hip. eapply Hbuiltin_L; eassumption. }
  split; [exact E7 |]. split.
  { assert (A : (s3 <= s4)%positive) by (eapply Hs34; eassumption).
    assert (A' : (s4 <= s5)%positive) by (eapply Hs45; eassumption).
    assert (A'' : (s5 <= s6)%positive) by (eapply Hs56; eassumption). lia. }
  split.
  { intros f Hf. eapply Hlow_find; try eassumption; lia. }
  split; [exact HL |].
  assert (A : (s1 <= s3)%positive) by (eapply Hs12; eassumption). lia.
Qed.

(** [to_anf_structure_L] with the [Int] functions of the block: [ifn] is
    computed by [int_fundefs] after the list functions. *)
Theorem to_anf_structure_LI (p : program) env e prs :
  wf_prog p = true -> tr_ok p = true -> to_anf p = inr ((env, e), prs) ->
  exists G B main L gb s6 lf s7 ifn s8,
    e = Efun B main /\ tr_facts p G B main /\ anf_globals_of p = Some G /\ g_cd G = cd p /\
    (forall f gi, lookup (g_globals G) f = Some gi -> ip_decl (CEval.P p) f = None -> In f (externs_of p)) /\
    (forall f fv ar w, lookup (g_globals G) f = Some (GFun fv ar w) -> ip_decl (CEval.P p) f = None ->
       exists ar' mk ps b sa sb sc, builtin_impl G L f = Some (ar', mk) /\
         find_def fv B = Some (ft ar, ps, b) /\ (gb <= sa)%positive /\
         tmap (fun _ => fresh) (repeat tt ar) sa = inr (ps, sb) /\ mk ps sb = inr (b, sc)) /\
    list_fundefs G L s6 = inr (lf, s7) /\ (gb <= s6)%positive /\
    int_fundefs G L s7 = inr (ifn, s8) /\
    (forall f, (f < first_var + 10)%positive -> find_def f B = find_def f (fundefs_app lf ifn)) /\
    [lf_snoc L; lf_len L; lf_nth L; lf_set L; lf_pop L; lf_rep L; lf_pow L; lf_isub L; lf_ineg L; lf_iadd L] =
    [first_var; first_var + 1; first_var + 2; first_var + 3; first_var + 4; first_var + 5;
     first_var + 6; first_var + 7; first_var + 8; first_var + 9]%positive /\
    (first_var + 10 <= gb)%positive.
Proof.
  intros Hwf Hok Hto. unfold to_anf in Hto.
  destruct (to_anf_tm p first_var) as [err | [r s']] eqn:Et; [discriminate Hto |].
  injection Hto as Hr. subst r.
  destruct (to_anf_tm_inv _ _ _ _ Et)
    as (L & s1 & fg & s2 & eg & s3 & fd & s4 & bd & s5 & wr & s6 & lf & s7 & ifn & s8 & main & s9 &
        E1 & E2 & E3 & E4 & E5 & E6 & E7 & E8 & E9 & He).
  simpl in He.
  pose proof (anf_globals_eq p _ L s1 fg s2 eg s3 eq_refl E1 E2 E3) as Hg.
  unfold tr_ok in Hok. rewrite Hg in Hok.
  destruct (lfuns_tm_inv _ _ _ E1) as [Hs1 HL].
  exists (G_of p fg eg), (fundefs_app (fundefs_of_list (concat fd ++ concat bd ++ concat wr)) (fundefs_app lf ifn)),
    main, L, s3, s6, lf, s7, ifn, s8.
  split; [exact He |]. split.
  { split; [reflexivity |]. exists s3. split; [| split].
    - eapply Hglob; eassumption.
    - eapply Hdecl; eassumption.
    - eapply Hmain; eassumption. }
  split; [exact Hg |]. split; [reflexivity |]. split.
  { intros f gi El Hip. eapply Hextern; eassumption. }
  split.
  { intros f fv ar w El Hip. eapply Hbuiltin_L; eassumption. }
  split; [exact E7 |]. split.
  { assert (A : (s3 <= s4)%positive) by (eapply Hs34; eassumption).
    assert (A' : (s4 <= s5)%positive) by (eapply Hs45; eassumption).
    assert (A'' : (s5 <= s6)%positive) by (eapply Hs56; eassumption). lia. }
  split; [exact E8 |]. split.
  { intros f Hf. eapply Hlow_find; try eassumption; lia. }
  split; [exact HL |].
  assert (A : (s1 <= s3)%positive) by (eapply Hs12; eassumption). lia.
Qed.
