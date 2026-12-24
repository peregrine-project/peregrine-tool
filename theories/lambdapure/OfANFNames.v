(** * The declarations of [of_anf] have distinct names

    [names_distinct p], a hypothesis of [of_anf_correct], follows from the
    construction of [of_anf] when the names of the hoisted block are
    distinct (which [unique_bindings] of the term gives) and below [10^64]
    (the fuel of the decimal printer [string_of_N]): the declarations are
    the helpers ([PG.quot_id], [PG.dec.*], [PG.ret*]), [PG.f<f>] and [PG.f<f>.clo] for
    each function [f] of the block, [pg_main] and [pg_main_apply]. *)

From Stdlib Require Import List NArith Bool Lia.
From MetaRocq.Utils Require Import bytestring.
From CertiRocq.Common Require Import Pipeline_utils.
From CertiRocq.LambdaANF Require Import term eval identifiers toplevel.
From Peregrine.lambdapure Require Import Syntax Eval OfANF OfANFFacts OfANFCorrect OfANFTriv OfANFCheck.
From Peregrine.lambdapure Require AnfChecks.

Import ListNotations.
Local Open Scope list_scope.

(** ** Strings as byte lists *)

Lemma print_app (s t : string) : String.print (String.append s t) = String.print s ++ String.print t.
Proof. induction s as [|b s IH]; simpl; [reflexivity | now rewrite IH]. Qed.

Lemma print_inj (s t : string) : String.print s = String.print t -> s = t.
Proof. intros H. rewrite <- (String.print_parse_inv s), <- (String.print_parse_inv t), H. reflexivity. Qed.

Lemma append_assoc (s t u : string) : String.append (String.append s t) u = String.append s (String.append t u).
Proof. apply print_inj. rewrite !print_app. symmetry. apply app_assoc. Qed.

(** ** The decimal printer *)

Definition dbyte (n : N) : Byte.byte :=
  match Byte.of_N (48 + N.modulo n 10) with Some c => c | None => "0"%byte end.

Lemma dbyte_spec n : Byte.of_N (48 + N.modulo n 10) = Some (dbyte n) /\ Byte.to_N (dbyte n) = (48 + N.modulo n 10)%N.
Proof.
  unfold dbyte. assert (H : (N.modulo n 10 < 10)%N) by (apply N.mod_lt; lia).
  remember (N.modulo n 10) as d eqn:Ed. clear Ed.
  assert (d = 0 \/ d = 1 \/ d = 2 \/ d = 3 \/ d = 4 \/ d = 5 \/ d = 6 \/ d = 7 \/ d = 8 \/ d = 9)%N as Hd by lia.
  repeat destruct Hd as [-> | Hd]; try (subst d); split; reflexivity.
Qed.

Lemma digits_S f n acc :
  digits (S f) n acc =
  if N.ltb n 10 then String.String (dbyte n) acc else digits f (N.div n 10) (String.String (dbyte n) acc).
Proof. cbn [digits]. rewrite (proj1 (dbyte_spec n)). reflexivity. Qed.

Lemma digits_app f n acc : digits f n acc = String.append (digits f n String.EmptyString) acc.
Proof.
  revert n acc. induction f as [|f IH]; intros n acc; [reflexivity |].
  rewrite !digits_S. destruct (N.ltb n 10); [reflexivity |].
  rewrite IH, (IH _ (String.String (dbyte n) String.EmptyString)), append_assoc. reflexivity.
Qed.

Lemma digits_nonempty f n : (0 < f)%nat -> digits f n String.EmptyString <> String.EmptyString.
Proof.
  destruct f as [|f]; [lia |]. intros _. rewrite digits_S. destruct (N.ltb n 10); [discriminate |].
  rewrite digits_app. destruct (digits f (N.div n 10) String.EmptyString); discriminate.
Qed.

Lemma digits_all f n acc :
  Forall (fun b => (48 <= Byte.to_N b <= 57)%N) (String.print acc) ->
  Forall (fun b => (48 <= Byte.to_N b <= 57)%N) (String.print (digits f n acc)).
Proof.
  revert n acc. induction f as [|f IH]; intros n acc H; [exact H |].
  assert (Hb : (48 <= Byte.to_N (dbyte n) <= 57)%N).
  { rewrite (proj2 (dbyte_spec n)). assert (N.modulo n 10 < 10)%N by (apply N.mod_lt; lia). lia. }
  rewrite digits_S. destruct (N.ltb n 10); [simpl; constructor; assumption |].
  apply IH. simpl. constructor; assumption.
Qed.

Lemma len_print (s : string) : List.length (String.print s) = String.length s.
Proof. induction s; simpl; auto. Qed.

Lemma digits_inj f n m :
  (0 < f)%nat -> (n < 10 ^ N.of_nat f)%N -> (m < 10 ^ N.of_nat f)%N ->
  digits f n String.EmptyString = digits f m String.EmptyString -> n = m.
Proof.
  revert n m. induction f as [|f IH]; intros n m Hf Hn Hm H; [lia |].
  rewrite !digits_S in H.
  assert (Hdm : forall a b, dbyte a = dbyte b -> N.modulo a 10 = N.modulo b 10).
  { intros a b E. pose proof (proj2 (dbyte_spec a)). pose proof (proj2 (dbyte_spec b)). rewrite E in *. lia. }
  assert (Hsplit : forall a, a = (10 * N.div a 10 + N.modulo a 10)%N) by (intros a; apply N.div_mod; lia).
  assert (Hpow : forall a, (10 <= a)%N -> (a < 10 ^ N.of_nat (S f))%N -> (0 < f)%nat /\ (N.div a 10 < 10 ^ N.of_nat f)%N).
  { intros a Ha Hlt. rewrite Nat2N.inj_succ, N.pow_succ_r' in Hlt. split.
    - destruct f; [simpl in Hlt; lia | lia].
    - apply N.Div0.div_lt_upper_bound. lia. }
  destruct (N.ltb_spec n 10), (N.ltb_spec m 10).
  - inversion H as [E]. apply Hdm in E. rewrite N.mod_small in E by lia. rewrite N.mod_small in E by lia. exact E.
  - exfalso. destruct (Hpow m) as [Hf' _]; [lia | exact Hm |].
    rewrite digits_app in H. apply (f_equal (fun s => List.length (String.print s))) in H.
    rewrite print_app in H. simpl in H. rewrite length_app in H. simpl in H.
    pose proof (digits_nonempty f (N.div m 10) Hf') as Hne.
    destruct (digits f (N.div m 10) String.EmptyString); [contradiction | simpl in H; lia].
  - exfalso. destruct (Hpow n) as [Hf' _]; [lia | exact Hn |].
    rewrite digits_app in H. apply (f_equal (fun s => List.length (String.print s))) in H.
    rewrite print_app in H. simpl in H. rewrite length_app in H. simpl in H.
    pose proof (digits_nonempty f (N.div n 10) Hf') as Hne.
    destruct (digits f (N.div n 10) String.EmptyString); [contradiction | simpl in H; lia].
  - destruct (Hpow n) as [Hf' Hn']; [lia | exact Hn |]. destruct (Hpow m) as [_ Hm']; [lia | exact Hm |].
    rewrite !(digits_app f _ (String.String _ _)) in H.
    apply (f_equal String.print) in H. rewrite !print_app in H. simpl in H.
    apply app_inj_tail in H as [Hd1 Hd2].
    apply print_inj in Hd1. apply IH in Hd1; [| exact Hf' | exact Hn' | exact Hm'].
    apply Hdm in Hd2. rewrite (Hsplit n), (Hsplit m), Hd1, Hd2. reflexivity.
Qed.

Lemma string_of_N_eq n : string_of_N n = digits 64 n String.EmptyString.
Proof. reflexivity. Qed.

Lemma string_of_N_inj n m :
  (n < 10 ^ 64)%N -> (m < 10 ^ 64)%N -> string_of_N n = string_of_N m -> n = m.
Proof.
  intros Hn Hm H. rewrite !string_of_N_eq in H.
  assert (E : (10 ^ N.of_nat 64 = 10 ^ 64)%N) by reflexivity.
  apply (digits_inj 64 n m); [lia | rewrite E; exact Hn | rewrite E; exact Hm | exact H].
Qed.

Lemma string_of_N_digits n :
  Forall (fun b => (48 <= Byte.to_N b <= 57)%N) (String.print (string_of_N n)).
Proof. apply digits_all. constructor. Qed.

(** ** The names of the declarations *)

Local Open Scope bs_scope.
Local Infix "+++" := (@List.app _) (at level 60, right associativity).

Definition pref (s : string) : list Byte.byte := String.print s.

Lemma fun_name_print f : String.print (fun_name f) = pref "PG.f" +++ String.print (string_of_N (Npos f)).
Proof. unfold fun_name. rewrite print_app. reflexivity. Qed.

Lemma clo_name_print f :
  String.print (clo_name f) = pref "PG.f" +++ String.print (string_of_N (Npos f)) +++ pref ".clo".
Proof. unfold clo_name. rewrite print_app, fun_name_print, <- app_assoc. reflexivity. Qed.

Definition small (f : positive) : Prop := (Npos f < 10 ^ 64)%N.

Lemma fun_name_inj f g : small f -> small g -> fun_name f = fun_name g -> f = g.
Proof.
  intros Hf Hg H. apply (f_equal String.print) in H. rewrite !fun_name_print in H.
  apply app_inv_head, print_inj, string_of_N_inj in H; [congruence | exact Hf | exact Hg].
Qed.

Lemma clo_name_inj f g : small f -> small g -> clo_name f = clo_name g -> f = g.
Proof.
  intros Hf Hg H. apply (f_equal String.print) in H. rewrite !clo_name_print in H.
  apply app_inv_head, app_inv_tail, print_inj, string_of_N_inj in H; [congruence | exact Hf | exact Hg].
Qed.

Lemma fun_clo_ne f g : fun_name f <> clo_name g.
Proof.
  intros H. apply (f_equal String.print) in H. rewrite fun_name_print, clo_name_print in H.
  apply app_inv_head in H.
  pose proof (string_of_N_digits (Npos f)) as Hd. rewrite H in Hd.
  apply Forall_app in Hd as [_ Hd]. inversion Hd as [|? ? Hdot _]. simpl in Hdot. lia.
Qed.

Lemma decls_of_names penv cenv funs fds ds :
  decls_of penv cenv funs fds = inr ds ->
  map decl_name ds = flat_map (fun f => [fun_name f; clo_name f]) (fnames fds).
Proof.
  revert ds. induction fds as [f t xs e fds IH|]; intros ds H; simpl in H.
  - destruct (body_of penv cenv funs e); [discriminate |].
    destruct (decls_of penv cenv funs fds) as [|ds'] eqn:E; [discriminate |].
    inversion H; subst. simpl. f_equal. f_equal. apply IH. reflexivity.
  - inversion H. reflexivity.
Qed.

Lemma strip_app p s r : strip p s = Some r -> s = p +++ r.
Proof.
  revert s. induction p as [|a p IH]; intros s H; simpl in H; [inversion H; reflexivity |].
  destruct s as [|b s]; [discriminate |]. destruct (Byte.eqb a b) eqn:E; [| discriminate].
  apply Byte.byte_dec_bl in E. subst. simpl. f_equal. apply IH, H.
Qed.

Lemma dec_inner_print t g : dec_inner t = Some g -> exists r, String.print t = pref "PG.dec." +++ r.
Proof.
  unfold dec_inner. destruct (strip (String.print "PG.dec.") (String.print t)) as [r|] eqn:E; [| discriminate].
  intros _. exists r. apply strip_app, E.
Qed.

Lemma ret_inner_print t g : ret_inner t = Some g -> exists r, String.print t = pref "PG.ret" +++ r.
Proof.
  unfold ret_inner. destruct (strip (String.print "PG.ret") (String.print t)) as [r|] eqn:E; [| discriminate].
  intros _. exists r. apply strip_app, E.
Qed.

(** The targets that name a declaration of the program. *)
Definition is_helper (t : string) : bool :=
  match ret_inner t with
  | Some _ => true
  | None => match dec_inner t with Some _ => true | None => false end
  end.

Lemma is_helper_print t :
  is_helper t = true -> exists r, String.print t = pref "PG.ret" +++ r \/ String.print t = pref "PG.dec." +++ r.
Proof.
  unfold is_helper. destruct (ret_inner t) as [g|] eqn:E.
  - intros _. destruct (ret_inner_print _ _ E) as [r Hr]. exists r. now left.
  - destruct (dec_inner t) as [g|] eqn:E'; [| discriminate].
    intros _. destruct (dec_inner_print _ _ E') as [r Hr]. exists r. now right.
Qed.

Lemma helper_of_names cenv t : map decl_name (helper_of cenv t) = if is_helper t then [t] else [].
Proof.
  unfold helper_of, is_helper. destruct (ret_inner t) as [[[? ?] ?]|]; [reflexivity |].
  destruct (dec_inner t); reflexivity.
Qed.

Definition helper_names (penv : prim_env) : list string :=
  "PG.quot_id" :: List.filter is_helper
                     (dedup_s (map (fun '(_, pr) => Pipeline_utils.prim_target pr) (M.elements penv))).

Lemma helpers_names penv cenv : map decl_name (helpers penv cenv) = helper_names penv.
Proof.
  unfold helpers, helper_names. simpl. f_equal.
  induction (dedup_s _) as [|t l IH]; [reflexivity |]. simpl.
  rewrite map_app, IH, helper_of_names. destruct (is_helper t); reflexivity.
Qed.

Lemma dedup_s_nodup l : NoDup (dedup_s l).
Proof.
  induction l as [|x l IH]; simpl; [constructor |].
  destruct (existsb (String.eqb x) (dedup_s l)) eqn:E; [exact IH |].
  constructor; [| exact IH]. intros Hin. rewrite <- not_true_iff_false in E. apply E.
  apply existsb_exists. exists x. split; [exact Hin | apply bs_eqb_refl].
Qed.

Lemma helper_names_nodup penv : NoDup (helper_names penv).
Proof.
  unfold helper_names. assert (Hnd := dedup_s_nodup (map (fun '(_, pr) => Pipeline_utils.prim_target pr) (M.elements penv))).
  set (l := dedup_s _) in *. clearbody l.
  constructor.
  - intros Hin. apply filter_In in Hin as [_ Hn]. discriminate.
  - apply NoDup_filter, Hnd.
Qed.

Lemma NoDup_app' {A} (l1 l2 : list A) :
  NoDup l1 -> NoDup l2 -> (forall a, List.In a l1 -> ~ List.In a l2) -> NoDup (l1 +++ l2).
Proof.
  induction 1 as [|x l1 Hx Hnd IH]; intros H2 Hdis; simpl; [exact H2 |].
  constructor.
  - intros Hin. apply in_app_or in Hin as [Hin|Hin]; [contradiction | exact (Hdis x (or_introl eq_refl) Hin)].
  - apply IH; [exact H2 | intros a Ha; apply Hdis; now right].
Qed.

(** A name of a helper is not a name of a function of the block. *)
Lemma helper_not_fun penv s :
  List.In s (helper_names penv) -> List.In s (flat_map (fun f => [fun_name f; clo_name f]) []) \/
  forall f, s <> fun_name f /\ s <> clo_name f.
Proof.
  intros Hin. right. intros f.
  assert (Hp : exists r, String.print s = String.print "PG.q" +++ r \/ String.print s = pref "PG.ret" +++ r \/
                         String.print s = pref "PG.dec." +++ r).
  { destruct Hin as [<- | Hin].
    - exists (String.print "uot_id"). left. reflexivity.
    - apply filter_In in Hin as [_ E]. destruct (is_helper_print _ E) as [r Hr]. exists r. right. exact Hr. }
  destruct Hp as [r [Hr|[Hr|Hr]]]; split; intros ->;
    first [rewrite fun_name_print in Hr | rewrite clo_name_print in Hr]; simpl in Hr; discriminate.
Qed.

Theorem of_anf_names_distinct penv cenv e p :
  of_anf penv cenv e = inr p ->
  NoDup (fnames (top_fds e)) -> (forall f, List.In f (fnames (top_fds e)) -> small f) ->
  names_distinct p.
Proof.
  intros Hof Hnd Hsm. destruct (of_anf_inv penv cenv e p Hof) as (ds & b & Hds & _ & Hp).
  unfold names_distinct. rewrite Hp, !map_app, helpers_names.
  change (map decl_name [Decl "pg_main" [] TTObj b; main_apply]) with ["pg_main"; "pg_main_apply"].
  rewrite (decls_of_names _ _ _ _ _ Hds).
  set (F := fnames (top_fds e)) in *.
  assert (HF : NoDup (flat_map (fun f => [fun_name f; clo_name f]) F)).
  { clear -Hnd Hsm. induction Hnd as [|f F Hf Hnd IH]; simpl; [constructor |].
    assert (Hsf : small f) by (apply Hsm; now left).
    assert (Hnot : forall s, List.In s (flat_map (fun f => [fun_name f; clo_name f]) F) ->
                   s <> fun_name f /\ s <> clo_name f).
    { intros s Hs. apply in_flat_map in Hs as [g [Hg Hs]].
      assert (Hsg : small g) by (apply Hsm; now right).
      assert (Hgf : g <> f) by (intros ->; contradiction).
      destruct Hs as [<- | [<- | []]]; split; intros E.
      - apply fun_name_inj in E; auto.
      - exact (fun_clo_ne g f E).
      - exact (fun_clo_ne f g (eq_sym E)).
      - apply clo_name_inj in E; auto. }
    constructor; [| constructor].
    - intros [E | Hin]; [exact (fun_clo_ne f f (eq_sym E)) | exact (proj1 (Hnot _ Hin) eq_refl)].
    - intros Hin. exact (proj2 (Hnot _ Hin) eq_refl).
    - apply IH. intros g Hg. apply Hsm. now right. }
  apply NoDup_app'; [apply helper_names_nodup | apply NoDup_app' |].
  - exact HF.
  - repeat constructor; simpl; intuition discriminate.
  - intros s Hs Hin. apply in_flat_map in Hs as [f [_ Hs]].
    assert (Hpr : exists r, String.print s = pref "PG.f" +++ r).
    { destruct Hs as [<- | [<- | []]]; [rewrite fun_name_print | rewrite clo_name_print]; eexists; reflexivity. }
    destruct Hpr as [r Hr]. destruct Hin as [<- | [<- | []]]; simpl in Hr; discriminate.
  - intros s Hs Hin. apply in_app_or in Hin as [Hin | Hin].
    + apply in_flat_map in Hin as [f [_ Hin]].
      destruct (helper_not_fun penv s Hs) as [[] | Hn]. specialize (Hn f).
      destruct Hin as [<- | [<- | []]]; tauto.
    + assert (Hp' : exists r, String.print s = String.print "PG." +++ r).
      { destruct Hs as [<- | Hs]; [exists (String.print "quot_id"); reflexivity |].
        apply filter_In in Hs as [_ E]. destruct (is_helper_print _ E) as [r [Hr|Hr]].
        - exists (String.print "ret" +++ r). rewrite Hr. reflexivity.
        - exists (String.print "dec." +++ r). rewrite Hr. reflexivity. }
      destruct Hp' as [r Hr]. destruct Hin as [<- | [<- | []]]; simpl in Hr; discriminate.
Qed.

(** The names of the block are distinct under [unique_bindings]. *)
Lemma ub_fnames_nodup B : unique_bindings_fundefs B -> NoDup (fnames B).
Proof.
  induction 1 as [f t ys e B Hfe HfB _ _ _ _ _ _ _ IH|]; simpl; constructor; [| exact IH].
  intros Hin. apply HfB. apply name_in_fundefs_bound_var_fundefs.
  clear -Hin. induction B as [g t' ys' e' B IHB|]; simpl in *; [| destruct Hin].
  destruct Hin as [-> | Hin]; [left; constructor | right; apply IHB, Hin].
Qed.

(** ** The theorem without a check on the output

    [names_distinct] holds by construction; the remaining checks,
    [TermChecks.of_anf_check2], are on [cenv] and on the term (names of the
    block below [10^64]). *)

(* [of_anf_correct_checked3] below also computes [unique_bindings]. *)
Theorem of_anf_correct_checked2 pr penv cenv e p v k :
  unique_bindings e ->
  of_anf_check2 cenv e = true ->
  prims_agreeT penv cenv (top_fds e) pr ->
  of_anf penv cenv e = inr p ->
  bstep_e pr cenv (M.empty _) e v k ->
  exists fuel w, eval_decl (iprog_of p) fuel "pg_main" = Ok w /\ WT cenv (top_fds e) v w.
Proof.
  intros Hub Hc Hag Hof Hb. unfold of_anf_check2 in Hc.
  repeat match type of Hc with (_ && _)%bool = true => apply andb_true_iff in Hc as [Hc ?] end.
  eapply of_anf_correct; try eassumption.
  - apply ordinals_distinct_b_sound; assumption.
  - apply nullary_below_b_sound; assumption.
  - apply term_okT_of_check; assumption.
  - apply (of_anf_names_distinct penv cenv e p Hof).
    + destruct e; simpl; try constructor. inversion Hub; subst. apply ub_fnames_nodup. assumption.
    + intros f Hf. unfold small. apply N.ltb_lt.
      match goal with H : forallb _ _ = true |- _ => rewrite forallb_forall in H; exact (H f Hf) end.
Qed.

(** The theorem with the check that [peregrine lean-ir] computes. The only
    hypotheses that are not computed are [prims_agreeT] and the evaluation. *)
Theorem of_anf_correct_checked3 pr penv cenv e p v k :
  of_anf_checks cenv e = true ->
  prims_agreeT penv cenv (top_fds e) pr ->
  of_anf penv cenv e = inr p ->
  bstep_e pr cenv (M.empty _) e v k ->
  exists fuel w, eval_decl (iprog_of p) fuel "pg_main" = Ok w /\ WT cenv (top_fds e) v w.
Proof.
  intros H. apply andb_true_iff in H as [Hub Hc].
  apply of_anf_correct_checked2; [| exact Hc].
  apply AnfChecks.ub_sound, AnfChecks.nodup_vars_NoDup, Hub.
Qed.
