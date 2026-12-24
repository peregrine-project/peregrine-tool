(** * The entry [pg_main_apply]

    The driver runs [pg_main_apply n]: it evaluates [pg_main], the program's
    value, projects the code and the environment of that closure record and
    applies the code to the environment and [n] ([ap code [env; n]]).
    [of_anf_apply_correct]: when λANF's result is a closure record
    [Vconstr c [Vfun ∅ B0 f; venv]] and the body of [f], with its two
    parameters bound to [venv] and the primitive integer [n], evaluates to
    [r], then [pg_main_apply] on [INum n] evaluates to a value related to
    [r]. *)

From Stdlib Require Import List NArith ZArith Bool Lia.
From MetaRocq.Utils Require Import bytestring.
From CertiRocq.Common Require Import AstCommon Pipeline_utils.
From CertiRocq.LambdaANF Require Import Ensembles_util term eval identifiers map_util List_util term_util toplevel.
From Peregrine.lambdapure Require Import Syntax Eval OfANF OfANFFacts OfANFCorrect OfANFTriv.

Import ListNotations.
Local Open Scope list_scope.

Theorem of_anf_apply_correct pr penv cenv e p v k cl f0 venv t0 xs0 body0 rho'' pn n r k' :
  ordinals_distinct cenv -> nullary_below cenv ->
  term_okT cenv e -> names_distinct p ->
  prims_agreeT penv cenv (top_fds e) pr ->
  of_anf penv cenv e = inr p ->
  bstep_e pr cenv (M.empty _) e v k ->
  v = Vconstr cl [Vfun (M.empty _) (top_fds e) f0; venv] -> is_dec cenv cl = false ->
  find_def f0 (top_fds e) = Some (t0, xs0, body0) ->
  set_lists xs0 [venv; Vprim pn] (def_funs (top_fds e) (top_fds e) (M.empty _) (M.empty _)) = Some rho'' ->
  prim_value_N pn = inr n ->
  bstep_e pr cenv rho'' body0 r k' ->
  exists fuel w, call_decl (iprog_of p) fuel "pg_main_apply"%bs [INum n] = Ok w /\ WT cenv (top_fds e) r w.
Proof.
  intros Hord Hnb [Hfds [Hfr [Hub [Hq Hpm]]]] Hnd Hag Hof Hb Hv Hcl Hf0 Hs0 Hpn Hr.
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
  (* the value of [pg_main] *)
  assert (Hmain_ev : evals (fun m => call_decl P m "pg_main"%bs []) w).
  { eapply evals_call_decl; [exact Hmain | reflexivity |]. apply Hev, Hevw. }
  subst v.
  inversion Hw as [? ? ci ws sc Hd' Hci HF| | | |]; subst; [| congruence].
  inversion HF as [|? wf ? ws1 Hwf HF1]; subst. inversion HF1 as [|? wenv ? ws2 Hwenv HF2]; subst.
  inversion HF2; subst.
  inversion Hwf as [| | | |g Hdg Hpg]; subst.
  (* the call of [f] *)
  assert (Hrel : Forall2 (WT cenv B0) [venv; Vprim pn] [wenv; INum n])
    by (constructor; [exact Hwenv | constructor; [constructor; exact Hpn | constructor]]).
  edestruct (fun_call_simT penv cenv B0 P Hglob f0 t0 xs0 body0 [venv; Vprim pn] [wenv; INum n] rho'' r Hf0 Hs0 Hrel)
    as (w' & Hw' & Hevf & Har & Hne).
  { exact (simT penv cenv pr B0 P Hglob Hprims Hag Hord Hnb Hquot Hret rho'' body0 r k' Hr). }
  assert (Happly : ip_decl P "pg_main_apply"%bs = Some main_apply).
  { apply (Hip main_apply); [| reflexivity].
    rewrite Hp. apply in_or_app. right. apply in_or_app. right. right. left. reflexivity. }
  assert (Hcall : evals (fun m => call_decl P m "pg_main_apply"%bs [INum n]) w').
  { eapply evals_call_decl; [exact Happly | reflexivity |]. cbn [bind_params param_vars map combine rev app].
    eapply evals_CLet; [eapply evals_fap; [reflexivity | exact Hmain_ev] |].
    eapply evals_CLet; [eapply evals_oproj; reflexivity |].
    eapply evals_CLet; [eapply evals_oproj; reflexivity |].
    eapply evals_CLet; [eapply evals_ap; [reflexivity | reflexivity |] |].
    - apply evals_apply_pap; [exact Har | apply Hne, Hpg | exact Hevf].
    - apply evals_CRet. reflexivity. }
  destruct Hcall as [m Hm]. exists m, w'. split; [apply Hm; lia | exact Hw'].
Qed.
