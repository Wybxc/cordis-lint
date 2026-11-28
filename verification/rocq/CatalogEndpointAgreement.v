From Stdlib Require Import List Bool PeanoNat.
From Cordis Require Import Calculus Confluence Episode SpawnConf.
From CordisKeys Require Import Scoped ScopedSafety ScopedSpawn.
Require Import Extract.
Require CatalogRunTransport.
Require DirectScopedEndpoint DirectScopedAgreement DirectScopedPremises.
Import ListNotations.

Module CatalogAgreement.
Module T := CatalogRunTransport.CatalogTransport.
Module B := T.B.
Module E := DirectScopedEndpoint.ScopedEndpoint.
Module A := DirectScopedAgreement.DirectAgreement.
Module P := DirectScopedPremises.DirectScopedPremises.
Local Abbreviation Sigma := contrib_service.
Local Abbreviation Key := (Scoped.Key (N := nat)).
Local Abbreviation XC := (Scoped.XC (N := nat) (C := B.Alias)).
Local Abbreviation State := (@Calculus.State Key Sigma XC).
Local Abbreviation run rows := (Scoped.krun Nat.eq_dec Sigma (B.table rows)).
Local Abbreviation initial := (@Calculus.init Key Sigma XC).
Local Abbreviation norm rows := (ScopedSpawn.norm Nat.eq_dec Sigma (B.table rows)).
Local Abbreviation reachable rows := (Scoped.KReachable Nat.eq_dec Sigma (B.table rows)).
Local Abbreviation quiet rows := (ScopedProgress.kquiet Nat.eq_dec Sigma (B.table rows)).

Definition quiet_healthy rows (s : State) :=
  E.quiet_check Nat.eq_dec Sigma (B.table rows) s &&
  E.failure_free_check Sigma s && E.sl_invb Sigma s.

Lemma quiet_healthy_sound rows s : reachable rows s -> quiet_healthy rows s = true ->
  quiet rows s /\ NoFailed Sigma s /\ SLInv Sigma s.
Proof.
  intros R H. unfold quiet_healthy in H. rewrite !andb_true_iff in H.
  destruct H as [[Q N] S]. split; [|split].
  - exact (proj1 (E.quiet_check_reflects_reachable _ _ _ _ R) Q).
  - exact (proj1 (E.failure_free_check_reflects_reachable _ _ _ _ R) N).
  - apply (proj1 (E.sl_invb_spec Sigma s
      (fun n f => E.fiber_list_bound Nat.eq_dec Sigma (B.table rows) s n f R))); exact S.
Qed.

Lemma reachable_norm_safety rows s : reachable rows s ->
  Preservation.WF (Scoped.key_eq_dec Nat.eq_dec) Sigma (Scoped.prog' Nat.eq_dec Sigma (B.table rows))
    (norm rows s) /\ ScopedSafety.SI Nat.eq_dec Sigma (B.table rows) (norm rows s).
Proof.
  intro R.
  pose proof (Scoped.kwf_reachable Nat.eq_dec Sigma (B.table rows) s R) as WF.
  pose proof (ScopedSafety.si_reachable Nat.eq_dec Sigma (B.table rows) s R) as SI.
  unfold ScopedSpawn.norm. split.
  - eapply ScopedSpawn.rf_wf; [exact WF|apply ScopedSpawn.rf_norm].
  - eapply ScopedSpawn.si_rf; [exact WF|exact SI|apply ScopedSpawn.rf2_norm].
Qed.

Definition final_agreement rows (left right : State) :=
  AgreeL Sigma (E.root_slot_label (norm rows left)) (E.root_slot_label (norm rows right))
    (norm rows left) (norm rows right) /\
  (forall name, Scoped.select Nat.eq_dec Sigma (B.table rows) left name =
    Scoped.select Nat.eq_dec Sigma (B.table rows) right name /\
    Scoped.tied Nat.eq_dec Sigma (B.table rows) left name =
    Scoped.tied Nat.eq_dec Sigma (B.table rows) right name).

(** Finite endpoint checks for actual runs over one fixed final table.
    These are required-shadow observations; full optional captures live
    in the direct checker and are not reflected by this projection. *)
Theorem certified_final_runs_agree rows ranks labels1 labels2 left right :
  P.manifest_certified rows ranks = true ->
  Forall B.non_reaction labels1 -> Forall B.non_reaction labels2 ->
  run rows initial labels1 = Some left -> run rows initial labels2 = Some right ->
  quiet_healthy rows left = true -> quiet_healthy rows right = true ->
  E.matching_root_signatures (norm rows left) (norm rows right) = true ->
  final_agreement rows left right.
Proof.
  intros Manifest NoReact1 NoReact2 R1 R2 Q1 Q2 Roots.
  apply P.certified_manifest_premises in Manifest as (Bound & Total & Rank & RankBound & Inherited).
  assert (K1 : reachable rows left) by (exists labels1; exact R1).
  assert (K2 : reachable rows right) by (exists labels2; exact R2).
  destruct (quiet_healthy_sound _ _ K1 Q1) as (Quiet1 & Clean1 & Stack1).
  destruct (quiet_healthy_sound _ _ K2 Q2) as (Quiet2 & Clean2 & Stack2).
  destruct (reachable_norm_safety _ _ K1) as [WF1 SI1].
  destruct (reachable_norm_safety _ _ K2) as [WF2 SI2].
  destruct (E.matching_root_signatures_imply_agreement_premises
    _ _ _ WF1 WF2 SI1 SI2 Roots) as (Inj1 & Inj2 & Match1 & Match2).
  pose proof (A.scoped_shadow_run_preserves_pinv rows (P.manifest_bound rows) (P.manifest_rank ranks)
    Bound Total Rank _ _ _ NoReact1 (Episode.pinv_init _ _ _ _) R1) as Ledger1.
  pose proof (A.scoped_shadow_run_preserves_pinv rows (P.manifest_bound rows) (P.manifest_rank ranks)
    Bound Total Rank _ _ _ NoReact2 (Episode.pinv_init _ _ _ _) R2) as Ledger2.
  unfold final_agreement.
  eapply A.normalized_quiet_endpoints_agree.
  - exact Rank.
  - exact RankBound.
  - exact Inherited.
  - exact Ledger1.
  - exact Ledger2.
  - exact Stack1.
  - exact Stack2.
  - now apply ScopedSafety.si_reachable.
  - now apply ScopedSafety.si_reachable.
  - exact Quiet1.
  - exact Quiet2.
  - exact Clean1.
  - exact Clean2.
  - exact Inj1.
  - exact Inj2.
  - exact Match1.
  - exact Match2.
Qed.

Theorem certified_late_admission_agrees_with_final_assembly old final admitted ranks
    prefix suffix assembly mid late static :
  (forall c, admitted c -> B.row_at old c = B.row_at final c) ->
  (forall c d, admitted c -> In (B.Child d) (B.body (B.row_at old c)) -> admitted d) ->
  Forall (T.old_label admitted) prefix ->
  Forall B.non_reaction prefix -> Forall B.non_reaction suffix -> Forall B.non_reaction assembly ->
  run old initial prefix = Some mid -> run final mid suffix = Some late ->
  run final initial assembly = Some static ->
  P.manifest_certified final ranks = true ->
  quiet_healthy final late = true -> quiet_healthy final static = true ->
  E.matching_root_signatures (norm final late) (norm final static) = true ->
  final_agreement final late static.
Proof.
  intros Immutable Closed Old SafePrefix SafeSuffix SafeAssembly Prefix Suffix Assembly Manifest Late Static Roots.
  pose proof (T.late_admission_replays_in_final_catalog old final admitted Immutable Closed
    _ _ _ _ Old Prefix Suffix) as FullRun.
  eapply certified_final_runs_agree; [exact Manifest| |exact SafeAssembly|exact FullRun|exact Assembly|exact Late|exact Static|exact Roots].
  now apply Forall_app.
Qed.


Corollary certified_catalog_extension_endpoints_agree old final ranks prefix suffix assembly mid late static :
  T.manifest_extension old final = true ->
  Forall (T.old_label (T.old_source old)) prefix ->
  Forall B.non_reaction prefix -> Forall B.non_reaction suffix -> Forall B.non_reaction assembly ->
  run old initial prefix = Some mid -> run final mid suffix = Some late ->
  run final initial assembly = Some static ->
  P.manifest_certified final ranks = true ->
  quiet_healthy final late = true -> quiet_healthy final static = true ->
  E.matching_root_signatures (norm final late) (norm final static) = true ->
  final_agreement final late static.
Proof.
  intros Extension. apply T.certified_manifest_extension in Extension as [Immutable Closed].
  exact (certified_late_admission_agrees_with_final_assembly old final (T.old_source old) ranks
    prefix suffix assembly mid late static Immutable Closed).
Qed.

End CatalogAgreement.

Print Assumptions CatalogAgreement.certified_late_admission_agrees_with_final_assembly.
Print Assumptions CatalogAgreement.certified_catalog_extension_endpoints_agree.
