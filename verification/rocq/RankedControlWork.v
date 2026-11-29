(** Count accepted catalog declarations and one-shot root disposals in
    chronological replay and under publication expansion. *)
From Stdlib Require Import List PeanoNat Lia.
Require DirectControlWork DirectDisposeBudget RankedAdministrativeWork
  JointDirectProjection PublicationProjectionBounds RankedComputationProgress
  PublicationLifecycleWorkBudget RankedRootLevelBudget.
Import ListNotations.
Import JointDirectProjection.DirectProjection.
Import DirectSpawnBudget.SpawnBudget.
Import PublicationLifecycleWorkBudget.PublicationLifecycleWork.

Module RankedControl.
Local Abbreviation Event := (@X.Command J.Command).
Local Abbreviation declare_tick := DirectControlWork.ControlWork.declaration_tick.
Local Abbreviation dispose_tick := DirectDisposeBudget.DisposeBudget.dispose_tick.
Local Abbreviation install_tick := DirectDisposeBudget.DisposeBudget.install_tick.
Local Abbreviation Admin := RankedAdministrativeWork.RankedAdministration.combined_work.

Definition receipt_cost (direct_cost : D.Command -> nat) (event : Event) :=
  match direct_action event with
  | Some command => direct_cost command
  | None => 0
  end.

Lemma receipt_cost_counts_exact_direct_work direct_cost word :
  M.tally (receipt_cost direct_cost) word = sum_by direct_cost (only_direct word).
Proof.
  unfold only_direct. induction word as [|event rest IH]; [reflexivity|].
  cbn [M.tally flat_map]. unfold receipt_cost at 1.
  destruct (direct_action event); cbn [app sum_by Nat.add]; now rewrite IH.
Qed.

Lemma installations_are_management_inputs word :
  sum_by install_tick word <= RankedRootLevelBudget.RootLevelBudget.root_inputs word.
Proof.
  rewrite <- RankedAdministrativeWork.RankedAdministration.sum_of_root_inputs.
  apply sum_by_le. intros command _.
  destruct command;
    try (match goal with request : D.RequestKind |- _ => destruct request end);
    cbv [install_tick RankedAdministrativeWork.RankedAdministration.root_input
      RankedRootLevelBudget.RootLevelBudget.is_root_input]; lia.
Qed.

Definition control_work word :=
  M.tally (receipt_cost declare_tick) word + M.tally (receipt_cost dispose_tick) word.

Lemma control_work_additive left right :
  control_work (left ++ right) = control_work left + control_work right.
Proof.
  unfold control_work. rewrite !receipt_cost_counts_exact_direct_work.
  unfold only_direct. rewrite flat_map_app, !sum_by_append. lia.
Qed.

Theorem chronological_declarations_and_disposals_are_bounded word after catalog inputs :
  C.run Joined.initial word = Some after ->
  C.within catalog after ->
  B.management_inputs word <= inputs ->
  M.tally (receipt_cost declare_tick) word <= length catalog /\
  M.tally (receipt_cost dispose_tick) word <= inputs.
Proof.
  intros Run Catalog Inputs.
  pose proof (accepted_chronology_projects_exact_direct_run _ _ _ Run) as Direct.
  rewrite !receipt_cost_counts_exact_direct_work. split.
  - exact (DirectControlWork.ControlWork.accepted_declarations_bounded_by_catalog _ _ _ Direct Catalog).
  - eapply Nat.le_trans.
    + exact (DirectDisposeBudget.DisposeBudget.accepted_disposals_bounded_by_installations _ _ Direct).
    + eapply Nat.le_trans; [apply installations_are_management_inputs|].
      now rewrite B.projected_input_count_matches_actual_receipts.
Qed.

Theorem publication_replay_preserves_exact_control_counts s commands :
  M.tally (receipt_cost declare_tick) (M.actual_word s commands) =
    M.tally (receipt_cost declare_tick) (M.accepted_original s commands) /\
  M.tally (receipt_cost dispose_tick) (M.actual_word s commands) =
    M.tally (receipt_cost dispose_tick) (M.accepted_original s commands).
Proof.
  split; apply M.expanded_replay_preserves_neutral_tally;
    intros event Internal; destruct Internal; reflexivity.
Qed.

Theorem publication_declarations_and_disposals_are_bounded commands catalog inputs :
  DirectTableDomain.DirectTableKeys.subtable
    (D.declarations (M.direct_endpoint JointLifecycle.PublicationReplay.initial commands)) catalog ->
  B.management_inputs (M.accepted_original JointLifecycle.PublicationReplay.initial commands) <= inputs ->
  M.tally (receipt_cost declare_tick) (M.accepted_original JointLifecycle.PublicationReplay.initial commands) <= length catalog /\
  M.tally (receipt_cost dispose_tick) (M.accepted_original JointLifecycle.PublicationReplay.initial commands) <= inputs.
Proof.
  intros Catalog Inputs.
  destruct (publication_replay_preserves_exact_control_counts JointLifecycle.PublicationReplay.initial commands)
    as [Declare Dispose].
  rewrite <- Declare, <- Dispose.
  eapply chronological_declarations_and_disposals_are_bounded.
  - exact (PublicationProjection.ExpandedPublication.expanded_replay_is_exact_chronological_execution
      JointLifecycle.PublicationReplay.initial commands).
  - exact Catalog.
  - now rewrite M.expanded_replay_preserves_management_inputs.
Qed.

Definition weighted_work watches word := Admin watches word + control_work word.

Definition work_ceiling catalog order inputs (watches : list nat) :=
  let limit := B.catalog_generation_limit catalog order inputs in
  let effects := R.catalog_cap D.max_effects catalog in
  limit + length watches * (2 * limit) + (23 * effects + 7) * limit +
    2 * inputs + (length catalog + inputs).

Lemma weighted_work_additive watches left right :
  weighted_work watches (left ++ right) = weighted_work watches left + weighted_work watches right.
Proof.
  unfold weighted_work. rewrite RankedAdministrativeWork.RankedAdministration.combined_work_additive,
    control_work_additive. lia.
Qed.

Theorem chronological_prefix_bounds_weighted_ranked_work word after catalog order inputs watches :
  C.run Joined.initial word = Some after ->
  C.within catalog after ->
  RankedRootViews.RootViewRank.Realm.fixed_catalog_order catalog = Some order ->
  B.management_inputs word <= inputs ->
  weighted_work watches word <= work_ceiling catalog order inputs watches.
Proof.
  intros Run Catalog Order Inputs.
  pose proof (chronological_prefix_bounds_structural_work _ _ _ _ _ Run Catalog Order Inputs) as Structure.
  pose proof (RankedAdministrativeWork.RankedAdministration.chronological_prefix_bounds_administrative_work
    _ _ _ _ _ Run Catalog Order Inputs) as Administration.
  pose proof (B.accepted_chronological_prefix_bounds_physical_begins _ _ _ _ _ Run Catalog Order Inputs) as Begins.
  assert (Bound : forall watch, C.watch_attempts watch word <= 2 * B.catalog_generation_limit catalog order inputs).
  { intro watch. exact (B.accepted_chronological_prefix_bounds_grouped_attempts
      _ _ _ _ _ watch Run Catalog Order Inputs). }
  pose proof (C.attempt_work_bounded watches _ _ Bound) as Attempts.
  destruct (chronological_declarations_and_disposals_are_bounded _ _ _ _ Run Catalog Inputs)
    as [Declarations Disposals].
  unfold weighted_work, Admin, control_work, selected_work, C.selected_work, work_ceiling.
  set (effects := R.catalog_cap D.max_effects catalog) in *.
  set (limit := B.catalog_generation_limit catalog order inputs) in *.
  replace (23 * effects + 7) with ((21 * effects + 5) + (2 * effects + 2)) by lia.
  rewrite Nat.mul_add_distr_r. lia.
Qed.

Theorem ranked_suffixes_spending_weighted_work_are_accessible catalog order prefix start watches :
  C.run Joined.initial prefix = Some start ->
  RankedRootViews.RootViewRank.Realm.fixed_catalog_order catalog = Some order ->
  Acc (C.A.moves (C.continuations catalog) (weighted_work watches)) start.
Proof.
  intros Prefix Order.
  eapply (C.A.bounded_continuations_accessible (C.continuations catalog) (weighted_work watches)
    (C.continuations_compose catalog) (weighted_work_additive watches) start
    (work_ceiling catalog order (B.management_inputs prefix) watches)).
  intros word after (Suffix & NoInputs & Catalog).
  pose proof (C.run_app _ _ _ _ _ Prefix Suffix) as Run.
  assert (Inputs : B.management_inputs (prefix ++ word) <= B.management_inputs prefix).
  { unfold B.management_inputs.
    now rewrite filter_app, (C.no_management_inputs _ NoInputs), app_nil_r. }
  pose proof (chronological_prefix_bounds_weighted_ranked_work _ _ _ _ _ watches Run Catalog Order Inputs) as Total.
  rewrite weighted_work_additive in Total. lia.
Qed.

Lemma publication_replay_preserves_selected_attempts s commands watches :
  C.attempt_work watches (M.actual_word s commands) =
    C.attempt_work watches (M.accepted_original s commands).
Proof.
  induction watches as [|watch rest IH]; [reflexivity|].
  change (C.watch_attempts watch (M.actual_word s commands) + C.attempt_work rest (M.actual_word s commands) =
    C.watch_attempts watch (M.accepted_original s commands) +
      C.attempt_work rest (M.accepted_original s commands)).
  unfold C.watch_attempts. now rewrite M.expanded_replay_preserves_exact_managed_attempt_revisions, IH.
Qed.

Theorem publication_replay_preserves_weighted_work s commands watches :
  weighted_work watches (M.actual_word s commands) = weighted_work watches (M.accepted_original s commands).
Proof.
  destruct (publication_replay_preserves_exact_control_counts s commands) as [Declare Dispose].
  unfold weighted_work, Admin, selected_work, C.selected_work, control_work.
  now rewrite Declare, Dispose, publication_replay_preserves_selected_attempts,
    M.expanded_replay_preserves_exact_generation_births, publication_replay_preserves_physical_work,
    RankedAdministrativeWork.RankedAdministration.publication_replay_preserves_administrative_work.
Qed.

Theorem publication_prefix_bounds_weighted_ranked_work commands catalog order inputs watches :
  DirectTableDomain.DirectTableKeys.subtable
    (D.declarations (M.direct_endpoint JointLifecycle.PublicationReplay.initial commands)) catalog ->
  RankedRootViews.RootViewRank.Realm.fixed_catalog_order catalog = Some order ->
  B.management_inputs (M.accepted_original JointLifecycle.PublicationReplay.initial commands) <= inputs ->
  weighted_work watches (M.accepted_original JointLifecycle.PublicationReplay.initial commands) <=
    work_ceiling catalog order inputs watches.
Proof.
  intros Catalog Order Inputs.
  rewrite <- publication_replay_preserves_weighted_work.
  eapply chronological_prefix_bounds_weighted_ranked_work.
  - exact (PublicationProjection.ExpandedPublication.expanded_replay_is_exact_chronological_execution
      JointLifecycle.PublicationReplay.initial commands).
  - exact Catalog.
  - exact Order.
  - now rewrite M.expanded_replay_preserves_management_inputs.
Qed.

End RankedControl.
Print Assumptions RankedControl.chronological_declarations_and_disposals_are_bounded.
Print Assumptions RankedControl.publication_replay_preserves_exact_control_counts.
Print Assumptions RankedControl.publication_declarations_and_disposals_are_bounded.
Print Assumptions RankedControl.chronological_prefix_bounds_weighted_ranked_work.
Print Assumptions RankedControl.ranked_suffixes_spending_weighted_work_are_accessible.
Print Assumptions RankedControl.publication_replay_preserves_weighted_work.
Print Assumptions RankedControl.publication_prefix_bounds_weighted_ranked_work.
