(** Extend the checked rank bound with failure, startup settlement, and
    removal. All weights count accepted receipts of the original checker. *)
From Stdlib Require Import List PeanoNat Lia.
Require DirectAdministrativeBudget JointLifecycle PublicationProjection
  PublicationLifecycleWorkBudget RankedRootLevelBudget.
Import ListNotations.

Import DirectSpawnBudget.SpawnBudget.
Import JointDirectProjection.DirectProjection.
Import PublicationLifecycleWorkBudget.PublicationLifecycleWork.

Module RankedAdministration.
Local Abbreviation instance_grant := DirectAdministrativeBudget.AdministrativeBudget.instance_grant.
Local Abbreviation startup_grant := DirectAdministrativeBudget.AdministrativeBudget.startup_grant.
Local Abbreviation administrative_grant := DirectAdministrativeBudget.AdministrativeBudget.administrative_grant.
Local Abbreviation direct_administrative_work := DirectAdministrativeBudget.AdministrativeBudget.administrative_work.
Local Abbreviation birth := DirectGenerationBudget.DirectBudget.birth.
Local Abbreviation births := DirectGenerationBudget.DirectBudget.births.
Local Abbreviation root_inputs := RankedRootLevelBudget.RootLevelBudget.root_inputs.
Local Abbreviation is_root_input := RankedRootLevelBudget.RootLevelBudget.is_root_input.

Definition root_input command := if is_root_input command then 1 else 0.
Definition birth_weight command := length (birth command).

Lemma sum_of_root_inputs word : sum_by root_input word = root_inputs word.
Proof.
  rewrite RankedRootLevelBudget.RootLevelBudget.root_input_count_reads_actual_allocations_and_restart_commands.
  induction word as [|command rest IH]; [reflexivity|].
  cbn [sum_by filter]. unfold root_input at 1.
  destruct (is_root_input command); cbn [length Nat.add]; lia.
Qed.

Lemma sum_of_birth_weights word : sum_by birth_weight word = length (births word).
Proof.
  unfold births. induction word as [|command rest IH]; [reflexivity|].
  cbn [sum_by birth_weight flat_map]. now rewrite length_app, IH.
Qed.

Lemma sum_of_scaled_weights {Event} (weight : Event -> nat) factor word :
  sum_by (fun event => factor * weight event) word = factor * sum_by weight word.
Proof.
  induction word as [|event rest IH]; cbn [sum_by]; [now rewrite Nat.mul_0_r|].
  now rewrite IH, Nat.mul_add_distr_l.
Qed.

Lemma direct_administrative_grants_within_rank_inputs word :
  sum_by administrative_grant word <=
    2 * root_inputs word + 2 * sum_by child_allocation word +
    (length (births word) + sum_by startup_grant word).
Proof.
  rewrite <- sum_of_root_inputs, <- sum_of_birth_weights.
  rewrite <- !sum_of_scaled_weights, <- !sum_by_add.
  apply sum_by_le. intros command _.
  change (administrative_grant command <= 2 * root_input command + 2 * child_allocation command +
    (birth_weight command + startup_grant command)).
  destruct command;
    try (match goal with request : D.RequestKind |- _ => destruct request end);
    cbv [administrative_grant instance_grant startup_grant root_input is_root_input
      child_allocation birth_weight birth length]; lia.
Qed.

Theorem direct_administrative_work_bounded word after cap :
  D.run_checked D.initial word = Some after ->
  SelectedSpawnBudget.SelectedSpawn.catalog_effects_capped (D.declarations after) cap ->
  sum_by direct_administrative_work word <=
    2 * root_inputs word + (2 * cap + 2) * length (births word).
Proof.
  intros Run Cap.
  pose proof (DirectAdministrativeBudget.AdministrativeBudget.accepted_administrative_receipts_bounded_by_creation_and_retry _ _ Run) as Work.
  pose proof (direct_administrative_grants_within_rank_inputs word) as Grants.
  pose proof (DirectAdministrativeBudget.AdministrativeBudget.accepted_startup_entries_bounded_by_physical_begins _ _ Run) as Entries.
  pose proof (DirectAdministrativeBudget.AdministrativeBudget.accepted_children_bounded_by_effect_cap _ _ _ Run Cap) as Children.
  rewrite Nat.mul_add_distr_r, <- Nat.mul_assoc. lia.
Qed.

Definition administrative_work (event : @X.Command J.Command) :=
  match direct_action event with Some command => direct_administrative_work command | None => 0 end.

Lemma administrative_work_counts_direct_receipts word :
  M.tally administrative_work word = sum_by direct_administrative_work (only_direct word).
Proof.
  unfold only_direct. induction word as [|event rest IH]; [reflexivity|].
  cbn [M.tally flat_map]. unfold administrative_work at 1.
  destruct (direct_action event); cbn [app sum_by Nat.add]; now rewrite IH.
Qed.

Lemma administrative_work_additive left right :
  M.tally administrative_work (left ++ right) =
  M.tally administrative_work left + M.tally administrative_work right.
Proof.
  rewrite !administrative_work_counts_direct_receipts.
  unfold only_direct. now rewrite flat_map_app, sum_by_append.
Qed.

Theorem chronological_prefix_bounds_administrative_work word after catalog order inputs :
  C.run Joined.initial word = Some after ->
  C.within catalog after ->
  RankedRootViews.RootViewRank.Realm.fixed_catalog_order catalog = Some order ->
  B.management_inputs word <= inputs ->
  M.tally administrative_work word <=
    2 * inputs + (2 * R.catalog_cap D.max_effects catalog + 2) *
      B.catalog_generation_limit catalog order inputs.
Proof.
  intros Run Catalog Order Inputs.
  pose proof (accepted_chronology_projects_exact_direct_run _ _ _ Run) as Direct.
  assert (Cap : SelectedSpawnBudget.SelectedSpawn.catalog_effects_capped
    (D.declarations (J.direct (X.base after))) (R.catalog_cap D.max_effects catalog)).
  { intros component declaration Located. exact (R.catalog_cap_bounds_lookup
      D.max_effects catalog component declaration (Catalog component declaration Located)). }
  rewrite administrative_work_counts_direct_receipts.
  eapply Nat.le_trans; [exact (direct_administrative_work_bounded _ _ _ Direct Cap)|].
  rewrite G.direct_births_match_actual_begins, B.projected_input_count_matches_actual_receipts.
  apply Nat.add_le_mono; apply Nat.mul_le_mono_l; [exact Inputs|].
  eapply B.accepted_chronological_prefix_bounds_physical_begins; eauto.
Qed.

Definition combined_work watches word :=
  PublicationLifecycleWorkBudget.PublicationLifecycleWork.selected_work watches word + M.tally administrative_work word.

Lemma combined_work_additive watches left right :
  combined_work watches (left ++ right) = combined_work watches left + combined_work watches right.
Proof.
  unfold combined_work. rewrite PublicationLifecycleWorkBudget.PublicationLifecycleWork.selected_work_additive, administrative_work_additive. lia.
Qed.

Theorem ranked_suffixes_spending_lifecycle_or_administrative_work_are_accessible catalog order prefix start watches :
  C.run Joined.initial prefix = Some start ->
  RankedRootViews.RootViewRank.Realm.fixed_catalog_order catalog = Some order ->
  Acc (C.A.moves (C.continuations catalog) (combined_work watches)) start.
Proof.
  intros Prefix Order.
  set (inputs := B.management_inputs prefix).
  set (limit := B.catalog_generation_limit catalog order inputs).
  set (effects := R.catalog_cap D.max_effects catalog).
  eapply (C.A.bounded_continuations_accessible (C.continuations catalog) (combined_work watches)
    (C.continuations_compose catalog) (combined_work_additive watches) start
    (limit + length watches * (2 * limit) + (23 * effects + 7) * limit + 2 * inputs)).
  intros word after (Suffix & NoInputs & Catalog).
  pose proof (C.run_app _ _ _ _ _ Prefix Suffix) as Run.
  assert (Budget : B.management_inputs (prefix ++ word) <= inputs).
  { unfold B.management_inputs, inputs.
    now rewrite filter_app, (C.no_management_inputs _ NoInputs), app_nil_r. }
  pose proof (PublicationLifecycleWorkBudget.PublicationLifecycleWork.chronological_prefix_bounds_structural_work _ _ _ _ _ Run Catalog Order Budget) as Work.
  pose proof (chronological_prefix_bounds_administrative_work _ _ _ _ _ Run Catalog Order Budget) as Admin.
  pose proof (B.accepted_chronological_prefix_bounds_physical_begins
    _ _ _ _ _ Run Catalog Order Budget) as Begins.
  assert (Attempts : forall watch, C.watch_attempts watch (prefix ++ word) <= 2 * limit).
  { intro watch. exact (B.accepted_chronological_prefix_bounds_grouped_attempts
      _ _ _ _ _ watch Run Catalog Order Budget). }
  pose proof (C.attempt_work_bounded watches _ _ Attempts) as Builds.
  fold limit effects in Work, Admin. fold limit in Begins.
  assert (Bound : combined_work watches (prefix ++ word) <=
      limit + length watches * (2 * limit) + (23 * effects + 7) * limit + 2 * inputs).
  { unfold combined_work, PublicationLifecycleWorkBudget.PublicationLifecycleWork.selected_work, C.selected_work.
    replace (23 * effects + 7) with ((21 * effects + 5) + (2 * effects + 2)) by lia.
    rewrite Nat.mul_add_distr_r. lia. }
  rewrite combined_work_additive in Bound. lia.
Qed.

Theorem publication_replay_preserves_administrative_work s commands :
  M.tally administrative_work (M.actual_word s commands) =
  M.tally administrative_work (M.accepted_original s commands).
Proof.
  apply M.expanded_replay_preserves_neutral_tally.
  intros event Internal. destruct Internal; reflexivity.
Qed.

Theorem accepted_publication_trace_bounds_lifecycle_and_administrative_work commands catalog order inputs :
  DirectTableDomain.DirectTableKeys.subtable
    (D.declarations (M.direct_endpoint JointLifecycle.PublicationReplay.initial commands)) catalog ->
  RankedRootViews.RootViewRank.Realm.fixed_catalog_order catalog = Some order ->
  B.management_inputs (M.accepted_original JointLifecycle.PublicationReplay.initial commands) <= inputs ->
  M.tally PublicationLifecycleWorkBudget.PublicationLifecycleWork.chronological_work (M.accepted_original JointLifecycle.PublicationReplay.initial commands) +
    M.tally administrative_work (M.accepted_original JointLifecycle.PublicationReplay.initial commands) <=
    (23 * R.catalog_cap D.max_effects catalog + 7) *
      B.catalog_generation_limit catalog order inputs + 2 * inputs.
Proof.
  intros Catalog Order Inputs.
  pose proof (PublicationLifecycleWorkBudget.PublicationLifecycleWork.accepted_publication_trace_bounds_structural_work _ _ _ _ Catalog Order Inputs) as Work.
  rewrite <- publication_replay_preserves_administrative_work.
  pose proof (PublicationProjection.ExpandedPublication.expanded_replay_is_exact_chronological_execution
    JointLifecycle.PublicationReplay.initial commands) as Accepted.
  assert (PhysicalInputs : B.management_inputs (M.actual_word JointLifecycle.PublicationReplay.initial commands) <= inputs).
  { now rewrite M.expanded_replay_preserves_management_inputs. }
  pose proof (chronological_prefix_bounds_administrative_work _ _ _ _ _
    Accepted Catalog Order PhysicalInputs) as Admin.
  set (cap := R.catalog_cap D.max_effects catalog) in *.
  set (limit := B.catalog_generation_limit catalog order inputs) in *.
  replace (23 * cap + 7) with ((21 * cap + 5) + (2 * cap + 2)) by lia.
  rewrite Nat.mul_add_distr_r.
  replace ((21 * cap + 5) * limit + (2 * cap + 2) * limit + 2 * inputs)
    with ((21 * cap + 5) * limit + (2 * inputs + (2 * cap + 2) * limit)) by lia.
  apply Nat.add_le_mono.
  - exact Work.
  - exact Admin.
Qed.

End RankedAdministration.
Print Assumptions RankedAdministration.direct_administrative_work_bounded.
Print Assumptions RankedAdministration.chronological_prefix_bounds_administrative_work.
Print Assumptions RankedAdministration.ranked_suffixes_spending_lifecycle_or_administrative_work_are_accessible.
Print Assumptions RankedAdministration.accepted_publication_trace_bounds_lifecycle_and_administrative_work.
