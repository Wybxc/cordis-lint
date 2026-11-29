(** Publication replay preserves structural receipt counts.
    The same counts extend the chronological accessibility bound. *)
From Stdlib Require Import List PeanoNat Lia.
Require JointDirectProjection JointGenerationBudget JointRankedGenerationBound
  DirectLifecycleWorkBudget PublicationProjectionBounds RankedGenerationBound RankedComputationProgress.
Import ListNotations.
Module PublicationLifecycleWork.
Module P := JointDirectProjection.DirectProjection.
Module M := PublicationProjectionBounds.PublicationWorkBounds.
Module W := DirectLifecycleWorkBudget.LifecycleWorkBudget.
Module R := RankedGenerationBound.RankedGeneration.
Module G := JointGenerationBudget.ChronologicalGenerationBudget.
Module B := JointRankedGenerationBound.ChronologicalRankedGeneration.
Module C := RankedComputationProgress.RankedComputation.
Import P.

Definition chronological_work (event : @X.Command J.Command) :=
  match direct_action event with
  | Some command => W.structural_work command
  | None => 0
  end.

Lemma chronological_work_counts_exact_direct_receipts word :
  M.tally chronological_work word = W.A.sum_by W.structural_work (only_direct word).
Proof.
  unfold only_direct. induction word as [|event rest IH]; [reflexivity|].
  cbn [M.tally flat_map].
  unfold chronological_work at 1.
  destruct (direct_action event); cbn [app W.A.sum_by Nat.add]; now rewrite IH.
Qed.

Theorem publication_replay_preserves_physical_work s commands :
  M.tally chronological_work (M.actual_word s commands) =
    M.tally chronological_work (M.accepted_original s commands).
Proof.
  apply M.expanded_replay_preserves_neutral_tally.
  intros event Internal. destruct Internal; reflexivity.
Qed.

Theorem accepted_publication_trace_bounds_structural_work commands catalog order inputs :
  DirectTableDomain.DirectTableKeys.subtable
    (D.declarations (M.direct_endpoint JointLifecycle.PublicationReplay.initial commands)) catalog ->
  RankedRootViews.RootViewRank.Realm.fixed_catalog_order catalog = Some order ->
  B.management_inputs (M.accepted_original JointLifecycle.PublicationReplay.initial commands) <= inputs ->
  M.tally chronological_work (M.accepted_original JointLifecycle.PublicationReplay.initial commands) <=
    (21 * R.catalog_cap D.max_effects catalog + 5) * B.catalog_generation_limit catalog order inputs.
Proof.
  intros Catalog Order Inputs.
  rewrite <- publication_replay_preserves_physical_work, chronological_work_counts_exact_direct_receipts.
  pose proof (PublicationProjection.ExpandedPublication.expanded_replay_is_exact_chronological_execution
     JointLifecycle.PublicationReplay.initial commands) as Chronology.
  pose proof (accepted_chronology_projects_exact_direct_run _ _ _ Chronology) as Direct.
  assert (Cap : SelectedSpawnBudget.SelectedSpawn.catalog_effects_capped
    (D.declarations (M.direct_endpoint JointLifecycle.PublicationReplay.initial commands))
    (R.catalog_cap D.max_effects catalog)).
  { intros component declaration Located. exact (R.catalog_cap_bounds_lookup D.max_effects catalog component declaration (Catalog component declaration Located)). }
  eapply Nat.le_trans.
  - eapply W.accepted_direct_structural_work_is_bounded; [exact Direct|exact Cap].
  - rewrite G.direct_births_match_actual_begins, M.expanded_replay_preserves_exact_generation_births.
    apply Nat.mul_le_mono_l. now apply M.publication_replay_carries_ranked_physical_generation_bound.
Qed.
Lemma chronological_work_additive left right :
  M.tally chronological_work (left ++ right) =
  M.tally chronological_work left + M.tally chronological_work right.
Proof.
  induction left as [|event rest IH]; cbn [app M.tally]; [reflexivity|].
  now rewrite IH, Nat.add_assoc.
Qed.

Lemma chronological_prefix_bounds_structural_work word after catalog order inputs :
  C.run Joined.initial word = Some after ->
  C.within catalog after ->
  RankedRootViews.RootViewRank.Realm.fixed_catalog_order catalog = Some order ->
  B.management_inputs word <= inputs ->
  M.tally chronological_work word <=
    (21 * R.catalog_cap D.max_effects catalog + 5) * B.catalog_generation_limit catalog order inputs.
Proof.
  intros Run Catalog Order Inputs.
  pose proof (accepted_chronology_projects_exact_direct_run _ _ _ Run) as Direct.
  assert (Cap : SelectedSpawnBudget.SelectedSpawn.catalog_effects_capped
    (D.declarations (J.direct (X.base after))) (R.catalog_cap D.max_effects catalog)).
  { intros component declaration Located.
    exact (R.catalog_cap_bounds_lookup D.max_effects catalog component declaration
      (Catalog component declaration Located)). }
  rewrite chronological_work_counts_exact_direct_receipts.
  eapply Nat.le_trans.
  - eapply W.accepted_direct_structural_work_is_bounded; [exact Direct|exact Cap].
  - rewrite G.direct_births_match_actual_begins. apply Nat.mul_le_mono_l.
    eapply B.accepted_chronological_prefix_bounds_physical_begins; eauto.
Qed.

Definition selected_work watches word :=
  C.selected_work watches word + M.tally chronological_work word.

Lemma selected_work_additive watches left right :
  selected_work watches (left ++ right) = selected_work watches left + selected_work watches right.
Proof.
  unfold selected_work. rewrite C.selected_work_additive, chronological_work_additive. lia.
Qed.

(** In the checked ranked envelope, continuations that spend a receipt
    of structural work, begin a physical generation or start a listed
    watcher are well-founded after the last root installation or restart. *)
Theorem ranked_suffixes_spending_structural_work_are_accessible catalog order prefix start watches :
  C.run Joined.initial prefix = Some start ->
  RankedRootViews.RootViewRank.Realm.fixed_catalog_order catalog = Some order ->
  Acc (C.A.moves (C.continuations catalog) (selected_work watches)) start.
Proof.
  intros Prefix Order.
  set (inputs := B.management_inputs prefix).
  set (limit := B.catalog_generation_limit catalog order inputs).
  set (effects := R.catalog_cap D.max_effects catalog).
  eapply (C.A.bounded_continuations_accessible (C.continuations catalog) (selected_work watches)
    (C.continuations_compose catalog) (selected_work_additive watches) start
    (limit + length watches * (2 * limit) + (21 * effects + 5) * limit)).
  intros word after (Suffix & NoInputs & Catalog).
  pose proof (C.run_app _ _ _ _ _ Prefix Suffix) as Run.
  assert (Budget : B.management_inputs (prefix ++ word) <= inputs).
  { unfold B.management_inputs, inputs. now rewrite filter_app, (C.no_management_inputs _ NoInputs), app_nil_r. }
  pose proof (chronological_prefix_bounds_structural_work _ _ _ _ _ Run Catalog Order Budget) as Work.
  pose proof (B.accepted_chronological_prefix_bounds_physical_begins
    _ _ _ _ _ Run Catalog Order Budget) as Begins.
  assert (Attempts : forall watch, C.watch_attempts watch (prefix ++ word) <= 2 * limit).
  { intro watch. exact (B.accepted_chronological_prefix_bounds_grouped_attempts
      _ _ _ _ _ watch Run Catalog Order Budget). }
  pose proof (C.attempt_work_bounded watches _ _ Attempts) as Builds.
  fold limit effects in Work. fold limit in Begins.
  assert (Bound : selected_work watches (prefix ++ word) <=
      limit + length watches * (2 * limit) + (21 * effects + 5) * limit).
  { unfold selected_work, C.selected_work. lia. }
  rewrite selected_work_additive in Bound. lia.
Qed.

End PublicationLifecycleWork.
Print Assumptions PublicationLifecycleWork.publication_replay_preserves_physical_work.
Print Assumptions PublicationLifecycleWork.accepted_publication_trace_bounds_structural_work.
Print Assumptions PublicationLifecycleWork.ranked_suffixes_spending_structural_work_are_accessible.
