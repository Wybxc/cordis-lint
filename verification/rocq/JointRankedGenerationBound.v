(** Project the finite generation bound back to original chronological
    receipts. Callback-issued requests and host requests are counted alike. *)
From Stdlib Require Import List PeanoNat Lia.
Require JointDirectProjection JointGenerationBudget RankedGenerationBound
  RankedRootViews RankedRootLevelBudget DirectTableDomain ReactiveCutAutomatic.
Import ListNotations.
Import JointDirectProjection.DirectProjection.

Module ChronologicalRankedGeneration.
Local Abbreviation Command := (@X.Command J.Command).
Local Abbreviation direct_state state := (J.direct (X.base state)).
Local Abbreviation root_input := RankedRootLevelBudget.RootLevelBudget.is_root_input.
Local Abbreviation allocation_or_restart_count := RankedRootLevelBudget.RootLevelBudget.root_inputs.
Local Abbreviation generation_limit := RankedGenerationBound.RankedGeneration.generation_limit.
Local Abbreviation catalog_cap := RankedGenerationBound.RankedGeneration.catalog_cap.
Local Abbreviation actual_begins := JointGenerationBudget.ChronologicalGenerationBudget.actual_begins.

Definition management_input (action : Command) :=
  match action with
  | X.Lifecycle (J.Lifecycle command) => root_input command
  | X.Lifecycle (J.RealmRoot _ _ _ _) => true
  | _ => false
  end.

Definition management_inputs word := length (filter management_input word).

Lemma direct_input_matches_actual_receipt action :
  match direct_action action with Some command => root_input command | None => false end =
  management_input action.
Proof.
  destruct action; try reflexivity.
  - destruct command; cbn [direct_action physical_command direct_label J.plain_command];
      try reflexivity.
    destruct order_key; reflexivity.
  - destruct authority as [[alias member]|]; reflexivity.
Qed.

Lemma projected_input_count_matches_actual_receipts word :
  allocation_or_restart_count (only_direct word) = management_inputs word.
Proof.
  rewrite RankedRootLevelBudget.RootLevelBudget.root_input_count_reads_actual_allocations_and_restart_commands.
  unfold management_inputs.
  induction word as [|action tail IH]; [reflexivity|].
  unfold only_direct in *. cbn [flat_map].
  pose proof (direct_input_matches_actual_receipt action) as Input.
  destruct (direct_action action) as [command|]; cbn [app filter] in *;
    rewrite <- Input; try exact IH.
  now destruct (root_input command); cbn [length]; rewrite IH.
Qed.

Definition catalog_generation_limit catalog (order : list nat) inputs :=
  generation_limit inputs (catalog_cap D.max_effects catalog)
    (catalog_cap (fun row => length (D.requirements row)) catalog) (S (length order)).

Theorem accepted_chronological_prefix_bounds_physical_begins word after catalog order inputs :
  X.run Joined.adapter Joined.initial word = Some after ->
  DirectTableDomain.DirectTableKeys.subtable (D.declarations (direct_state after)) catalog ->
  RankedRootViews.RootViewRank.Realm.fixed_catalog_order catalog = Some order ->
  management_inputs word <= inputs ->
  length (actual_begins word) <= catalog_generation_limit catalog order inputs.
Proof.
  intros Run Catalog Order Inputs.
  destruct (RankedRootViews.RootViewRank.fixed_catalog_supplies_root_view_rank _ _ Order)
    as (rank & Bound & Ranked).
  rewrite <- JointGenerationBudget.ChronologicalGenerationBudget.direct_births_match_actual_begins.
  eapply (RankedGenerationBound.RankedGeneration.accepted_prefix_generations_within_ranked_budget
    rank (S (length order)) inputs catalog (only_direct word) (direct_state after)).
  - exact (accepted_chronology_projects_exact_direct_run _ _ _ Run).
  - exact Catalog.
  - exact Ranked.
  - intros component declaration Found. specialize (Bound component). lia.
  - now rewrite projected_input_count_matches_actual_receipts.
Qed.

Theorem accepted_chronological_prefix_bounds_grouped_attempts word after catalog order inputs watch :
  X.run Joined.adapter Joined.initial word = Some after ->
  DirectTableDomain.DirectTableKeys.subtable (D.declarations (direct_state after)) catalog ->
  RankedRootViews.RootViewRank.Realm.fixed_catalog_order catalog = Some order ->
  management_inputs word <= inputs ->
  length (ReactiveCutAutomatic.AutomaticCutBound.R.attempts_at watch
    (ReactiveCutAutomatic.AutomaticCutBound.managed_word word)) <=
    2 * catalog_generation_limit catalog order inputs.
Proof.
  intros Run Catalog Order Inputs.
  pose proof (ReactiveCutAutomatic.AutomaticCutBound.accepted_chronology_attempts_are_bounded_by_publications_and_closes
    _ _ _ watch Run) as Attempts.
  pose proof (JointGenerationBudget.ChronologicalGenerationBudget.accepted_chronological_sources_at_most_twice_begins
    _ _ Run) as Sources.
  pose proof (accepted_chronological_prefix_bounds_physical_begins _ _ _ _ _ Run Catalog Order Inputs) as Total.
  lia.
Qed.

Corollary completed_chronology_has_bounded_physical_begins word after sealed :
  X.run Joined.adapter Joined.initial word = Some after ->
  X.next Joined.adapter after (X.Lifecycle J.JointComplete) = Some sealed ->
  exists order,
    RankedRootViews.RootViewRank.Realm.fixed_catalog_order (D.declarations (direct_state after)) = Some order /\
    length (actual_begins word) <=
      catalog_generation_limit (D.declarations (direct_state after)) order (management_inputs word).
Proof.
  intros Run Complete.
  destruct (Joined.chronological_complete_has_fixed_catalog_order _ _ Complete) as [order Order].
  exists order. split; [exact Order|].
  eapply accepted_chronological_prefix_bounds_physical_begins; [exact Run| |exact Order|reflexivity].
  intros component row Found. exact Found.
Qed.

End ChronologicalRankedGeneration.
Print Assumptions ChronologicalRankedGeneration.accepted_chronological_prefix_bounds_physical_begins.
Print Assumptions ChronologicalRankedGeneration.accepted_chronological_prefix_bounds_grouped_attempts.
Print Assumptions ChronologicalRankedGeneration.completed_chronology_has_bounded_physical_begins.
