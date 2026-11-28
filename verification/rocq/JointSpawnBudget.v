(** Account for child allocations in the actual joint chronology, using
    the budgets granted by the accepted direct transitions. *)
From Stdlib Require Import List Lia.
Require JointDirectProjection DirectSpawnBudget DirectCatalogRank.
Import ListNotations.

Module JointSpawn.
Module P := JointDirectProjection.DirectProjection.
Module S := DirectSpawnBudget.SpawnBudget.
Module F := DirectCatalogRank.FinalCatalogRank.
Module Joined := P.Joined.
Module D := P.D.
Module J := P.J.
Module X := P.X.

Local Abbreviation Command := (@X.Command J.Command).

Definition actual_spawn action :=
  match action with X.Lifecycle (J.Lifecycle (D.Spawn _ _ _ _)) => 1 | _ => 0 end.

Lemma direct_spawn_matches_actual_action (action : Command) :
  match P.direct_action action with Some command => S.child_allocation command | None => 0 end =
  actual_spawn action.
Proof.
  destruct action; try reflexivity.
  - destruct command; cbn [P.direct_action P.physical_command P.direct_label J.plain_command];
      try reflexivity.
    destruct order_key; reflexivity.
  - destruct authority as [[alias member]|]; reflexivity.
Qed.

Lemma direct_child_count_matches_actual_spawns word :
  S.sum_by S.child_allocation (P.only_direct word) = S.sum_by actual_spawn word.
Proof.
  induction word as [|action rest IH]; [reflexivity|].
  unfold P.only_direct in *. cbn [flat_map].
  pose proof (direct_spawn_matches_actual_action action) as Allocated.
  destruct (P.direct_action action); cbn [app S.sum_by] in *; lia.
Qed.

Theorem accepted_chronological_children_within_allocated_budgets word after :
  X.run Joined.adapter Joined.initial word = Some after ->
  S.sum_by actual_spawn word <= S.allocated_in S.declared_budget D.initial (P.only_direct word).
Proof.
  intro Run. rewrite <- direct_child_count_matches_actual_spawns.
  eapply S.direct_trace_total_children_within_allocated_budgets.
  exact (P.accepted_chronology_projects_exact_direct_run _ _ _ Run).
Qed.

Theorem completed_chronology_has_one_rank_for_all_spawns after sealed :
  X.next Joined.adapter after (X.Lifecycle J.JointComplete) = Some sealed ->
  exists order (rank : nat -> nat),
    F.R.fixed_catalog_order (D.declarations (J.direct (X.base after))) = Some order /\
    (forall component, rank component <= length order) /\
    (forall prefix before parent child child_component slot next suffix,
      X.run Joined.adapter Joined.initial prefix = Some before ->
      X.next Joined.adapter before (X.Lifecycle (J.Lifecycle (D.Spawn parent child child_component slot))) = Some next ->
      X.run Joined.adapter next suffix = Some after ->
      exists e owner,
        D.episode_at (J.direct (X.base before)) parent = Some e /\
        D.instance_of (J.direct (X.base before)) e = Some owner /\
        rank (D.component owner) < rank child_component).
Proof.
  intros Complete.
  destruct (F.completed_catalog_rank_applies_to_reachable_prefixes _ _ Complete)
    as (order & rank & Order & Bound & _ & RankPrefixes).
  exists order, rank. repeat split; try assumption.
  intros prefix before parent child child_component slot next suffix Prefix Spawn Suffix.
  set (command := X.Lifecycle (J.Lifecycle (D.Spawn parent child child_component slot))).
  assert (Extended : X.run Joined.adapter before (command :: suffix) = Some after).
  { cbn [X.run]. unfold command. now rewrite Spawn. }
  pose proof (RankPrefixes _ _ _ Prefix Extended) as Ranked.
  pose proof (P.chronological_step_keeps_exact_direct_state _ _ _ Spawn) as Step.
  change (D.next (J.direct (X.base before)) (D.Spawn parent child child_component slot) =
    Some (J.direct (X.base next))) in Step.
  exact (S.accepted_spawn_strictly_increases_catalog_rank _ _ _ _ _ _ _ Ranked Step).
Qed.

End JointSpawn.

Print Assumptions JointSpawn.accepted_chronological_children_within_allocated_budgets.
Print Assumptions JointSpawn.completed_chronology_has_one_rank_for_all_spawns.
