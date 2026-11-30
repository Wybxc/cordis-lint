(** Finite accepted management inputs bound the number of physical starts
    in every checked prefix under one ranked declaration catalog. *)
From Stdlib Require Import List PeanoNat Lia.
Require DirectLifecycle DirectTableDomain DirectCatalogRank GenerationRankRecurrence DirectBeginTallies
  RankedSpawnAllocation RankedRootLevelBudget RankedRootViews DirectSpawnBudget
  RankedRootBudget RankedVisibilityBudget SelectedSpawnBudget DirectGenerationBudget RankedChildLevelBudget.
Import ListNotations.

Module RankedGeneration.

Definition catalog_cap (measure : DirectLifecycle.DirectReplay.Declaration -> nat) (table : DirectLifecycle.DirectReplay.Map DirectLifecycle.DirectReplay.Declaration) :=
  fold_right (fun row cap => Nat.max (measure (snd row)) cap) 0 table.

Lemma catalog_cap_bounds_lookup measure table component declaration :
  DirectLifecycle.DirectReplay.get table component = Some declaration ->
  measure declaration <= catalog_cap measure table.
Proof.
  intro At. apply DirectLifecycle.DirectReplay.get_recorded in At.
  induction table as [|[id row] rest IH]; [contradiction|].
  cbn [In] in At. cbn [catalog_cap fold_right snd].
  destruct At as [Here|Later].
  - injection Here as _ <-. apply Nat.le_max_l.
  - exact (Nat.le_trans _ _ _ (IH Later) (Nat.le_max_r _ _)).
Qed.

Definition generation_limit inputs effects requirements levels :=
  inputs * (S (GenerationRankRecurrence.RankRecurrence.lifecycle_amplification inputs effects requirements)) ^ levels.

Lemma single_start_generation_limit_formula inputs effects levels :
  generation_limit inputs effects 0 levels = inputs * (S (2 * inputs + effects)) ^ levels.
Proof.
  unfold generation_limit, GenerationRankRecurrence.RankRecurrence.lifecycle_amplification.
  now rewrite Nat.mul_1_r.
Qed.

Lemma generation_limit_monotone_in_requirements inputs effects low high levels :
  low <= high ->
  generation_limit inputs effects low levels <= generation_limit inputs effects high levels.
Proof.
  intro Ordered. unfold generation_limit.
  apply Nat.mul_le_mono_l, Nat.pow_le_mono_l.
  unfold GenerationRankRecurrence.RankRecurrence.lifecycle_amplification.
  assert (Successors : S low <= S high) by lia.
  pose proof (Nat.mul_le_mono_l _ _ effects Successors). lia.
Qed.

Theorem accepted_prefix_generations_within_single_start_budget
    rank levels inputs catalog word last :
  DirectLifecycle.DirectReplay.run_checked DirectLifecycle.DirectReplay.initial word = Some last ->
  DirectTableDomain.DirectTableKeys.subtable (DirectLifecycle.DirectReplay.declarations last) catalog ->
  RankedRootViews.RootViewRank.rank_edge catalog rank ->
  DirectBeginTallies.BeginTallies.catalog_ranks_capped catalog rank levels ->
  RankedRootLevelBudget.RootLevelBudget.root_inputs word <= inputs ->
  length (DirectGenerationBudget.DirectBudget.births word) <= generation_limit inputs
    (catalog_cap DirectLifecycle.DirectReplay.max_effects catalog) 0 levels.
Proof.
  intros Run Catalog Ranked RankCap Inputs.
  set (effects := catalog_cap DirectLifecycle.DirectReplay.max_effects catalog).
  assert (PastRanked : RankedRootViews.RootViewRank.rank_edge (DirectLifecycle.DirectReplay.declarations last) rank)
    by exact (DirectCatalogRank.FinalCatalogRank.larger_rank_restricts_to_subtable _ _ _ Catalog Ranked).
  assert (PastCap : DirectBeginTallies.BeginTallies.catalog_ranks_capped (DirectLifecycle.DirectReplay.declarations last) rank levels)
    by (intros component declaration At; exact (RankCap _ _ (Catalog _ _ At))).
  assert (Effects : SelectedSpawnBudget.SelectedSpawn.catalog_effects_capped (DirectLifecycle.DirectReplay.declarations last) effects).
  { intros component declaration At. exact (catalog_cap_bounds_lookup _ _ _ _ (Catalog _ _ At)). }
  pose proof (RankedRootLevelBudget.RootLevelBudget.rank_inputs_charge_no_installation_or_restart_twice rank word last levels Run) as InputTotal.
  unfold generation_limit.
  rewrite <- (DirectBeginTallies.BeginTallies.accepted_begins_are_counted_by_capped_ranks rank levels word last Run PastCap).
  eapply Nat.le_trans.
  - apply (GenerationRankRecurrence.RankRecurrence.per_rank_growth_is_bounded
      (fun level => DirectBeginTallies.BeginTallies.begins_at rank level word)
      (fun level => RankedRootLevelBudget.RootLevelBudget.root_inputs_at rank level word)
      (GenerationRankRecurrence.RankRecurrence.lifecycle_amplification inputs effects 0) levels).
    intros level Level.
    unfold DirectBeginTallies.BeginTallies.begins_at at 1.
    rewrite DirectBeginTallies.BeginTallies.begin_rank_tallies_partition_by_role.
    pose proof (RankedRootLevelBudget.RootLevelBudget.accepted_prefix_roots_at_rank_within_lower_begin_budget rank level word last catalog
      Run Catalog Ranked) as RootBound.
    pose proof (RankedRootLevelBudget.RootLevelBudget.roots_at_rank_do_not_exceed_installations rank level word) as Roster.
    assert (RosterBound : length (RankedRootLevelBudget.RootLevelBudget.roots_at_rank rank level word) <= inputs)
      by (unfold RankedRootLevelBudget.RootLevelBudget.root_inputs in Inputs; lia).
    pose proof (RankedChildLevelBudget.ChildLevelBudget.accepted_prefix_children_at_rank_at_most_spawn_tally
      rank level word last Run) as Children.
    pose proof (RankedSpawnAllocation.SpawnRankAllocation.accepted_spawns_at_rank_are_bounded_by_lower_parent_births
      rank level word last effects Run PastRanked Effects) as Spawns.
    pose proof (DirectBeginTallies.BeginTallies.prefix_rank_tallies_count_actual_lower_begins rank level word) as Lower.
    rewrite <- RankedVisibilityBudget.VisibilityBudget.lower_births_count_exactly_lower_admitted_begins in RootBound.
    rewrite <- Lower in RootBound, Spawns.
    set (lower := GenerationRankRecurrence.RankRecurrence.prefix_total
      (fun lower_level => DirectBeginTallies.BeginTallies.begins_at rank lower_level word) level) in *.
    pose proof (Nat.mul_le_mono_r _ _ lower (Nat.mul_le_mono_l _ _ 2 RosterBound)) as RootGrowth.
    unfold GenerationRankRecurrence.RankRecurrence.lifecycle_amplification.
    rewrite Nat.mul_1_r. nia.
  - eapply Nat.le_trans; [apply GenerationRankRecurrence.RankRecurrence.recurrence_has_uniform_exponential_bound|].
    apply Nat.mul_le_mono_r. lia.
Qed.

Corollary accepted_prefix_generations_within_ranked_budget
    rank levels inputs catalog word last :
  DirectLifecycle.DirectReplay.run_checked DirectLifecycle.DirectReplay.initial word = Some last ->
  DirectTableDomain.DirectTableKeys.subtable (DirectLifecycle.DirectReplay.declarations last) catalog ->
  RankedRootViews.RootViewRank.rank_edge catalog rank ->
  DirectBeginTallies.BeginTallies.catalog_ranks_capped catalog rank levels ->
  RankedRootLevelBudget.RootLevelBudget.root_inputs word <= inputs ->
  length (DirectGenerationBudget.DirectBudget.births word) <= generation_limit inputs
    (catalog_cap DirectLifecycle.DirectReplay.max_effects catalog)
    (catalog_cap (fun declaration => length (DirectLifecycle.DirectReplay.requirements declaration)) catalog) levels.
Proof.
  intros Run Catalog Ranked RankCap Inputs.
  eapply Nat.le_trans.
  - exact (accepted_prefix_generations_within_single_start_budget _ _ _ _ _ _
      Run Catalog Ranked RankCap Inputs).
  - apply generation_limit_monotone_in_requirements. apply Nat.le_0_l.
Qed.

End RankedGeneration.
Print Assumptions RankedGeneration.accepted_prefix_generations_within_ranked_budget.
Print Assumptions RankedGeneration.accepted_prefix_generations_within_single_start_budget.
