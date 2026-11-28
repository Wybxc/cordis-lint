(** Each accepted child allocation at a rank spends only credit of a
    genuinely lower-ranked parent, including a parent still activating. *)
From Stdlib Require Import List PeanoNat Bool Lia.
Require DirectSpawnBudget DirectCatalogRank DirectTableDomain DirectGenerationComponent
  RankedVisibilityBudget SelectedSpawnBudget.
Import ListNotations.

Module SpawnRankAllocation.
Module D := DirectLifecycle.DirectReplay.
Module K := DirectTableDomain.DirectTableKeys.
Module G := DirectGenerationBudget.DirectBudget.
Module V := RankedVisibilityBudget.VisibilityBudget.
Module S := DirectSpawnBudget.SpawnBudget.
Module A := SelectedSpawnBudget.SelectedSpawn.

Lemma lower_births_have_at_most_original_occurrences rank limit s word generation :
  count_occ Nat.eq_dec (V.lower_births rank limit s word) generation <=
  count_occ Nat.eq_dec (G.births word) generation.
Proof.
  revert s. induction word as [|command tail IH]; intro s; [reflexivity|].
  unfold V.lower_births, G.births in *. cbn [V.collect flat_map].
  destruct (D.next s command) as [after|]; [|cbn [count_occ]; lia].
  rewrite !count_occ_app. specialize (IH after). unfold V.lower_birth_at at 1.
  destruct (V.lower_begin rank limit s command after).
  - change (V.G.birth command) with (G.birth command). now apply Nat.add_le_mono_l.
  - cbn [count_occ]. exact (Nat.le_trans _ _ _ IH (Nat.le_add_l _ _)).
Qed.

Lemma accepted_lower_births_are_unique rank limit word last :
  D.run_checked D.initial word = Some last ->
  NoDup (V.lower_births rank limit D.initial word).
Proof.
  intro Run.
  assert (Unique : NoDup (G.births word)).
  { rewrite <- (rev_involutive (G.births word)). apply NoDup_rev.
    destruct (G.accepted_run_records_each_begin_exactly_once _ _ _ Run) as [History Fresh].
    change (D.used_generations last = rev (G.births word) ++ []) in History.
    rewrite app_nil_r in History. rewrite <- History. apply Fresh. constructor. }
  apply (proj2 (NoDup_count_occ Nat.eq_dec _)). intro generation.
  pose proof (proj1 (NoDup_count_occ Nat.eq_dec _) Unique generation).
  pose proof (lower_births_have_at_most_original_occurrences rank limit D.initial word generation). lia.
Qed.

Lemma lower_generation_identity_appears_in_lower_births rank limit word after generation id component :
  D.run_checked D.initial word = Some after ->
  DirectGenerationComponent.GenerationComponent.generation_identity after generation = Some (id, component) ->
  rank component < limit ->
  In generation (V.lower_births rank limit D.initial word).
Proof.
  intros Run Identity Below.
  destruct (DirectGenerationComponent.GenerationComponent.live_generation_originates_at_actual_begin
    _ _ _ _ _ Run Identity) as (prefix & captured & suffix & before & started & owner & Word & Prefix & Begin & _ & Located & Component).
  unfold V.lower_births. rewrite Word, (V.collect_app _ _ _ _ _ Prefix). apply in_or_app. right.
  cbn [V.collect]. rewrite Begin. apply in_or_app. left.
  unfold V.lower_birth_at. cbn [V.lower_begin G.birth]. rewrite Located, Component.
  apply Nat.ltb_lt in Below. rewrite Below. now left.
Qed.

Definition spawn_at_rank rank limit command :=
  match command with D.Spawn _ _ component _ => if rank component =? limit then 1 else 0 | _ => 0 end.

Theorem accepted_spawns_at_rank_are_bounded_by_lower_parent_births rank limit word last cap :
  D.run_checked D.initial word = Some last ->
  RankedRootViews.RootViewRank.rank_edge (D.declarations last) rank ->
  A.catalog_effects_capped (D.declarations last) cap ->
  S.sum_by (spawn_at_rank rank limit) word <= cap * length (V.lower_births rank limit D.initial word).
Proof.
  intros Accepted Ranked Capped.
  eapply Nat.le_trans with (m := S.sum_by (A.selected_spawns (V.lower_births rank limit D.initial word)) word).
  2:{ exact (A.selected_spawns_bounded_by_number_of_parents word last _ cap
      Accepted (accepted_lower_births_are_unique rank limit word last Accepted) Capped). }
  apply S.sum_by_le. intros command Present.
  destruct command; cbn [spawn_at_rank]; try apply Nat.le_0_l.
  destruct (rank component =? limit) eqn:AtRank; [|apply Nat.le_0_l].
  apply Nat.eqb_eq in AtRank.
  apply in_split in Present as (prefix & suffix & Word).
  assert (Split : D.run_checked D.initial (prefix ++ D.Spawn generation instance component slot :: suffix) = Some last)
    by now rewrite <- Word.
  apply S.accepted_prefix_split in Split as (before & Prefix & Continue).
  assert (RankBefore : RankedRootViews.RootViewRank.rank_edge (D.declarations before) rank).
  { destruct (K.accepted_run_has_unique_keys _ _ Prefix) as [Instances Episodes].
    apply DirectCatalogRank.FinalCatalogRank.larger_rank_restricts_to_subtable
      with (final := D.declarations last); [|exact Ranked].
    exact (proj2 (K.accepted_run_preserves_tables _ _ _ Continue Instances Episodes)). }
  cbn [D.run_checked] in Continue.
  destruct (D.next before (D.Spawn generation instance component slot)) as [started|] eqn:Spawn; [|discriminate].
  destruct (S.accepted_spawn_strictly_increases_catalog_rank _ _ _ _ _ _ _ RankBefore Spawn)
    as (episode & owner & At & Owns & Lower).
  assert (Identity : DirectGenerationComponent.GenerationComponent.generation_identity before generation =
    Some (D.owner_instance episode, D.component owner)).
  { unfold DirectGenerationComponent.GenerationComponent.generation_identity. rewrite At. cbn [D.then_check]. now rewrite Owns. }
  assert (ParentPrefix : In generation (V.lower_births rank limit D.initial prefix)).
  { eapply lower_generation_identity_appears_in_lower_births; [exact Prefix|exact Identity|].
    now rewrite <- AtRank. }
  assert (Parent : In generation (V.lower_births rank limit D.initial word)).
  { rewrite Word. unfold V.lower_births in *. rewrite (V.collect_app _ _ _ _ _ Prefix).
    apply in_or_app. now left. }
  apply D.member_spec in Parent. unfold A.selected_spawns. now rewrite Parent.
Qed.

End SpawnRankAllocation.
Print Assumptions SpawnRankAllocation.accepted_spawns_at_rank_are_bounded_by_lower_parent_births.
