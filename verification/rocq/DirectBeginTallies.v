(** Ranks are read at the original accepted Begin, including when the
    generation and its owner will be removed before the end of the word. *)
From Stdlib Require Import List PeanoNat Lia.
Require DirectTableDomain DirectSpawnBudget RankedVisibilityBudget GenerationRankRecurrence RankedRootLevelBudget.
Import ListNotations.

Module BeginTallies.
Module D := DirectLifecycle.DirectReplay.
Module G := DirectGenerationBudget.DirectBudget.
Module K := DirectTableDomain.DirectTableKeys.
Module V := RankedVisibilityBudget.VisibilityBudget.
Module R := GenerationRankRecurrence.RankRecurrence.

Definition rank_at (rank : nat -> nat) (s : D.State) (command : D.Command) (_ : D.State) :=
  match command with
  | D.Begin id _ _ =>
      match D.get (D.instances s) id with
      | Some owner => [rank (D.component owner)]
      | None => []
      end
  | _ => []
  end.

Definition begin_ranks rank := V.collect (rank_at rank).
Definition begins_at rank level word :=
  length (filter (fun r => r =? level) (begin_ranks rank D.initial word)).

Lemma accepted_begin_ranks_are_complete rank s word last :
  D.run_checked s word = Some last ->
  length (begin_ranks rank s word) = length (G.births word).
Proof.
  revert s. induction word as [|command tail IH]; intros s Run; [reflexivity|].
  cbn [D.run_checked] in Run.
  destruct (D.next s command) as [after|] eqn:Step; [|discriminate].
  unfold begin_ranks at 1. unfold G.births at 1.
  cbn [V.collect flat_map]. rewrite Step, !length_app.
  change (D.run_checked after tail = Some last) in Run.
  specialize (IH _ Run). unfold begin_ranks, G.births in IH. rewrite IH.
  destruct command; cbn [rank_at G.birth]; try reflexivity.
  apply D.accepted_begin in Step as (owner & _ & At & _).
  now rewrite At.
Qed.

Lemma below_ranks_count_the_same_begins rank level s word :
  length (filter (fun r => r <? level) (begin_ranks rank s word)) =
  length (V.lower_births rank level s word).
Proof.
  revert s. induction word as [|command tail IH]; intros s; [reflexivity|].
  unfold begin_ranks, V.lower_births in *. cbn [V.collect].
  destruct (D.next s command) as [after|]; [|reflexivity].
  rewrite filter_app, !length_app, IH.
  destruct command; cbn [rank_at]; try reflexivity.
  replace (V.lower_birth_at rank level s (D.Begin instance generation captured) after) with
    (if match D.get (D.instances s) instance with
     | Some owner => rank (D.component owner) <? level
     | None => false
     end then [generation] else []) by reflexivity.
  destruct (D.get (D.instances s) instance) as [owner|] eqn:At; [|reflexivity].
  cbn [filter]. now destruct (rank (D.component owner) <? level).
Qed.

Theorem prefix_rank_tallies_count_actual_lower_begins rank level word :
  R.prefix_total (fun r => begins_at rank r word) level =
  length (V.lower_births rank level D.initial word).
Proof.
  unfold begins_at.
  rewrite R.prefix_sums_count_allocations_at_lower_ranks.
  apply below_ranks_count_the_same_begins.
Qed.

Definition catalog_ranks_capped (catalog : D.Map D.Declaration) (rank : nat -> nat) levels :=
  forall component definition, D.get catalog component = Some definition -> rank component < levels.

Theorem all_ranks_of_actual_begins_are_in_final_catalog rank levels word last :
  D.run_checked D.initial word = Some last ->
  catalog_ranks_capped (D.declarations last) rank levels ->
  Forall (fun level => level < levels) (begin_ranks rank D.initial word).
Proof.
  intros Run Cap. apply Forall_forall. intros level Present.
  unfold begin_ranks in Present.
  apply (V.collect_membership_has_accepted_step (rank_at rank) D.initial word last level Run) in Present
    as (prefix & command & suffix & before & after & Word & Prefix & Step & Tail & Member).
  destruct command; cbn [rank_at In] in Member; try contradiction.
  apply D.accepted_begin in Step as (owner & definition & At & Declared & _).
  rewrite At in Member. destruct Member as [<-|[]].
  unfold D.definition_of in Declared.
  eapply Cap.
  assert (Continue : D.run_checked before (D.Begin instance generation captured :: suffix) = Some last).
  { rewrite Word in Run. destruct (DirectSpawnBudget.SpawnBudget.accepted_prefix_split _ _ _ _ Run)
      as (middle & Eq & Rest). congruence. }
  destruct (K.accepted_run_has_unique_keys _ _ Prefix) as [Instances Episodes].
  apply (proj2 (K.accepted_run_preserves_tables _ _ _ Continue Instances Episodes)).
  exact Declared.
Qed.

Theorem accepted_begins_are_counted_by_capped_ranks rank levels word last :
  D.run_checked D.initial word = Some last ->
  catalog_ranks_capped (D.declarations last) rank levels ->
  R.prefix_total (fun r => begins_at rank r word) levels = length (G.births word).
Proof.
  intros Run Cap. unfold begins_at.
  rewrite R.all_allocations_are_counted_by_capped_ranks
    by exact (all_ranks_of_actual_begins_are_in_final_catalog rank levels word last Run Cap).
  exact (accepted_begin_ranks_are_complete rank D.initial word last Run).
Qed.

Module B := RankedRootBudget.RootBudget.
Module L := RankedRootLevelBudget.RootLevelBudget.

Definition child_begin_at (rank : nat -> nat) level s command (_ : D.State) :=
  match command with
  | D.Begin id _ _ =>
      match D.get (D.instances s) id with
      | Some row => match D.placement row with
                    | D.AtSpawn _ _ => rank (D.component row) =? level
                    | D.AtRoot _ => false
                    end
      | None => false
      end
  | _ => false
  end.

Lemma one_begin_has_exactly_one_role rank level s command after :
  length (filter (fun r => r =? level) (rank_at rank s command after)) =
  B.indicator (L.root_begin_at rank level s command after) +
  B.indicator (child_begin_at rank level s command after).
Proof.
  destruct command; try reflexivity.
  cbn [rank_at L.root_begin_at child_begin_at].
  destruct (D.get (D.instances s) instance) as [owner|]; [|reflexivity].
  destruct (D.placement owner); cbn [filter B.indicator];
    now destruct (rank (D.component owner) =? level).
Qed.

Theorem begin_rank_tallies_partition_by_role rank level s word :
  length (filter (fun r => r =? level) (begin_ranks rank s word)) =
  B.count_steps (L.root_begin_at rank level) s word +
  B.count_steps (child_begin_at rank level) s word.
Proof.
  revert s. induction word as [|command tail IH]; intro s; [reflexivity|].
  unfold begin_ranks in *. cbn [V.collect B.count_steps].
  destruct (D.next s command) as [after|]; [|reflexivity].
  rewrite filter_app, length_app, one_begin_has_exactly_one_role, IH. lia.
Qed.

End BeginTallies.
Print Assumptions BeginTallies.prefix_rank_tallies_count_actual_lower_begins.
Print Assumptions BeginTallies.accepted_begins_are_counted_by_capped_ranks.
Print Assumptions BeginTallies.begin_rank_tallies_partition_by_role.
