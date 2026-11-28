(** Restrict spawn credit to the actual identities of lower-ranked parents. *)
From Stdlib Require Import List PeanoNat Bool Lia.
Require DirectSpawnBudget DirectTableDomain DirectGenerationBudget.
Import ListNotations.

Module SelectedSpawn.
Import DirectSpawnBudget.SpawnBudget.
Module K := DirectTableDomain.DirectTableKeys.
Module Allocation := DirectGenerationBudget.DirectBudget.

Definition selected_spawns parents command :=
  match command with D.Spawn parent _ _ _ => if D.member parent parents then 1 else 0 | _ => 0 end.

Definition selected_grant parents s command :=
  match command with
  | D.Begin _ parent _ => if D.member parent parents then declared_budget s command else 0
  | _ => 0
  end.

Definition selected_birth parents command :=
  match command with D.Begin _ parent _ => if D.member parent parents then 1 else 0 | _ => 0 end.

Lemma selected_step_keeps_credit s command after parents :
  NoDup parents -> D.next s command = Some after ->
  selected_spawns parents command + sum_by (credit_at after) parents <=
  sum_by (credit_at s) parents + selected_grant parents s command.
Proof.
  intros Unique Step.
  pose proof (sum_by_le
    (fun parent => spawn_charge parent command + credit_at after parent)
    (fun parent => credit_at s parent + spawn_grant s parent command)
    parents (fun parent _ => accepted_step_spends_spawn_credit _ _ _ parent Step)) as Budget.
  rewrite !sum_by_add in Budget.
  destruct command; cbn [selected_spawns selected_grant declared_budget spawn_charge spawn_grant] in *;
    rewrite ?sum_by_zero in Budget; try lia.
  - rewrite conditional_weight in Budget by exact Unique.
    now rewrite Nat.eqb_refl.
  - now rewrite conditional_weight in Budget by exact Unique.
Qed.

Theorem selected_trace_spawns_spend_only_selected_parents word after parents :
  NoDup parents -> D.run_checked D.initial word = Some after ->
  sum_by (selected_spawns parents) word <= allocated_in (selected_grant parents) D.initial word.
Proof.
  intros Unique Run.
  pose proof (run_budget (fun s => sum_by (credit_at s) parents)
    (selected_spawns parents) (selected_grant parents) D.initial word after
    (fun command _ s next => selected_step_keeps_credit s command next parents Unique) Run) as Budget.
  cbv beta in Budget.
  change (sum_by (credit_at D.initial) parents) with (sum_by (fun _ : nat => 0) parents) in Budget.
  rewrite sum_by_zero in Budget. lia.
Qed.

Definition catalog_effects_capped table cap := forall component declaration,
  D.get table component = Some declaration -> D.max_effects declaration <= cap.

Lemma selected_grant_has_catalog_cap s command parents cap :
  catalog_effects_capped (D.declarations s) cap ->
  selected_grant parents s command <= cap * selected_birth parents command.
Proof.
  intros Capped. destruct command; cbn [selected_grant selected_birth]; try lia.
  destruct (D.member generation parents), (D.get (D.instances s) instance) as [owner|] eqn:Owner;
    cbn [declared_budget spawn_grant]; rewrite ?Nat.eqb_refl, ?Owner; try lia.
  unfold or_zero, D.definition_of.
  destruct (D.get (D.declarations s) (D.component owner)) as [row|] eqn:Lookup; [|lia].
  specialize (Capped _ _ Lookup). lia.
Qed.

Theorem selected_grants_bounded_by_final_catalog s word after parents cap :
  D.run_checked s word = Some after ->
  K.unique_keys (D.instances s) -> K.unique_keys (D.episodes s) ->
  catalog_effects_capped (D.declarations after) cap ->
  allocated_in (selected_grant parents) s word <= cap * sum_by (selected_birth parents) word.
Proof.
  revert s. induction word as [|command tail IH]; intros prior Run Instances Episodes Capped;
    cbn [D.run_checked] in Run; [cbn [allocated_in sum_by]; lia|].
  change (D.run_checked prior (command :: tail) = Some after) in Run.
  pose proof (proj2 (K.accepted_run_preserves_tables _ _ _ Run Instances Episodes)) as Extends.
  cbn [D.run_checked] in Run.
  destruct (D.next prior command) as [middle|] eqn:Step; [|discriminate].
  cbn [D.then_check] in Run.
  destruct (K.accepted_step_preserves_keys _ _ _ Step Instances Episodes) as [NextInstances NextEpisodes].
  assert (PriorCapped : catalog_effects_capped (D.declarations prior) cap).
  { intros component declaration At. apply (Capped component declaration). now apply Extends. }
  pose proof (selected_grant_has_catalog_cap prior command parents cap PriorCapped) as This.
  pose proof (IH middle Run NextInstances NextEpisodes Capped) as Tail.
  cbn [allocated_in sum_by]. rewrite Step. nia.
Qed.

Lemma selected_birth_count_is_filtered_birth_length word parents :
  sum_by (selected_birth parents) word = length (filter (fun id => D.member id parents) (Allocation.births word)).
Proof.
  induction word as [|command tail IH]; [reflexivity|].
  unfold Allocation.births in *. cbn [flat_map sum_by]. rewrite filter_app, length_app, <- IH.
  destruct command; cbn [selected_birth Allocation.birth filter length]; try reflexivity.
  now destruct (D.member generation parents).
Qed.

Theorem selected_spawns_bounded_by_number_of_parents word after parents cap :
  D.run_checked D.initial word = Some after ->
  NoDup parents ->
  catalog_effects_capped (D.declarations after) cap ->
  sum_by (selected_spawns parents) word <= cap * length parents.
Proof.
  intros Accepted Unique Capped.
  pose proof (selected_trace_spawns_spend_only_selected_parents word after parents Unique Accepted) as Spawned.
  pose proof (selected_grants_bounded_by_final_catalog D.initial word after parents cap Accepted
    (NoDup_nil _) (NoDup_nil _) Capped) as Grants.
  rewrite selected_birth_count_is_filtered_birth_length in Grants.
  assert (UniqueBirths : NoDup (Allocation.births word)).
  { rewrite <- (rev_involutive (Allocation.births word)). apply NoDup_rev.
    destruct (Allocation.accepted_run_records_each_begin_exactly_once _ _ _ Accepted) as [History Fresh].
    change (D.used_generations after = rev (Allocation.births word) ++ []) in History.
    rewrite app_nil_r in History. rewrite <- History. apply Fresh. constructor. }
  assert (Size : length (filter (fun id => D.member id parents) (Allocation.births word)) <= length parents).
  { apply NoDup_incl_length; [now apply NoDup_filter|].
    intros id Present. apply filter_In in Present as [_ InParents].
    now apply D.member_spec in InParents. }
  nia.
Qed.

End SelectedSpawn.
Print Assumptions SelectedSpawn.selected_spawns_bounded_by_number_of_parents.
