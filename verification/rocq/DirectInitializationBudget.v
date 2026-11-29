(** Declared effect budgets cover initialization and startup receipts. *)
From Stdlib Require Import List Bool PeanoNat Lia.
Require DirectLifecycle DirectTableDomain DirectGenerationBudget DirectSpawnBudget
  DirectRetirementPotential SelectedSpawnBudget.
Import ListNotations.
Module InitializationBudget.
Module D := DirectLifecycle.DirectReplay.
Module T := DirectTableDomain.DirectTableKeys.
Module A := DirectSpawnBudget.SpawnBudget.
Module G := DirectGenerationBudget.DirectBudget.
Module Q := SelectedSpawnBudget.SelectedSpawn.
Module R := DirectRetirementPotential.RetirementPotential.

Definition frame_credit frame :=
  match frame with D.Fresh => 6 | D.ProvidedForStartup => 5 | D.Spent => 1 end.
Definition in_flight_credit q :=
  if D.job_running q then if D.job_leases q =? 0 then 1 else 2 else 0.

(** While activation can schedule more jobs, each job reserves a start,
    a settlement, and its first lease. Scoped leases also debit quota. *)
Definition queue_credit (activating : bool) q :=
  3 * length (D.scheduled_jobs q) -
  if activating then 0 else (3 * D.job_cursor q + in_flight_credit q).
Definition episode_credit e :=
  7 * D.remaining e + A.sum_by frame_credit (D.effect_frames e) +
  queue_credit (D.activating e) (D.startup_jobs e).
Definition remaining_work s := R.table_credit episode_credit (D.episodes s).

Definition initialization_work command :=
  match command with
  | D.Effect _ | D.EffectEnd _ _ | D.Provide _ _ _ | D.Spawn _ _ _ _
  | D.Own _ _ _ | D.OwnOrdered _ _ _ _ | D.StartupJob _ _ _ | D.StartupJobStart _ _
  | D.StartupLease _ _ _ _ | D.StartupProvide _ _ _ | D.StartupJobEnd _ _ _ => 1
  | _ => 0
  end.
Definition initialization_grant s command := 7 * A.declared_budget s command.

Lemma stop_activating_never_adds_job_credit activating q :
  queue_credit false q <= queue_credit activating q.
Proof. destruct activating; [|reflexivity]. unfold queue_credit. lia. Qed.

Lemma replacing_episode_spends_credit s g e next cost :
  D.episode_at s g = Some e ->
  cost + episode_credit next <= episode_credit e ->
  cost + R.table_credit episode_credit (D.put (D.episodes s) g next) <= remaining_work s.
Proof.
  intros Located Spent. pose proof (R.dropping_known_row_debits_credit episode_credit _ _ _ Located).
  change (cost + (episode_credit next + R.table_credit episode_credit (D.drop (D.episodes s) g)) <=
    R.table_credit episode_credit (D.episodes s)). lia.
Qed.

Lemma new_episode_cost i view budget :
  episode_credit (D.new_episode i view budget) = 7 * budget.
Proof. unfold episode_credit, queue_credit. cbn [D.new_episode D.remaining D.effect_frames
  D.startup_jobs D.activating D.phase D.empty_startup_queue D.scheduled_jobs A.sum_by length]. lia.
Qed.

Lemma closing_never_adds_credit s root reported after :
  D.next s (D.Close root reported) = Some after -> remaining_work after <= remaining_work s.
Proof.
  intro Accepted. apply D.atomic_close_checks_exact_tree in Accepted as [_ ->].
  unfold remaining_work, D.close_batch. cbn [D.with_instances D.with_episodes D.episodes].
  set (closed := D.closing_tree s (S (length (D.instances s))) root).
  clearbody closed.
  induction (D.episodes s) as [|[g e] tail IH]; cbn [map R.table_credit fold_right snd]; [lia|].
  destruct (D.member g closed); [|now apply Nat.add_le_mono_l].
  assert (Change : episode_credit (D.set_phase e D.Draining (D.startup_pending e)) <= episode_credit e).
  { unfold episode_credit.
    cbn [D.set_phase D.remaining D.effect_frames D.activating D.phase D.startup_jobs].
    pose proof (stop_activating_never_adds_job_credit (D.activating e) (D.startup_jobs e)). lia. }
  now apply Nat.add_le_mono.
Qed.

Lemma current_job_reads_exact_running_slot e id mode :
  D.current_job e id = Some mode ->
  D.job_running (D.startup_jobs e) = true /\ id = D.job_cursor (D.startup_jobs e) /\
  id < length (D.scheduled_jobs (D.startup_jobs e)).
Proof.
  unfold D.current_job. destruct (D.job_running _) eqn:Running; cbn [andb]; [|discriminate].
  destruct (id =? D.job_cursor _) eqn:Matches; [|discriminate].
  intro At. apply Nat.eqb_eq in Matches. split; [reflexivity|]. split; [exact Matches|].
  apply nth_error_Some. rewrite At. discriminate.
Qed.

Lemma queue_credit_start e id mode :
  D.job_running (D.startup_jobs e) = false ->
  id = D.job_cursor (D.startup_jobs e) ->
  nth_error (D.scheduled_jobs (D.startup_jobs e)) id = Some mode ->
  1 + queue_credit false (D.startup_queue (D.scheduled_jobs (D.startup_jobs e))
    id true 0 (D.lease_cursor (D.startup_jobs e)) false) <= queue_credit false (D.startup_jobs e).
Proof.
  intros Idle Cursor At.
  assert (InRange : id < length (D.scheduled_jobs (D.startup_jobs e))) by
    (apply nth_error_Some; rewrite At; discriminate).
  unfold queue_credit, in_flight_credit.
  cbn [D.scheduled_jobs D.job_cursor D.job_running D.job_leases Nat.eqb].
  rewrite Idle, <- Cursor. lia.
Qed.

Lemma queue_credit_lease e id mode :
  D.current_job e id = Some mode ->
  let q := D.startup_jobs e in
  let updated := D.startup_queue (D.scheduled_jobs q) id true
    (S (D.job_leases q)) (S (D.lease_cursor q)) false in
  queue_credit false updated <= queue_credit false q /\
  (D.job_leases q = 0 -> 1 + queue_credit false updated <= queue_credit false q).
Proof.
  intro At. cbn beta zeta.
  pose proof (current_job_reads_exact_running_slot _ _ _ At) as (Running & Cursor & InRange).
  unfold queue_credit, in_flight_credit.
  cbn [D.scheduled_jobs D.job_cursor D.job_running D.job_leases Nat.eqb].
  rewrite Running, <- Cursor. destruct (D.job_leases (D.startup_jobs e)); cbn [Nat.eqb]; lia.
Qed.

Lemma queue_credit_end e id mode failed :
  D.current_job e id = Some mode ->
  let q := D.startup_jobs e in
  1 + queue_credit false (D.startup_queue (D.scheduled_jobs q)
    (S id) false 0 (D.lease_cursor q) failed) <= queue_credit false q.
Proof.
  intro At. cbn beta zeta.
  pose proof (current_job_reads_exact_running_slot _ _ _ At) as (Running & Cursor & InRange).
  unfold queue_credit, in_flight_credit.
  cbn [D.scheduled_jobs D.job_cursor D.job_running D.job_leases Nat.eqb].
  rewrite Running, <- Cursor. destruct (D.job_leases (D.startup_jobs e)); cbn [Nat.eqb]; lia.
Qed.

Ltac episode_projections :=
  cbn [D.activating D.phase D.startup_jobs D.remaining D.effect_frames
    D.debit D.finish_frame D.provide D.allocate_child D.push_owned D.update_startup
    D.set_startup_queue D.set_phase D.set_journal D.request_retire].

Theorem accepted_direct_initialization_spends_remaining_work s command after :
  D.next s command = Some after ->
  initialization_work command + remaining_work after <=
  remaining_work s + initialization_grant s command.
Proof.
  intro Step. destruct command; try solve [
    pose proof (closing_never_adds_credit _ _ _ _ Step); cbn [initialization_work initialization_grant A.declared_budget]; lia].
  all: T.expose_direct_write s Step.
  all: cbn [initialization_work initialization_grant A.declared_budget];
    rewrite ?Nat.mul_0_r, ?Nat.add_0_r.
  all: unfold remaining_work at 1; cbn [D.with_instances D.with_episodes D.with_calls D.with_routing
    D.set_instance D.set_episode D.add_episode D.add_instance D.add_token D.add_call D.episodes].
  all: try solve [unfold remaining_work; lia].
  all: try solve [apply Nat.le_trans with (m := remaining_work s);
      [unfold remaining_work; apply R.dropping_rows_never_adds_credit|lia]].
  all: try solve [
    unfold initialization_grant, A.declared_budget, A.spawn_grant; rewrite Nat.eqb_refl;
    match goal with
    | Instance : D.get (D.instances ?prior) ?i = Some ?entry,
      Decl : D.definition_of ?prior ?entry = Some ?row |- _ =>
          rewrite Instance, Decl; cbn [A.or_zero]
    end;
    change (episode_credit (D.new_episode _ _ _) + R.table_credit episode_credit (D.drop (D.episodes s) generation)
      <= remaining_work s + _);
    rewrite new_episode_cost;
    pose proof (R.dropping_rows_never_adds_credit episode_credit (D.episodes s) generation);
    unfold remaining_work; lia].
  all: try (eapply replacing_episode_spends_credit; [eassumption|]).
  all: try (unfold episode_credit, D.activating; episode_projections).
  all: try solve [pose proof (stop_activating_never_adds_job_credit (D.activating e) (D.startup_jobs e)); lia].
  all: try solve [lia].
  all: try solve [rewrite !andb_true_iff in Guard;
    assert (Positive : 0 < D.remaining e) by (apply Nat.ltb_lt; tauto); cbn [A.sum_by frame_credit]; lia].
  all: try solve [rewrite !andb_true_iff in Guard; unfold D.debited in Guard;
    destruct (D.effect_frames e) as [|[] tail] eqn:Frame; try solve [cbn in Guard; tauto || discriminate];
    unfold D.replace_frame; rewrite ?Frame;
    cbn [tl A.sum_by frame_credit]; try destruct async; cbn [A.sum_by frame_credit]; lia].
  all: try solve [rewrite !andb_true_iff in Guard; unfold D.can_own in Guard;
    destruct (D.effect_frames e) as [|[] tail] eqn:Frame; try solve [cbn in Guard; tauto || discriminate];
    unfold D.replace_frame; rewrite ?Frame; cbn [tl A.sum_by frame_credit]; lia].
  all: try solve [
    match goal with Frame : D.effect_frames ?actor = _ |- _ => rewrite Frame end;
    destruct frame; cbn [A.sum_by frame_credit]; lia].
  all: try solve [rewrite !andb_true_iff in Guard; unfold D.may_effect in Guard;
    repeat rewrite andb_true_iff in Guard;
    assert (Act : D.activating e = true) by tauto; unfold D.activating in Act; rewrite Act;
    unfold D.can_schedule_startup in Guard;
    destruct (D.effect_frames e) as [|[] tail] eqn:Frames; try solve [cbn in Guard; tauto || discriminate];
    unfold D.replace_frame; rewrite ?Frames;
    cbn [tl A.sum_by frame_credit]; unfold queue_credit;
    cbn [D.scheduled_jobs]; rewrite length_app; cbn [length]; lia].
  all: try solve [
    unfold D.current_startup in Guard; rewrite !andb_true_iff, !negb_true_iff in Guard;
    assert (Starts : D.starting e = true) by tauto;
    assert (Inactive : D.activating e = false) by (unfold D.starting, D.activating in *; now destruct (D.phase e));
    unfold D.activating in Inactive; rewrite Inactive;
    pose proof (queue_credit_start e job b ltac:(tauto)
      ltac:(apply Nat.eqb_eq; tauto) ltac:(eassumption)); lia].
  all: try solve [
    unfold D.current_startup in Guard; rewrite !andb_true_iff in Guard;
    assert (Starts : D.starting e = true) by tauto;
    assert (Inactive : D.activating e = false) by (unfold D.starting, D.activating in *; now destruct (D.phase e));
    unfold D.activating in Inactive; rewrite Inactive;
    pose proof (queue_credit_lease e job b ltac:(eassumption)) as [Fits Legacy];
    destruct b; cbn in Guard;
    [assert (Positive : 0 < D.remaining e) by (apply Nat.ltb_lt; tauto); lia
    |assert (Unreserved : D.job_leases (D.startup_jobs e) = 0) by (apply Nat.eqb_eq; tauto);
      specialize (Legacy Unreserved); lia]].
  all: try solve [
    rewrite !andb_true_iff, !orb_true_iff in Guard;
    assert (InStartup : D.starting e = true \/ D.draining e = true) by tauto;
    assert (Inactive : D.activating e = false) by
      (unfold D.starting, D.draining, D.activating in *; destruct (D.phase e); intuition discriminate);
    unfold D.activating in Inactive; rewrite Inactive;
    pose proof (queue_credit_end e job b (negb successful) ltac:(eassumption)); lia].
  - change (R.table_credit episode_credit (D.put (D.episodes s) generation
        (D.new_episode instance v (D.max_effects d))) <=
        remaining_work s + initialization_grant s (D.Begin instance generation captured)).
    unfold initialization_grant, A.declared_budget, A.spawn_grant.
    rewrite Nat.eqb_refl, Heqo, Heqo0.
    change (episode_credit (D.new_episode instance v (D.max_effects d)) +
      R.table_credit episode_credit (D.drop (D.episodes s) generation) <=
      remaining_work s + 7 * D.max_effects d).
    rewrite new_episode_cost. unfold remaining_work.
    pose proof (R.dropping_rows_never_adds_credit episode_credit (D.episodes s) generation). lia.
  - match goal with
    | Frames : D.effect_frames ?actor = ?top :: ?rest |- _ =>
        rewrite Frames; destruct top; cbn [A.sum_by frame_credit]; lia
    end.
  - pose proof (stop_activating_never_adds_job_credit (D.activating e) (D.startup_jobs e)) as Queue.
    unfold D.activating in Queue. lia.
  - rewrite !andb_true_iff, !orb_true_iff in Guard.
    assert (InStartup : D.starting e = true \/ D.draining e = true) by tauto.
    assert (Inactive : D.activating e = false).
    { unfold D.starting, D.draining in InStartup. unfold D.activating.
      destruct (D.phase e); try reflexivity. destruct InStartup; discriminate. }
    unfold D.activating in Inactive. rewrite Inactive.
    pose proof (queue_credit_end e job b (negb successful) Heqo0) as Queue.
    cbv zeta in Queue. lia.
  - pose proof (stop_activating_never_adds_job_credit (D.activating e) (D.startup_jobs e)) as Queue.
    unfold D.activating in Queue. lia.
  - pose proof (stop_activating_never_adds_job_credit (D.activating e) (D.startup_jobs e)) as Queue.
    unfold D.activating in Queue. lia.
Qed.

Theorem accepted_direct_initialization_word_spends_declared_work s word after :
  D.run_checked s word = Some after ->
  A.sum_by initialization_work word + remaining_work after <=
    remaining_work s + A.allocated_in initialization_grant s word.
Proof.
  apply (A.run_budget remaining_work initialization_work initialization_grant).
  intros command _ before next. apply accepted_direct_initialization_spends_remaining_work.
Qed.

Lemma initialization_grant_uses_actual_birth s command cap :
  Q.catalog_effects_capped (D.declarations s) cap ->
  initialization_grant s command <= 7 * cap * length (G.birth command).
Proof.
  intro Capped. destruct command; unfold initialization_grant, A.declared_budget;
    cbn [G.birth length]; try lia.
  unfold A.spawn_grant. rewrite Nat.eqb_refl.
  destruct (D.get (D.instances s) instance) as [owner|]; [|lia].
  unfold A.or_zero, D.definition_of.
  destruct (D.get (D.declarations s) (D.component owner)) as [row|] eqn:Located; [|lia].
  specialize (Capped _ _ Located). lia.
Qed.

Lemma initialization_allocations_bound_by_final_catalog s word after cap :
  D.run_checked s word = Some after ->
  T.unique_keys (D.instances s) ->
  T.unique_keys (D.episodes s) ->
  Q.catalog_effects_capped (D.declarations after) cap ->
  A.allocated_in initialization_grant s word <= 7 * cap * length (G.births word).
Proof.
  revert s. induction word as [|command rest IH]; intros s Run InstanceKeys EpisodeKeys Cap.
  - cbn [A.allocated_in G.births flat_map length]. lia.
  - pose proof (proj2 (T.accepted_run_preserves_tables _ _ _ Run InstanceKeys EpisodeKeys)) as Extends.
    cbn [D.run_checked] in Run.
    destruct (D.next s command) as [next|] eqn:Step; [|discriminate].
    cbn [D.then_check] in Run.
    destruct (T.accepted_step_preserves_keys _ _ _ Step InstanceKeys EpisodeKeys)
      as [InstanceKeys' EpisodeKeys'].
    assert (Before : Q.catalog_effects_capped (D.declarations s) cap).
    { intros component row Located. apply (Cap component row). now apply Extends. }
    pose proof (initialization_grant_uses_actual_birth s command cap Before) as Grant.
    pose proof (IH next Run InstanceKeys' EpisodeKeys' Cap) as Rest.
    unfold G.births in *. cbn [A.allocated_in flat_map]. rewrite Step, length_app.
    rewrite Nat.mul_add_distr_l. lia.
Qed.

Theorem accepted_direct_initialization_receipts_bounded_by_physical_begins word after cap :
  D.run_checked D.initial word = Some after ->
  Q.catalog_effects_capped (D.declarations after) cap ->
  A.sum_by initialization_work word <= 7 * cap * length (G.births word).
Proof.
  intros Run Cap.
  pose proof (accepted_direct_initialization_word_spends_declared_work _ _ _ Run) as Budget.
  pose proof (initialization_allocations_bound_by_final_catalog _ _ _ _ Run
    (NoDup_nil _) (NoDup_nil _) Cap) as Allocations.
  change (remaining_work D.initial) with 0 in Budget. lia.
Qed.

End InitializationBudget.
Print Assumptions InitializationBudget.accepted_direct_initialization_spends_remaining_work.
Print Assumptions InitializationBudget.accepted_direct_initialization_word_spends_declared_work.
Print Assumptions InitializationBudget.accepted_direct_initialization_receipts_bounded_by_physical_begins.
