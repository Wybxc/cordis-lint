(** The direct endpoint obligations remaining after a checked swept drain. *)
From Stdlib Require Import List Bool PeanoNat.
Require DirectLifecycle DirectOwnership DirectTableDomain DirectCandidateStep SweptRetirementDrain
  SweptRetirementClosure DirectRetirementFrontier SchedulerSweep ReactiveFinalQuiet.
Import DirectLifecycle DirectOwnership DirectTableDomain DirectCandidateStep SweptRetirementDrain
  SweptRetirementClosure DirectRetirementFrontier SchedulerSweep ReactiveFinalQuiet.

Module QuiescentRows.
Local Abbreviation State := DirectReplay.State.

Definition continuing_episode_ready (s : State) :=
  forall generation episode, DirectReplay.episode_at s generation = Some episode ->
    DirectReplay.phase episode <> DirectReplay.Starting /\
    DirectReplay.fault_free s episode = true /\ DirectReplay.startup_pending episode = false.

Definition dormant_row_ready (s : State) :=
  forall id row, DirectReplay.get (DirectReplay.instances s) id = Some row ->
    DirectReplay.current_generation row = None ->
    DirectReplay.is_wanted row = true /\
    (DirectReplay.compute_view s row = None \/
      exists expected failed, DirectReplay.compute_view s row = Some expected /\
        DirectReplay.failed_view row = Some failed /\ DirectReplay.eq_view failed expected = true).

Lemma linked_quiet_episode_is_fault_free s generation episode :
  FinalQuiet.complete_base s = true -> DirectReplay.episode_at s generation = Some episode ->
  DirectReplay.fault_free s episode = true.
Proof.
  unfold FinalQuiet.complete_base. intros Checked At.
  apply andb_true_iff in Checked as [_ Episodes]. rewrite forallb_forall in Episodes.
  apply DirectReplay.get_recorded in At. specialize (Episodes (generation, episode) At).
  unfold FinalQuiet.episode_linked in Episodes. cbn [fst snd] in Episodes.
  destruct (DirectReplay.instance_of s episode) as [owner|]; [|discriminate].
  destruct (DirectReplay.current_generation owner) as [current|]; [|discriminate].
  repeat rewrite andb_true_iff in Episodes. tauto.
Qed.

Lemma quiet_state_supplies_remaining_row_obligations s :
  FinalQuiet.complete_base s = true -> continuing_episode_ready s /\ dormant_row_ready s.
Proof.
  intro Checked. split.
  - intros generation episode At.
    destruct (FinalQuiet.final_direct_rejects_any_unsettled_episode _ _ _ Checked At)
      as (Active & _ & Pending).
    split; [congruence|]. split; [eapply linked_quiet_episode_is_fault_free; eassumption|exact Pending].
  - intros id row At Inactive.
    pose proof (FinalQuiet.final_direct_instance_is_quiet _ _ _ Checked At) as Quiet.
    unfold FinalQuiet.instance_quiet in Quiet. apply andb_true_iff in Quiet as [Wanted Rest].
    destruct (DirectReplay.definition_of s row); [|discriminate].
    rewrite Inactive in Rest. split; [exact Wanted|].
    now apply (proj1 (FinalQuiet.wanted_inactive_is_dormant_iff_missing_or_same_saved_failure _ _ Wanted Inactive)).
Qed.

Lemma accepted_swept_drained_episode_is_current_and_ready history s generation episode :
  DirectReplay.run_checked DirectReplay.initial history = Some s ->
  SweptDrain.boundary s -> SweptDrain.no_retiring_episode s ->
  continuing_episode_ready s -> DirectReplay.episode_at s generation = Some episode ->
  DirectReplay.active episode = true /\ DirectReplay.current s episode = true /\
  DirectReplay.fault_free s episode = true /\ DirectReplay.startup_pending episode = false.
Proof.
  intros Run [Swept [NoActivation _]] Drained Ready At.
  destruct (Ready _ _ At) as (NoStart & Healthy & Pending).
  pose proof (Drained _ _ At) as NotRetiring. pose proof (NoActivation _ _ At) as NoAct.
  assert (Active : DirectReplay.active episode = true).
  { unfold DirectReplay.active, DirectReplay.activating, RetirementFrontier.retiring_phase,
      RetirementFrontier.D.cleaning, RetirementFrontier.D.draining in *.
    destruct (DirectReplay.phase episode); cbn [orb] in *; congruence. }
  pose proof (Ownership.accepted_run_has_exact_ownership _ _ Run) as Owned.
  split; [exact Active|]. split; [|now split].
  eapply SweptRetirement.sweep_fixed_point_keeps_open_rows_current; try eassumption.
  unfold Sweep.sweeping. now rewrite Active.
Qed.

Theorem actual_swept_drained_completion_iff_remaining_rows history s :
  DirectReplay.run_checked DirectReplay.initial history = Some s ->
  SweptDrain.boundary s -> SweptDrain.no_retiring_episode s ->
  (FinalQuiet.complete_base s = true <-> continuing_episode_ready s /\ dormant_row_ready s).
Proof.
  intros Run Boundary Drained. split; [apply quiet_state_supplies_remaining_row_obligations|].
  intros [Ready Dormant].
  pose proof (Ownership.accepted_run_has_exact_ownership _ _ Run) as Owned.
  pose proof (CandidateStep.accepted_run_catalog_total _ _ Run) as Total.
  destruct (DirectTableKeys.accepted_run_has_unique_keys _ _ Run) as [UniqueInstances UniqueEpisodes].
  assert (Live : forall generation episode, DirectReplay.episode_at s generation = Some episode ->
    DirectReplay.active episode = true /\ DirectReplay.current s episode = true /\
    DirectReplay.fault_free s episode = true /\ DirectReplay.startup_pending episode = false).
  { intros. eapply accepted_swept_drained_episode_is_current_and_ready; eassumption. }
  unfold FinalQuiet.complete_base. apply andb_true_iff. split; apply forallb_forall.
  - intros [id row] InRows.
    pose proof (Ownership.unique_entry_in_table_is_exact_lookup _ _ _ UniqueInstances InRows) as At.
    destruct (Total _ _ At) as [declaration Declared].
    unfold FinalQuiet.instance_quiet. rewrite Declared.
    destruct (DirectReplay.current_generation row) as [generation|] eqn:Pointer.
    + destruct (Ownership.pointer_has_exact_episode _ _ _ _ Owned At Pointer) as (episode & Episode & Owner).
      destruct (Live _ _ Episode) as (Active & Current & Healthy & Pending).
      assert (Wanted : DirectReplay.is_wanted row = true).
      { unfold DirectReplay.current, DirectReplay.instance_of in Current. rewrite Owner, At in Current.
        unfold DirectReplay.same_target in Current. rewrite !andb_true_iff in Current. tauto. }
      unfold FinalQuiet.instance_active. now rewrite Wanted, Episode, Owner, Nat.eqb_refl, Active, Current, Healthy, Pending.
    + destruct (Dormant _ _ At Pointer) as [Wanted Stalled].
      rewrite Wanted. cbn [andb]. now apply (proj2 (FinalQuiet.wanted_inactive_is_dormant_iff_missing_or_same_saved_failure _ _ Wanted Pointer)).
  - intros [generation episode] InRows.
    pose proof (Ownership.unique_entry_in_table_is_exact_lookup _ _ _ UniqueEpisodes InRows) as At.
    destruct (Ownership.episode_has_exact_pointer _ _ _ Owned At) as (row & Owner & Pointer).
    destruct (Live _ _ At) as (Active & Current & Healthy & Pending).
    unfold FinalQuiet.episode_linked. now rewrite Owner, Pointer, Nat.eqb_refl, Active, Current, Healthy, Pending.
Qed.

End QuiescentRows.
Print Assumptions QuiescentRows.actual_swept_drained_completion_iff_remaining_rows.
