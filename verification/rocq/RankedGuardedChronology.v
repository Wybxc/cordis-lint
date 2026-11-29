(** Compose an actual ranked chronology with the guarded drain over its
    own observed suffix. The sweep witness must end at the handoff in this
    chronology. A nonempty sweep can start before the last major receipt. *)
From Stdlib Require Import List PeanoNat Lia.
Require JointDirectProjection RankedComputationProgress MixedScheduleProgress
  ActualSweepBoundary GuardedDrainProgress MixedDrainProgress MixedDrainInterleaving
  FairAcknowledgedRetirement FairDrainCompletion SweptRetirementDrain SchedulerSweep
  ManagedCleanupEndpoint.
Import ListNotations.
Import JointDirectProjection.DirectProjection RankedComputationProgress MixedScheduleProgress
  ActualSweepBoundary GuardedDrainProgress MixedDrainProgress MixedDrainInterleaving
  FairAcknowledgedRetirement FairDrainCompletion SweptRetirementDrain SchedulerSweep.

Module RankedGuarded.
Local Abbreviation Timeline := (@X.State J.CombinedState).
Local Abbreviation Event := (@X.Command J.Command).
Local Abbreviation direct s := (J.direct (X.base s)).

Definition sweep_word closes reported inside : list Event :=
  X.StartSweep :: (map X.Lifecycle closes ++
    X.VisibilityBegin (X.Closed reported) :: (map X.inside_command inside ++ [X.VisibilityEnd])).

Lemma accepted_sweep_word_supplies_witness before closes reported inside after :
  X.run Joined.adapter before (sweep_word closes reported inside) = Some after ->
  SweptDrain.no_activation (direct before) ->
  CheckedSweepBoundary.witnessed_handoff after.
Proof.
  intros Accepted NoActivation. right. cbn [sweep_word X.run] in Accepted.
  destruct (X.next Joined.adapter before X.StartSweep) as [started|] eqn:Start; [|discriminate].
  cbn [D.then_check] in Accepted.
  rewrite GuardedDrain.chronological_run_app in Accepted.
  destruct (X.run Joined.adapter started (map X.Lifecycle closes)) as [closing|] eqn:Close;
    [|discriminate].
  cbn [X.run] in Accepted.
  destruct (X.next Joined.adapter closing (X.VisibilityBegin (X.Closed reported)))
    as [entered|] eqn:Enter; [|discriminate].
  cbn [D.then_check] in Accepted.
  rewrite GuardedDrain.chronological_run_app in Accepted.
  destruct (X.run Joined.adapter entered (map X.inside_command inside))
    as [before_end|] eqn:Inside; [|discriminate].
  cbn [X.run] in Accepted.
  destruct (X.next Joined.adapter before_end X.VisibilityEnd) as [end_state|] eqn:End;
    [|discriminate].
  cbn [D.then_check] in Accepted. injection Accepted as <-.
  pose proof (X.cut_starts_only_after_exact_accepted_physical_group _ _ _ _ Enter)
    as [Pending _].
  exists before, started, closes, closing, reported, entered, inside, before_end.
  now repeat split.
Qed.

Definition job_events event : list Event :=
  match event with
  | None => []
  | Some job => map InterleavedDrain.chronological (GuardedDrain.word job)
  end.

Section Mixed.
Context {Outcome : Type}.
Variable started : nat -> D.State -> nat -> Prop.
Variable cleanup : nat -> D.State -> nat -> nat -> option Outcome.
Variable receipts : nat -> J.CombinedState -> list J.Command -> Prop.
Variable catalog : D.Map D.Declaration.
Variable watches : list nat.
Variable timeline : nat -> Timeline.
Variable blocks : nat -> list Event.

Hypothesis Actual : forall tick,
  RankedComputation.continuations catalog (timeline tick) (blocks tick) (timeline (S tick)).

Definition handoff_seen handoff :=
  (X.frame (timeline handoff) = X.Idle /\
   Sweep.itinerary (direct (timeline handoff)) = [] /\
   SweptDrain.no_activation (direct (timeline handoff)) /\
   D.active_batch (D.routing_state (direct (timeline handoff))) = None) \/
  exists origin count closes reported inside,
    origin + count = handoff /\
    MixedProgress.segment blocks origin count = sweep_word closes reported inside /\
    SweptDrain.no_activation (direct (timeline origin)).

Theorem observed_handoff_is_idle_and_swept handoff :
  handoff_seen handoff ->
  X.frame (timeline handoff) = X.Idle /\ SweptDrain.boundary (direct (timeline handoff)).
Proof.
  intro Witness. apply CheckedSweepBoundary.witnessed_handoff_is_swept.
  destruct Witness as [Empty|(origin & count & closes & reported & inside & At & Word & NoActivation)].
  - now left.
  - pose proof (MixedProgress.actual_segment_run catalog timeline blocks Actual origin count) as Replay.
    rewrite At, Word in Replay. eapply accepted_sweep_word_supplies_witness; eassumption.
Qed.

Definition drain_states handoff offset := timeline (handoff + offset).

Definition supplied_job_profile tick before event :=
  match event with
  | None => True
  | Some (GuardedDrain.Physical move) =>
      MixedDrain.physical_job_profile started cleanup receipts tick before (Some move)
  | Some (GuardedDrain.Settle action) =>
      ManagedCleanupEndpoint.CleanupEndpoint.ready_idle_cleanup action
  end.

Definition mapped_tail handoff jobs :=
  forall offset,
    blocks (handoff + offset) = job_events (jobs offset) /\
    supplied_job_profile offset (drain_states handoff offset) (jobs offset).

Definition ready_tail :=
  forall zero, MixedProgress.quiet_suffix watches blocks zero ->
  exists handoff jobs,
    zero <= handoff /\
    handoff_seen handoff /\
    mapped_tail handoff jobs /\
    GuardedDrain.host_eventually_ready started cleanup receipts (drain_states handoff) jobs /\
    GuardedDrain.weakly_fair started cleanup receipts (drain_states handoff) jobs.

Lemma checked_job_word_yields_guarded_transition tick before event after :
  X.frame before = X.Idle ->
  supplied_job_profile tick before event ->
  X.run Joined.adapter before (job_events event) = Some after ->
  GuardedDrain.transition started cleanup receipts (tick, before) event (S tick, after) /\
  X.frame after = X.Idle.
Proof.
  intros Idle Profile Step. destruct event as [[move|action]|].
  - assert (Candidate : GuardedDrain.candidate started cleanup receipts tick before
      (GuardedDrain.Physical move) after).
    { exact (conj Idle (conj Profile Step)). }
    destruct (GuardedDrain.candidate_physical_projects started cleanup receipts _ _ _ _ Candidate)
      as (_ & Frame & _).
    split; [exact (conj eq_refl Candidate)|now rewrite Frame].
  - assert (Candidate : GuardedDrain.candidate started cleanup receipts tick before
      (GuardedDrain.Settle action) after).
    { exact (conj Idle (conj Profile Step)). }
    destruct (GuardedDrain.candidate_managed_projects started cleanup receipts _ _ _ _ Candidate)
      as (_ & Frame & _).
    split; [exact (conj eq_refl Candidate)|exact Frame].
  - change (Some before = Some after) in Step. injection Step as <-.
    split; [now split|exact Idle].
Qed.

Theorem actual_mapped_tail_is_a_guarded_schedule handoff jobs :
  X.frame (timeline handoff) = X.Idle ->
  mapped_tail handoff jobs ->
  forall offset, GuardedDrain.transition started cleanup receipts
    (GuardedDrain.observed (drain_states handoff) offset) (jobs offset)
    (GuardedDrain.observed (drain_states handoff) (S offset)).
Proof.
  intros Idle Mapping.
  assert (Both : forall offset,
    GuardedDrain.transition started cleanup receipts
      (GuardedDrain.observed (drain_states handoff) offset) (jobs offset)
      (GuardedDrain.observed (drain_states handoff) (S offset)) /\
    X.frame (drain_states handoff (S offset)) = X.Idle).
  { intro offset. induction offset as [|offset IH].
    - destruct (Mapping 0) as [Events Profile].
      pose proof (proj1 (Actual (handoff + 0))) as Taken.
      rewrite Events in Taken.
      replace (S (handoff + 0)) with (handoff + S 0) in Taken by lia.
      assert (Entry : X.frame (drain_states handoff 0) = X.Idle)
        by (unfold drain_states; now rewrite Nat.add_0_r).
      exact (checked_job_word_yields_guarded_transition _ _ _ _ Entry Profile Taken).
    - destruct (Mapping (S offset)) as [Events Profile].
      pose proof (proj1 (Actual (handoff + S offset))) as Taken.
      rewrite Events in Taken.
      replace (S (handoff + S offset)) with (handoff + S (S offset)) in Taken by lia.
      exact (checked_job_word_yields_guarded_transition _ _ _ _ (proj2 IH) Profile Taken). }
  intro offset. exact (proj1 (Both offset)).
Qed.

Lemma mapped_tail_projects_exact_emitted_word handoff jobs :
  mapped_tail handoff jobs ->
  forall count, MixedProgress.segment blocks handoff count =
    map InterleavedDrain.chronological (GuardedDrain.emitted jobs count).
Proof.
  intros Mapping count. induction count as [|count IH]; [reflexivity|].
  cbn [MixedProgress.segment GuardedDrain.emitted].
  rewrite map_app, IH, (proj1 (Mapping count)).
  now destruct (jobs count).
Qed.

(** The ranked and guarded clocks meet at an actual reachable observation.
    All later receipt blocks are empty, and the strict completion check at
    every later observation is determined by the same residual endpoint. *)
Theorem fair_ranked_actual_chronology_stabilizes prefix order :
  X.run Joined.adapter Joined.initial prefix = Some (timeline 0) ->
  RankedRootViews.RootViewRank.Realm.fixed_catalog_order catalog = Some order ->
  MixedProgress.suffix_evidence watches blocks ->
  ready_tail ->
  (forall tick s generation, started tick s generation -> started (S tick) s generation) ->
  (forall tick s generation token result,
    cleanup tick s generation token = Some result -> cleanup (S tick) s generation token = Some result) ->
  (forall tick s host, receipts tick s host -> receipts (S tick) s host) ->
  exists zero handoff drained jobs,
    zero <= handoff /\
    MixedProgress.quiet_suffix watches blocks zero /\
    let final := timeline (handoff + drained) in
    (forall later, handoff + drained <= later ->
      blocks later = [] /\ timeline later = final /\ GuardedDrain.finished (timeline later)) /\
    X.run Joined.adapter Joined.initial
      (prefix ++ MixedProgress.segment blocks 0 (handoff + drained)) = Some final /\
    MixedProgress.segment blocks handoff drained =
      map InterleavedDrain.chronological (GuardedDrain.emitted jobs drained) /\
    FairAckDrain.run_joint (X.base (timeline handoff))
      (InterleavedDrain.physical_word (GuardedDrain.emitted jobs drained)) = Some (X.base final) /\
    GuardedDrain.debits jobs drained + GuardedDrain.rank final <= GuardedDrain.rank (timeline handoff) /\
    (forall later, handoff + drained <= later ->
      (X.next Joined.adapter (timeline later) (X.Lifecycle J.JointComplete) = Some (timeline later) <->
        DrainCompletion.residual_endpoint final)).
Proof.
  intros Prefix Rank Witness Readiness StableStartup StableCleanup StableReceipts.
  destruct (MixedProgress.checked_ranked_schedule_has_zero_major_tail catalog watches timeline blocks Actual
    prefix order Prefix Rank Witness) as (zero & Zero).
  destruct (Readiness zero Zero) as (handoff & jobs & Later & Observed & Mapping & Hosts & Fair).
  destruct (observed_handoff_is_idle_and_swept _ Observed) as [Idle Boundary].
  pose proof (actual_mapped_tail_is_a_guarded_schedule _ _ Idle Mapping) as Transitions.
  assert (HandoffReplay : X.run Joined.adapter Joined.initial
      (prefix ++ MixedProgress.segment blocks 0 handoff) = Some (timeline handoff)).
  { eapply RankedComputation.run_app; [exact Prefix|].
    exact (MixedProgress.actual_segment_run catalog timeline blocks Actual 0 handoff). }
  assert (Start : drain_states handoff 0 = timeline handoff).
  { unfold drain_states. now rewrite Nat.add_0_r. }
  destruct (GuardedDrain.fair_guarded_schedule_settles
    started cleanup receipts (drain_states handoff) jobs Transitions
    StableStartup StableCleanup StableReceipts
    (prefix ++ MixedProgress.segment blocks 0 handoff)
    ltac:(now rewrite Start) ltac:(now rewrite Start) ltac:(now rewrite Start) Hosts Fair)
    as (drained & Done & _ & Joint & Debit & Residual).
  exists zero, handoff, drained, jobs.
  split; [exact Later|]. split; [exact Zero|]. cbn zeta.
  assert (StableAt : forall tick, handoff + drained <= tick ->
    blocks tick = [] /\ timeline tick = timeline (handoff + drained) /\ GuardedDrain.finished (timeline tick)).
  { intros tick LaterTick. set (offset := tick - handoff).
    assert (At : tick = handoff + offset) by (unfold offset; lia).
    assert (Far : drained <= offset) by (unfold offset; lia).
    destruct (Done offset Far) as (Poll & Same & Finished).
    unfold drain_states in Same, Finished.
    rewrite At, (proj1 (Mapping offset)), Poll. exact (conj eq_refl (conj Same Finished)). }
  split; [exact StableAt|]. split.
  - eapply RankedComputation.run_app; [exact Prefix|].
    exact (MixedProgress.actual_segment_run catalog timeline blocks Actual 0 (handoff + drained)).
  - split; [exact (mapped_tail_projects_exact_emitted_word _ _ Mapping drained)|].
    rewrite Start in Joint, Debit. split; [exact Joint|]. split; [exact Debit|].
    intros tick LaterTick. rewrite (proj1 (proj2 (StableAt tick LaterTick))). exact Residual.
Qed.
End Mixed.
End RankedGuarded.

Print Assumptions RankedGuarded.observed_handoff_is_idle_and_swept.
Print Assumptions RankedGuarded.actual_mapped_tail_is_a_guarded_schedule.
Print Assumptions RankedGuarded.mapped_tail_projects_exact_emitted_word.
Print Assumptions RankedGuarded.fair_ranked_actual_chronology_stabilizes.
