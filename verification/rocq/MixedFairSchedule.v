(** Mixed actual chronological work eventually reaches the checked fair
    acknowledgment/retirement suffix under explicit scheduling premises. *)
From Stdlib Require Import List PeanoNat Lia.
Require JointDirectProjection FairAcknowledgedRetirement FairDrainCompletion
  SweptRetirementDrain RankedComputationProgress MixedScheduleProgress MixedDrainProgress ActualSweepBoundary.
Import ListNotations.
Import JointDirectProjection.DirectProjection FairAcknowledgedRetirement FairDrainCompletion
  SweptRetirementDrain RankedComputationProgress MixedScheduleProgress MixedDrainProgress ActualSweepBoundary.

Module MixedFair.
Local Abbreviation Timeline := (@X.State J.CombinedState).
Local Abbreviation Event := (@X.Command J.Command).

Section MixedChronology.
Context {Outcome : Type}.
Variable startup : nat -> D.State -> nat -> Prop.
Variable cleanup : nat -> D.State -> nat -> nat -> option Outcome.
Variable receipts : nat -> J.CombinedState -> list J.Command -> Prop.
Variable catalog : D.Map D.Declaration.
Variable watches : list nat.
Variable timeline : nat -> Timeline.
Variable blocks : nat -> list Event.
Hypothesis Actual : forall tick,
  RankedComputation.continuations catalog (timeline tick) (blocks tick) (timeline (S tick)).

Definition tail_states handoff offset := X.base (timeline (handoff + offset)).

Definition scheduled_drain_suffix handoff jobs :=
  forall offset,
    blocks (handoff + offset) = map X.Lifecycle (MixedDrain.job_commands (jobs offset)) /\
    MixedDrain.physical_job_profile startup cleanup receipts offset
      (timeline (handoff + offset)) (jobs offset).

(** The selected handoff has completed any preceding visibility cut and
    sweep. The local fair drain clock starts at that boundary. *)
Definition tail_readiness :=
  forall since, MixedProgress.quiet_suffix watches blocks since ->
  exists handoff jobs,
    since <= handoff /\
    X.frame (timeline handoff) = X.Idle /\
    SweptDrain.boundary (J.direct (X.base (timeline handoff))) /\
    scheduled_drain_suffix handoff jobs /\
    FairAckDrain.host_eventually_ready startup cleanup receipts (tail_states handoff) jobs /\
    FairAckDrain.weakly_fair startup cleanup receipts (tail_states handoff) jobs.

Theorem witnessed_sweeps_supply_tail_readiness :
  (forall since, MixedProgress.quiet_suffix watches blocks since ->
    exists handoff jobs,
      since <= handoff /\
      ActualSweepBoundary.CheckedSweepBoundary.witnessed_handoff (timeline handoff) /\
      scheduled_drain_suffix handoff jobs /\
      FairAckDrain.host_eventually_ready startup cleanup receipts (tail_states handoff) jobs /\
      FairAckDrain.weakly_fair startup cleanup receipts (tail_states handoff) jobs) ->
  tail_readiness.
Proof.
  intros Witness since Quiet.
  destruct (Witness since Quiet) as (handoff & jobs & Later & Handoff & Profile & Ready & Fair).
  destruct (ActualSweepBoundary.CheckedSweepBoundary.witnessed_handoff_is_swept _ Handoff)
    as [Idle Boundary].
  exists handoff, jobs. exact (conj Later (conj Idle (conj Boundary (conj Profile (conj Ready Fair))))).
Qed.

Lemma accepted_drain_suffix_projects handoff jobs :
  X.frame (timeline handoff) = X.Idle ->
  scheduled_drain_suffix handoff jobs ->
  forall offset, X.frame (timeline (handoff + offset)) = X.Idle /\
    FairAckDrain.transition startup cleanup receipts
      (FairAckDrain.observed (tail_states handoff) offset) (jobs offset)
      (FairAckDrain.observed (tail_states handoff) (S offset)).
Proof.
  intros Initial Profile.
  assert (Steps : forall offset, X.frame (timeline (handoff + offset)) = X.Idle /\
    (FairAckDrain.transition startup cleanup receipts
      (FairAckDrain.observed (tail_states handoff) offset) (jobs offset)
      (FairAckDrain.observed (tail_states handoff) (S offset)) /\
     X.frame (timeline (handoff + S offset)) = X.Idle)).
  { intro offset. induction offset as [|offset IH].
    - assert (Idle : X.frame (timeline (handoff + 0)) = X.Idle) by now rewrite Nat.add_0_r.
      split; [exact Idle|].
      destruct (Profile 0) as [Encode Allowed].
      pose proof (proj1 (Actual (handoff + 0))) as Checked.
      rewrite Encode in Checked.
      replace (S (handoff + 0)) with (handoff + S 0) in Checked by lia.
      exact (MixedDrain.accepted_idle_batch_yields_joined_retirement_transition
        startup cleanup receipts 0 _ _ _ Idle Allowed Checked).
    - assert (Idle := proj2 (proj2 IH)). split; [exact Idle|].
      destruct (Profile (S offset)) as [Encode Allowed].
      pose proof (proj1 (Actual (handoff + S offset))) as Checked.
      rewrite Encode in Checked.
      replace (S (handoff + S offset)) with (handoff + S (S offset)) in Checked by lia.
      exact (MixedDrain.accepted_idle_batch_yields_joined_retirement_transition
        startup cleanup receipts (S offset) _ _ _ Idle Allowed Checked). }
  intro offset. destruct (Steps offset) as (Idle & Transition & _). now split.
Qed.

Lemma drain_suffix_preserves_exact_receipt_word handoff jobs :
  scheduled_drain_suffix handoff jobs ->
  forall count, MixedProgress.segment blocks handoff count =
    map X.Lifecycle (FairAckDrain.emitted jobs count).
Proof.
  intros Profile count. induction count as [|count IH]; [reflexivity|].
  cbn [MixedProgress.segment FairAckDrain.emitted].
  rewrite map_app, IH, (proj1 (Profile count)).
  now destruct (jobs count).
Qed.

Theorem drained_actual_tail_has_no_more_receipts handoff jobs drained :
  X.frame (timeline handoff) = X.Idle ->
  scheduled_drain_suffix handoff jobs ->
  (forall offset, drained <= offset ->
    FairAckDrain.finished (FairAckDrain.observed (tail_states handoff) offset)) ->
  forall offset, drained <= offset ->
    blocks (handoff + offset) = [] /\
    timeline (handoff + offset) = timeline (handoff + drained).
Proof.
  intros Idle Profile Finished.
  pose proof (accepted_drain_suffix_projects handoff jobs Idle Profile) as Projection.
  assert (Empty : forall offset, drained <= offset -> blocks (handoff + offset) = []).
  { intros offset Later.
    pose proof (MixedDrain.a_finished_joined_tick_is_a_poll
      startup cleanup receipts offset _ _ (jobs offset)
      (Finished offset Later) (proj2 (Projection offset))) as [Poll _].
    now rewrite (proj1 (Profile offset)), Poll. }
  assert (PollStable : forall offset, drained <= offset ->
    timeline (handoff + S offset) = timeline (handoff + offset)).
  { intros offset Later. pose proof (proj1 (Actual (handoff + offset))) as Accepted.
    rewrite (Empty offset Later) in Accepted. cbn [RankedComputation.run X.run] in Accepted.
    replace (S (handoff + offset)) with (handoff + S offset) in Accepted by lia.
    now injection Accepted as <-. }
  intros offset Later. split; [now apply Empty|].
  induction Later as [|offset Later IH]; [reflexivity|].
  now rewrite PollStable.
Qed.

Theorem fair_mixed_chronology_reaches_swept_drain prefix order :
  RankedComputation.run Joined.initial prefix = Some (timeline 0) ->
  RankedRootViews.RootViewRank.Realm.fixed_catalog_order catalog = Some order ->
  MixedProgress.suffix_evidence watches blocks ->
  tail_readiness ->
  (forall tick before generation,
    startup tick before generation -> startup (S tick) before generation) ->
  (forall tick before generation token result,
    cleanup tick before generation token = Some result -> cleanup (S tick) before generation token = Some result) ->
  (forall tick before word, receipts tick before word -> receipts (S tick) before word) ->
  exists handoff drained jobs,
    MixedProgress.quiet_suffix watches blocks handoff /\
    scheduled_drain_suffix handoff jobs /\
    (forall later, handoff + drained <= later ->
      FairAckDrain.finished (later, X.base (timeline later)) /\ X.frame (timeline later) = X.Idle) /\
    (forall later, handoff + drained <= later ->
      blocks later = [] /\ timeline later = timeline (handoff + drained)) /\
    MixedProgress.segment blocks handoff drained = map X.Lifecycle (FairAckDrain.emitted jobs drained) /\
    DrainCompletion.clean_gates (timeline handoff) (FairAckDrain.emitted jobs drained) = true /\
    length (FairAckDrain.physical_receipts jobs drained) + FairAckDrain.rank (FairAckDrain.observed (tail_states handoff) drained) <=
      FairAckDrain.rank (FairAckDrain.observed (tail_states handoff) 0) /\
    let final := timeline (handoff + drained) in
    (X.next Joined.adapter final (X.Lifecycle J.JointComplete) = Some final <->
      DrainCompletion.residual_endpoint final).
Proof.
  intros Prefix Order Evidence Ready StableStartup StableCleanup StableReceipts.
  destruct (MixedProgress.checked_ranked_schedule_has_zero_major_tail
    catalog watches timeline blocks Actual prefix order Prefix Order Evidence) as (since & Quiet).
  destruct (Ready since Quiet) as (handoff & jobs & Later & Idle & Boundary & Profile & Hosts & Fair).
  pose proof (accepted_drain_suffix_projects handoff jobs Idle Profile) as Tail.
  assert (Initial : tail_states handoff 0 = X.base (timeline handoff)).
  { unfold tail_states. now rewrite Nat.add_0_r. }
  assert (RunToHandoff : RankedComputation.run Joined.initial
    (prefix ++ MixedProgress.segment blocks 0 handoff) = Some (timeline handoff)).
  { eapply RankedComputation.run_app; [exact Prefix|].
    exact (MixedProgress.actual_segment_run catalog timeline blocks Actual 0 handoff). }
  pose proof (accepted_chronology_projects_exact_direct_run _ _ _ RunToHandoff) as Physical.
  rewrite <- Initial in Physical, Boundary.
  destruct (DrainCompletion.fair_checked_drain_lifts_with_managed_clean_gates startup cleanup receipts
    jobs _ (timeline handoff) (tail_states handoff) Initial Idle (fun offset => proj2 (Tail offset))
    StableStartup StableCleanup StableReceipts Physical Boundary Hosts Fair)
    as (drained & Done & Debit & Managed & Residual).
  pose proof (drain_suffix_preserves_exact_receipt_word handoff jobs Profile drained) as ExactWord.
  pose proof (MixedProgress.actual_segment_run catalog timeline blocks Actual handoff drained) as ActualDrain.
  rewrite ExactWord in ActualDrain. unfold RankedComputation.run in ActualDrain.
  cbn zeta in Managed, Residual.
  rewrite ActualDrain in Managed.
  destruct (DrainCompletion.clean_gates (timeline handoff) (FairAckDrain.emitted jobs drained)) eqn:Gates;
    [|discriminate].
  injection Managed as Endpoint.
  exists handoff, drained, jobs. split.
  - intros tick After. apply Quiet. lia.
  - split; [exact Profile|]. split.
    + intros tick After. set (offset := tick - handoff).
      assert (At : tick = handoff + offset) by (unfold offset; lia).
      assert (Far : drained <= offset) by (unfold offset; lia).
      split.
      * specialize (Done offset Far). unfold FairAckDrain.finished, FairAckDrain.observed, tail_states in Done.
        cbn [snd] in Done |- *. rewrite At. exact Done.
      * rewrite At. exact (proj1 (Tail offset)).
    + split.
      * intros later After. set (offset := later - handoff).
        assert (At : later = handoff + offset) by (unfold offset; lia).
        assert (Far : drained <= offset) by (unfold offset; lia).
        rewrite At.
        exact (drained_actual_tail_has_no_more_receipts handoff jobs drained Idle Profile Done offset Far).
      * split; [exact ExactWord|]. split; [exact Gates|]. split; [exact Debit|]. now rewrite Endpoint.
Qed.

End MixedChronology.
End MixedFair.

Print Assumptions MixedFair.accepted_drain_suffix_projects.
Print Assumptions MixedFair.drain_suffix_preserves_exact_receipt_word.
Print Assumptions MixedFair.fair_mixed_chronology_reaches_swept_drain.
Print Assumptions MixedFair.drained_actual_tail_has_no_more_receipts.
Print Assumptions MixedFair.witnessed_sweeps_supply_tail_readiness.
