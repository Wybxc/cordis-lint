(** An accepted routing transaction can occupy one checked boundary interval.
    Intake certifies readiness for every surviving queued offer at those boundaries. *)
From Stdlib Require Import List PeanoNat Lia.
Require CleanupCheckpointDelivery CleanupFIFO CleanupHeadDelivery CleanupReadyIntake
  CheckedRetirementProfile RoutingBatchClean RouteBoundaryClean QueuedCleanPersistence JointDirectProjection.
Import ListNotations CleanupFIFO.FIFOProof CleanupHeadDelivery.HeadDelivery
  CleanupReadyIntake CheckedRetirementProfile CheckedRetirementProfile.DrainProfile
  CleanupCheckpointDelivery QueuedCleanPersistence JointDirectProjection.DirectProjection.
Import RoutingBatchClean RouteBoundaryClean.RouteBoundary.

Module RoutedQueue.

Definition routing_receipts request position decision reported calls :=
  map BatchClean.receipt (BatchClean.batch_word request position decision reported calls).

Inductive checked_block (before : Q.State) : list Q.Command -> Q.State -> Prop :=
| empty_single event after :
    Q.queued before = [] -> Q.next before event = Some after -> checked_block before [event] after
| drain_single event after :
    event_drainb event = true -> Q.next before event = Some after -> checked_block before [event] after
| route_boundary_single event after :
    route_boundaryb event = true -> Q.next before event = Some after -> checked_block before [event] after
| completed_routing request position decision reported calls after :
    Forall (BatchClean.requested_call request) calls ->
    Q.run Q.next before (routing_receipts request position decision reported calls) = Some after ->
    checked_block before (routing_receipts request position decision reported calls) after.

Lemma checked_block_is_actual before word after :
  checked_block before word after -> Q.run Q.next before word = Some after.
Proof.
  destruct 1; try assumption; cbn [Q.run]; now rewrite H0.
Qed.

Theorem checked_block_preserves_avoided_pending_offer before word after :
  checked_block before word after -> CheckpointDelivery.keeps_pending before word after.
Proof.
  intros Block g Pending Avoided. destruct Block as
    [event after Empty Step|event after Class Step|event after Boundary Step|request position decision reported calls after Calls Run].
  - destruct Pending as [Queued _]. now rewrite Empty in Queued.
  - inversion Avoided as [|? ? Different _]; subst.
    pose proof (accepted_runtime_drain_receipt_derives_pending_protection _ _ _ Class Step
      g Pending Different) as Approved.
    exact (QueuedClean.accepted_foreign_drain_step_preserves_queued_clean _ _ _ _ Approved Step Pending).
  - destruct (accepted_route_boundary_keeps_cleanup_offers _ _ _ Boundary Step) as [Queue Restore].
    destruct Pending as [Queued Offered]. split; [now rewrite Queue|now apply Restore].
  - destruct (BatchClean.accepted_synchronous_routing_batch_restores_queued_offers
      _ _ _ _ _ _ _ Calls Run) as (Queue & _ & Restore).
    destruct Pending as [Queued Offered]. split; [now rewrite Queue|now apply Restore].
Qed.

Theorem checked_block_certifies_all_queued_offers before word after :
  NoDup (Q.queued before) -> CleanupReady.ready_queue before -> checked_block before word after ->
  NoDup (Q.queued after) /\ CleanupReady.ready_queue after.
Proof.
  intros Unique Offered Block. split.
  - eapply accepted_queue_history_preserves_distinct_ids;
      [exact Unique|exact (checked_block_is_actual _ _ _ Block)].
  - destruct Block as
      [event after Empty Step|event after Class Step|event after Boundary Step|request position decision reported calls after Calls Run].
    + eapply CleanupReady.accepted_protected_step_maintains_all_queued_offers;
        [exact Unique|exact Offered| |exact Step].
      intros g [Queued _] _. now rewrite Empty in Queued.
    + eapply CleanupReady.accepted_protected_step_maintains_all_queued_offers;
        [exact Unique|exact Offered| |exact Step].
      exact (accepted_runtime_drain_receipt_derives_pending_protection _ _ _ Class Step).
    + destruct (accepted_route_boundary_keeps_cleanup_offers _ _ _ Boundary Step) as [Queue Restore].
      intros g Held. apply Restore, Offered. now rewrite <- Queue.
    + destruct (BatchClean.accepted_synchronous_routing_batch_restores_queued_offers
        _ _ _ _ _ _ _ Calls Run) as (Queue & _ & Restore).
      intros g Held. apply Restore, Offered. now rewrite <- Queue.
Qed.

Section Timeline.
Variable states : nat -> Q.State.
Variable blocks : nat -> list Q.Command.
Hypothesis Checked : forall tick, checked_block (states tick) (blocks tick) (states (S tick)).

Lemma every_block_replays_exactly tick : Q.run Q.next (states tick) (blocks tick) = Some (states (S tick)).
Proof. apply checked_block_is_actual, Checked. Qed.

Lemma every_block_preserves_pending tick : CheckpointDelivery.keeps_pending (states tick) (blocks tick) (states (S tick)).
Proof. apply checked_block_preserves_avoided_pending_offer, Checked. Qed.

Theorem earlier_empty_boundary_certifies_every_current_offer begin count :
  Q.queued (states begin) = [] ->
  NoDup (Q.queued (states (begin + count))) /\ CleanupReady.ready_queue (states (begin + count)).
Proof.
  intro Empty. induction count as [|count [Unique Ready]].
  - rewrite Nat.add_0_r. split; [rewrite Empty; constructor|]. intros g Queued. now rewrite Empty in Queued.
  - replace (begin + S count) with (S (begin + count)) by lia.
    eapply checked_block_certifies_all_queued_offers; [exact Unique|exact Ready|apply Checked].
Qed.

Theorem queued_cleanup_first_starts_in_exact_checked_boundary_word begin now generation :
  Q.queued (states begin) = [] -> begin <= now -> In generation (Q.queued (states now)) ->
  CheckpointDelivery.weak_boundary_delivery states blocks ->
  exists predecessors tail span first last ready started_state,
    Q.queued (states now) = predecessors ++ generation :: tail /\
    CheckpointDelivery.checkpoint_window blocks now span = first ++ start generation :: last /\
    avoids generation first /\ starts first = predecessors /\
    Q.run Q.next (states now) first = Some ready /\
    Q.next ready (start generation) = Some started_state /\
    Q.run Q.next started_state last = Some (states (now + span)).
Proof.
  intros Empty Later Queued Fair.
  destruct (in_split _ _ Queued) as [predecessors [tail Queue]].
  destruct (earlier_empty_boundary_certifies_every_current_offer begin (now - begin) Empty)
    as [Unique Offered].
  replace (begin + (now - begin)) with now in Unique, Offered by lia.
  assert (offers_for (states now) (predecessors ++ [generation])) as PrefixOffers.
  { intros id Member. apply Offered. rewrite Queue. now apply inside_prefix_is_in_queue. }
  destruct (CheckpointDelivery.delivery_at_boundaries_finds_first_accepted_clean states blocks
    every_block_replays_exactly every_block_preserves_pending now generation predecessors tail
    Fair Queue Unique PrefixOffers) as (span & first & last & ready & started_state & Delivery).
  exists predecessors, tail, span, first, last, ready, started_state. now split.
Qed.
End Timeline.
End RoutedQueue.

Print Assumptions RoutedQueue.checked_block_preserves_avoided_pending_offer.
Print Assumptions RoutedQueue.checked_block_certifies_all_queued_offers.
Print Assumptions RoutedQueue.earlier_empty_boundary_certifies_every_current_offer.
Print Assumptions RoutedQueue.queued_cleanup_first_starts_in_exact_checked_boundary_word.
