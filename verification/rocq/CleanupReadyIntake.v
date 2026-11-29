(** During the accepted protected profile, every queued offer is either
    checked on admission or inherited from an earlier witnessed offer. *)
From Stdlib Require Import List PeanoNat Lia.
Require CleanupFIFO CleanupHeadDelivery QueuedCleanPersistence.
Import ListNotations.

Module CleanupReady.
Module F := CleanupFIFO.FIFOProof.
Module H := CleanupHeadDelivery.HeadDelivery.
Module Q := F.Q.
Module P := F.P.
Import QueuedCleanPersistence.

Definition ready_queue s := H.offers_for s (Q.queued s).

Lemma accepted_protected_step_maintains_all_queued_offers s event after :
  NoDup (Q.queued s) -> ready_queue s ->
  H.protects_pending s event ->
  Q.next s event = Some after ->
  ready_queue after.
Proof.
  intros Unique Ready Protected Step g Queued.
  assert (forall h, In h (Q.queued s) -> F.started event <> Some h ->
    QueuedClean.publication_offer (Q.publication after) h) as Keep.
  { intros h Held Foreign.
    assert (QueuedClean.pending h s) as Owned by (split; [exact Held|now apply Ready]).
    pose proof (Protected h Owned Foreign) as Profile.
    exact (proj2 (QueuedClean.accepted_foreign_drain_step_preserves_queued_clean
      _ _ _ _ Profile Step Owned)). }
  pose proof (F.accepted_queue_effect_exact _ _ _ Step) as Changed.
  destruct (F.effect event) as [|fresh|used] eqn:Effect.
  - apply Keep; [now rewrite <- Changed|unfold F.started; now rewrite Effect].
  - destruct Changed as (_ & New & Same & Shape).
    rewrite Shape in Queued. apply in_app_iff in Queued as [Prior|[->|Absent]].
    + apply Keep; [exact Prior|unfold F.started; now rewrite Effect].
    + now rewrite Same.
    + contradiction.
  - apply Keep.
    + rewrite Changed. now right.
    + unfold F.started. rewrite Effect. intro Equal. injection Equal as <-.
      rewrite Changed in Unique. inversion Unique. contradiction.
Qed.

Section Observed.
Variable states : nat -> Q.State.
Variable events : nat -> Q.Command.
Hypothesis Actual : forall tick, Q.next (states tick) (events tick) = Some (states (S tick)).
Hypothesis Protected : forall tick, H.protects_pending (states tick) (events tick).

Theorem an_earlier_empty_checkpoint_certifies_all_current_queue_offers begin count :
  Q.queued (states begin) = [] ->
  NoDup (Q.queued (states (begin + count))) /\ ready_queue (states (begin + count)).
Proof.
  intro Empty. induction count as [|count [Distinct Ready]].
  - rewrite Nat.add_0_r. split; [rewrite Empty; constructor|].
    intros g Present. now rewrite Empty in Present.
  - replace (begin + S count) with (S (begin + count)) by lia. split.
    + eapply F.accepted_queue_step_preserves_distinct_ids; [exact Distinct|apply Actual].
    + eapply accepted_protected_step_maintains_all_queued_offers;
        [exact Distinct|exact Ready|apply Protected|apply Actual].
Qed.

Theorem any_queue_member_at_a_protected_checkpoint_eventually_starts begin now g :
  Q.queued (states begin) = [] -> begin <= now ->
  In g (Q.queued (states now)) ->
  H.weakly_delivers_heads states events ->
  exists predecessors tail offset,
    Q.queued (states now) = predecessors ++ g :: tail /\
    F.avoids g (H.window events now offset) /\
    Q.next (states (now + offset)) (F.start g) = Some (states (S (now + offset))) /\
    F.starts (H.window events now offset) = predecessors.
Proof.
  intros Empty After Held Delivery.
  destruct (in_split _ _ Held) as (predecessors & tail & Queue).
  destruct (an_earlier_empty_checkpoint_certifies_all_current_queue_offers begin (now-begin) Empty)
    as [Unique Ready].
  replace (begin + (now-begin)) with now in Unique, Ready by lia.
  assert (H.offers_for (states now) (predecessors ++ [g])) as Prefix.
  { intros id Member. apply Ready. rewrite Queue. now apply H.inside_prefix_is_in_queue. }
  destruct (H.any_ready_fifo_entry_eventually_starts_after_exactly_its_predecessors
    states events Actual Protected now g predecessors tail Delivery Queue Unique Prefix)
    as (offset & Avoids & Start & Count).
  now exists predecessors, tail, offset.
Qed.
End Observed.
End CleanupReady.

Print Assumptions CleanupReady.accepted_protected_step_maintains_all_queued_offers.
Print Assumptions CleanupReady.an_earlier_empty_checkpoint_certifies_all_current_queue_offers.
Print Assumptions CleanupReady.any_queue_member_at_a_protected_checkpoint_eventually_starts.
