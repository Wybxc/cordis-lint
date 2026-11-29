(** Project a classified observed queue window to its exact chronological
    word and the guarded transition for the selected Clean start. *)
From Stdlib Require Import List.
Require CheckedRetirementProfile CleanupReadyIntake CleanupHeadDelivery CleanupFIFO
  RetirementReceiptBridge RetirementScheduling PublicationProjection
  GuardedDrainProgress FairAcknowledgedRetirement JointDirectProjection.
Import ListNotations CheckedRetirementProfile CleanupReadyIntake CleanupHeadDelivery CleanupFIFO.
Import RetirementReceiptBridge PublicationProjection GuardedDrainProgress
  FairAcknowledgedRetirement JointDirectProjection.DirectProjection.

Module QueuedGuarded.

Definition timeline s := ReceiptBridge.P.timeline (ReceiptBridge.Q.publication s).

Definition chronological_word s events :=
  ExpandedPublication.word
    (ExpandedPublication.expand_replay (ReceiptBridge.Q.publication s) (fold_right ReceiptBridge.Q.project [] events)).

Lemma accepted_publication_word_is_the_expanded_endpoint s word after :
  ReceiptBridge.Q.run ReceiptBridge.P.next s word = Some after ->
  ExpandedPublication.endpoint (ExpandedPublication.expand_replay s word) = after.
Proof.
  revert s. induction word as [|event rest IH]; intros s Taken; cbn [ReceiptBridge.Q.run] in Taken.
  - now injection Taken as <-.
  - destruct (ReceiptBridge.P.next s event) as [middle|] eqn:Step; cbn [D.then_check] in Taken; [|discriminate].
    cbn [ExpandedPublication.expand_replay]. unfold JointLifecycle.PublicationReplay.replay_one.
    change (JointLifecycle.PublicationReplay.next s event = Some middle) in Step.
    rewrite Step.
    exact (IH middle Taken).
Qed.

Theorem checked_queue_word_has_exact_chronological_projection s events after :
  ReceiptBridge.Q.run ReceiptBridge.Q.next s events = Some after ->
  X.run Joined.adapter (timeline s) (chronological_word s events) = Some (timeline after).
Proof.
  intro Taken. apply ReceiptBridge.Q.accepted_schedule_projects_exact_publication_trace in Taken.
  pose proof (accepted_publication_word_is_the_expanded_endpoint _ _ _ Taken) as Endpoint.
  unfold chronological_word, timeline.
  eapply eq_trans.
  - exact (ExpandedPublication.expanded_replay_is_exact_chronological_execution
      (ReceiptBridge.Q.publication s) (fold_right ReceiptBridge.Q.project [] events)).
  - exact (f_equal (fun pub => Some (ReceiptBridge.P.timeline pub)) Endpoint).
Qed.

Section Observed.
Context {Outcome : Type}.
Variable started : nat -> D.State -> nat -> Prop.
Variable cleanup : nat -> D.State -> nat -> nat -> option Outcome.
Variable receipts : nat -> J.CombinedState -> list J.Command -> Prop.
Variable states : nat -> ReceiptBridge.Q.State.
Variable events : nat -> ReceiptBridge.Q.Command.
Hypothesis Actual : forall tick, ReceiptBridge.Q.next (states tick) (events tick) = Some (states (S tick)).
Hypothesis Classified : forall tick, ReceiptBridge.Q.queued (states tick) <> [] -> DrainProfile.event_drainb (events tick) = true.
Hypothesis EmptyReceipt : forall tick, receipts tick (X.base (timeline (states tick))) [].

Lemma actual_classified_schedule_protects_pending :
  forall tick, HeadDelivery.protects_pending (states tick) (events tick).
Proof.
  intros tick g Pending Other.
  assert (ReceiptBridge.Q.queued (states tick) <> []) as Nonempty.
  { intro Empty. destruct Pending as [InQueue _]. now rewrite Empty in InQueue. }
  exact (DrainProfile.accepted_runtime_drain_receipt_derives_pending_protection _ _ _
    (Classified tick Nonempty) (Actual tick) g Pending Other).
Qed.

Theorem a_queued_cleanup_is_delivered_as_an_actual_guarded_job begin now g :
  ReceiptBridge.Q.queued (states begin) = [] -> begin <= now ->
  In g (ReceiptBridge.Q.queued (states now)) ->
  HeadDelivery.weakly_delivers_heads states events ->
  exists predecessors tail wait,
    ReceiptBridge.Q.queued (states now) = predecessors ++ g :: tail /\
    FIFOProof.starts (HeadDelivery.window events now wait) = predecessors /\
    FIFOProof.avoids g (HeadDelivery.window events now wait) /\
    X.run Joined.adapter (timeline (states now))
      (chronological_word (states now) (HeadDelivery.window events now wait)) =
        Some (timeline (states (now + wait))) /\
    ReceiptBridge.Q.next (states (now + wait)) (FIFOProof.start g) = Some (states (S (now + wait))) /\
    GuardedDrain.candidate started cleanup receipts (now + wait) (timeline (states (now + wait)))
      (GuardedDrain.Physical (FairAckDrain.job [] (D.Clean g)))
      (timeline (states (S (now + wait)))).
Proof.
  intros Empty Since Member Heads.
  destruct (CleanupReady.any_queue_member_at_a_protected_checkpoint_eventually_starts states events Actual
    actual_classified_schedule_protects_pending begin now g Empty Since Member Heads)
    as (before & tail & wait & Queue & Avoids & Start & Earlier).
  exists before, tail, wait. split; [exact Queue|]. split; [exact Earlier|].
  split; [exact Avoids|]. split.
  - apply checked_queue_word_has_exact_chronological_projection.
    exact (HeadDelivery.checked_window states events Actual now wait).
  - split; [exact Start|].
    exact (proj2 (ReceiptBridge.accepted_queue_dequeue_is_the_guarded_clean_receipt
      started cleanup receipts _ _ _ _ (EmptyReceipt (now + wait)) Start)).
Qed.
End Observed.
End QueuedGuarded.

Print Assumptions QueuedGuarded.checked_queue_word_has_exact_chronological_projection.
Print Assumptions QueuedGuarded.actual_classified_schedule_protects_pending.
Print Assumptions QueuedGuarded.a_queued_cleanup_is_delivered_as_an_actual_guarded_job.
