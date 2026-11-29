(** Compute one retirement receipt profile independent of the protected
    generation. An accepted command cannot edit an enabled Clean's
    episode except by consuming that Clean. *)
From Stdlib Require Import List Bool PeanoNat.
Require CleanupFIFO CleanupHeadDelivery QueuedCleanPersistence ForeignRetirementFrame
  RetirementReceiptBridge PublicationProjection ChronologicalPhysicalClean
  JointDirectProjection ManagedCleanupBudget ManagedCleanupEndpoint FairAcknowledgedRetirement RetirementPumpCoverage.
Import ListNotations CleanupFIFO CleanupHeadDelivery.
Import QueuedCleanPersistence ForeignRetirementFrame RetirementReceiptBridge PublicationProjection
  ChronologicalPhysicalClean FairAcknowledgedRetirement RetirementPumpCoverage JointDirectProjection.DirectProjection.

Module DrainProfile.

Definition direct_drainb event :=
  match event with
  | D.Ack _ | D.Remove _ | D.StartupDone _ | D.Clean _
  | D.Claim _ _ | D.Undo _ _ | D.Finish _ => true
  | _ => false
  end.

Definition has_no_direct_label event :=
  match direct_label event with None => true | Some _ => false end.

Definition joint_drainb event :=
  match event with
  | J.Lifecycle direct => direct_drainb direct
  | other => has_no_direct_label other
  end.

Definition chronology_drainb event :=
  match event with
  | X.Lifecycle joined => joint_drainb joined
  | X.Reactive (X.M.DraftEventAt _ _ action) => ManagedCleanupBudget.ManagedCleanup.cleanup_event action
  | _ => false
  end.

Definition publication_drainb event :=
  match event with
  | ReceiptBridge.P.Ordinary action => chronology_drainb action
  | ReceiptBridge.P.ClosePublication _ _ _ _ => true
  | _ => false
  end.

Definition event_drainb event :=
  match event with
  | ReceiptBridge.Q.Receipt command => publication_drainb command
  | ReceiptBridge.Q.EnqueueClean _ | ReceiptBridge.Q.PumpEnd => true
  end.

Lemma clean_offer_keeps_own_worker_and_undo_unavailable d g next :
  D.next d (D.Clean g) = Some next ->
  D.next d (D.StartupDone g) = None /\
  (forall token, D.next d (D.Claim g token) = None) /\
  (forall token, D.next d (D.Undo g token) = None) /\
  D.next d (D.Finish g) = None.
Proof.
  intros Clean. apply PhysicalClean.direct_clean_iff_ready in Clean
    as (Idle & episode & Found & Guard & _).
  unfold D.clean_ready in Guard. rewrite !andb_true_iff, !negb_true_iff in Guard.
  destruct Guard as (((((Draining & Pending) & Claimed) & _) & _) & _).
  assert (NotCleaning : D.cleaning episode = false).
  { unfold D.draining, D.cleaning in *. now destruct (D.phase episode). }
  unfold D.no_claim in Claimed.
  assert (NoClaim : D.claimed episode = None) by (now destruct (D.claimed episode)).
  cbn [D.next]. rewrite Idle. cbn [D.ordinary_next]. rewrite Found. cbn [D.then_check].
  repeat split.
  - unfold D.mark_startup_done. now rewrite Pending.
  - intro token. unfold D.claim_entry.
    destruct (D.journal episode) as [|[head item] rest]; [reflexivity|now rewrite NotCleaning].
  - intro token. unfold D.complete_undo. now rewrite NoClaim.
  - unfold D.finish. destruct (D.instance_of d episode); cbn [D.then_check];
      [now rewrite NotCleaning|reflexivity].
Qed.

Theorem accepted_direct_drain_is_foreign_to_a_different_enabled_clean d g event after :
  direct_drainb event = true ->
  (exists target, D.next d (D.Clean g) = Some target) ->
  event <> D.Clean g ->
  D.next d event = Some after ->
  ForeignRetirement.command g event.
Proof.
  intros Allowed [target Clean] Different Taken.
  destruct (clean_offer_keeps_own_worker_and_undo_unavailable _ _ _ Clean)
    as (NoWorker & NoClaim & NoUndo & NoFinish).
  destruct event; cbn [direct_drainb] in Allowed; try discriminate.
  all: constructor; try solve [congruence].
Qed.

Lemma chronological_lifecycle_receipt_projects_exact_direct s event after :
  X.next Joined.adapter s (X.Lifecycle (J.Lifecycle event)) = Some after ->
  D.next (J.direct (X.base s)) event = Some (J.direct (X.base after)).
Proof.
  intro Taken.
  apply chronological_step_keeps_physical_state in Taken. cbn [physical_command] in Taken.
  exact (combined_step_keeps_exact_direct_state _ _ _ Taken).
Qed.

Lemma has_no_direct_label_is_stutter event :
  has_no_direct_label event = true -> FairAckDrain.direct_stutter event.
Proof.
  unfold has_no_direct_label, FairAckDrain.direct_stutter.
  now destruct (direct_label event).
Qed.

Lemma ordinary_drain_profile_is_foreign g p event after :
  chronology_drainb event = true ->
  FIFOProof.started (ReceiptBridge.Q.Receipt (ReceiptBridge.P.Ordinary event)) <> Some g ->
  ReceiptBridge.P.next p (ReceiptBridge.P.Ordinary event) = Some after ->
  QueuedClean.publication_offer p g ->
  QueuedClean.chronology g event.
Proof.
  intros Allowed Different Taken [ready Offer].
  apply ExpandedPublication.ordinary_accepted_projects_exact_chronological_step in Taken, Offer.
  destruct event as [joined| | | | | | | |managed]; cbn [chronology_drainb] in Allowed;
    try discriminate.
  - destruct joined; cbn [joint_drainb] in Allowed;
      try solve [apply QueuedClean.host_receipt; apply has_no_direct_label_is_stutter; exact Allowed].
    apply QueuedClean.physical.
    destruct (QueuedClean.chronological_offer_projects_direct _ _ (ex_intro _ _ Offer))
      as (_ & _ & Clean).
    eapply accepted_direct_drain_is_foreign_to_a_different_enabled_clean;
      [exact Allowed|exact Clean| |eapply chronological_lifecycle_receipt_projects_exact_direct; exact Taken].
    intro Same. subst command. apply Different. reflexivity.
  - destruct managed; cbn [chronology_drainb] in Allowed; try discriminate.
    apply QueuedClean.managed_settlement. exact Allowed.
Qed.

Theorem accepted_runtime_drain_receipt_derives_pending_protection s event after :
  event_drainb event = true ->
  ReceiptBridge.Q.next s event = Some after ->
  HeadDelivery.protects_pending s event.
Proof.
  intros Allowed Taken g [_ Offer] Different.
  destruct event as [receipt|other|]; [|constructor|constructor].
  apply QueuedClean.receipt. apply ReceiptBridge.accepted_queue_receipt_projects in Taken.
  destruct receipt as [ordinary| | | |]; cbn [event_drainb publication_drainb] in Allowed;
    try discriminate.
  - apply QueuedClean.ordinary.
    eapply ordinary_drain_profile_is_foreign; eassumption.
  - constructor.
Qed.

Theorem accepted_classified_word_derives_its_foreign_profile g s word after :
  forallb event_drainb word = true ->
  FIFOProof.avoids g word ->
  ReceiptBridge.Q.run ReceiptBridge.Q.next s word = Some after ->
  QueuedClean.pending g s ->
  Forall (QueuedClean.command g) word /\ QueuedClean.pending g after.
Proof.
  revert s. induction word as [|event rest IH]; intros s Class Avoids Taken Pending;
    cbn [ReceiptBridge.Q.run forallb] in *.
  - injection Taken as <-. split; [constructor|exact Pending].
  - apply andb_true_iff in Class as [This Later].
    inversion Avoids as [|? ? Different Remaining]; subst.
    destruct (ReceiptBridge.Q.next s event) as [middle|] eqn:Step; cbn [D.then_check] in Taken; [|discriminate].
    pose proof (accepted_runtime_drain_receipt_derives_pending_protection _ _ _ This Step
      g Pending Different) as Foreign.
    pose proof (QueuedClean.accepted_foreign_drain_step_preserves_queued_clean
      _ _ _ _ Foreign Step Pending) as Still.
    destruct (IH middle Later Remaining Taken Still) as [Tail End].
    split; [now constructor|exact End].
Qed.

Example actual_foreign_fifo_drain_is_executable_profile :
  forallb event_drainb QueuedClean.FIFOExample.first_drains = true.
Proof. reflexivity. Qed.

Example new_physical_activation_is_outside_the_receipt_profile i g view :
  event_drainb (PumpCoverage.lifecycle (D.Begin i g view)) = false.
Proof. reflexivity. Qed.

End DrainProfile.

Print Assumptions DrainProfile.accepted_direct_drain_is_foreign_to_a_different_enabled_clean.
Print Assumptions DrainProfile.accepted_runtime_drain_receipt_derives_pending_protection.
Print Assumptions DrainProfile.accepted_classified_word_derives_its_foreign_profile.
Print Assumptions DrainProfile.actual_foreign_fifo_drain_is_executable_profile.
