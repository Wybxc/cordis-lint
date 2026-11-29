(** Bridge audited queue receipts and actual invocation settlement to
    the same chronological offers used by the guarded drain proof. *)
From Stdlib Require Import List Bool PeanoNat Lia.
Require RetirementScheduling ChronologicalPhysicalClean PublicationProjection
  CheckedRetirementOffers PhysicalRetirementOffers GuardedDrainProgress
  MixedDrainProgress FairDrainCompletion FairAcknowledgedRetirement
  JointDirectProjection SweptRetirementProgress.
Import ListNotations.
Import ChronologicalPhysicalClean PublicationProjection
  CheckedRetirementOffers PhysicalRetirementOffers GuardedDrainProgress
  MixedDrainProgress FairDrainCompletion FairAcknowledgedRetirement
  JointDirectProjection.DirectProjection SweptRetirementProgress.

Module ReceiptBridge.
Module Q := RetirementScheduling.RetirementScheduling.
Module P := Q.P.
Module I := J.I.
Module C := J.C.
Local Abbreviation Timeline := (@X.State J.CombinedState).
Local Abbreviation lifecycle command := (X.Lifecycle (J.Lifecycle command)).
Local Abbreviation direct t := (J.direct (X.base t)).

Lemma accepted_queue_receipt_projects s receipt after :
  Q.next s (Q.Receipt receipt) = Some after ->
  P.next (Q.publication s) receipt = Some (Q.publication after).
Proof.
  cbn [Q.next]. destruct (Q.receipt_queue s receipt); cbn [D.then_check]; [|discriminate].
  destruct (P.next (Q.publication s) receipt); cbn [D.then_check]; [|discriminate].
  now intros [= <-].
Qed.

Section CleanOffer.
Context {Outcome : Type}.
Variable observed : PhysicalOffers.Reports Outcome.

Theorem checked_chronological_clean_produces_local_offer s g after :
  X.next Joined.adapter s (lifecycle (D.Clean g)) = Some after ->
  In (D.Clean g) (CheckedOffers.next_commands observed s).
Proof.
  intro Ready.
  pose proof (proj1 (PhysicalClean.chronological_clean_exact _ _ _) Ready) as (Idle & _ & joint & Taken & _).
  pose proof (combined_step_keeps_exact_direct_state _ _ _ Taken) as Direct.
  change (D.next (direct s) (D.Clean g) = Some (J.direct joint)) in Direct.
  destruct (PhysicalClean.direct_clean_witnesses_frontier_and_host_readiness _ _ _ Direct)
    as (episode & Frontier & Host).
  specialize (Host Outcome (PhysicalOffers.seen_startup observed) (PhysicalOffers.seen_cleanup observed)).
  destruct Host as [NoCalls _ _].
  apply CheckedOffers.next_commands_exact. split; [exact Idle|].
  split; [right|now exists after].
  exists g, episode, (J.direct joint).
  exact (conj Frontier (conj NoCalls (conj (RetirementProgress.begin_cleanup _ _ _ _ _) Direct))).
Qed.

Theorem accepted_queue_offer_is_a_checked_clean_command s g after :
  Q.next s (Q.EnqueueClean g) = Some after ->
  In (D.Clean g) (CheckedOffers.next_commands observed (P.timeline (Q.publication s))).
Proof.
  intro Enqueued. apply Q.accepted_enqueue_has_a_fresh_guarded_offer in Enqueued
    as (_ & [target Ready] & _).
  apply ExpandedPublication.ordinary_accepted_projects_exact_chronological_step in Ready.
  eapply checked_chronological_clean_produces_local_offer; exact Ready.
Qed.

Variable started : nat -> D.State -> nat -> Prop.
Variable cleanup : nat -> D.State -> nat -> nat -> option Outcome.
Variable receipts : nat -> J.CombinedState -> list J.Command -> Prop.

Theorem checked_chronological_clean_is_a_receipt_free_guarded_job tick s g after :
  receipts tick (X.base s) [] ->
  X.next Joined.adapter s (lifecycle (D.Clean g)) = Some after ->
  GuardedDrain.candidate started cleanup receipts tick s
    (GuardedDrain.Physical (FairAckDrain.job [] (D.Clean g))) after.
Proof.
  intros Empty Ready.
  pose proof (proj1 (PhysicalClean.chronological_clean_exact _ _ _) Ready) as (Idle & _ & joint & Taken & _).
  pose proof (combined_step_keeps_exact_direct_state _ _ _ Taken) as Direct.
  change (D.next (direct s) (D.Clean g) = Some (J.direct joint)) in Direct.
  destruct (PhysicalClean.direct_clean_witnesses_frontier_and_host_readiness _ _ _ Direct)
    as (episode & Frontier & Host).
  split; [exact Idle|]. split.
  - unfold MixedDrain.physical_job_profile. split; [constructor|].
    split; [now split|]. split; [exact Empty|].
    intros middle Same. cbn [FairAckDrain.run_joint FairAckDrain.receipts] in Same.
    injection Same as <-. right.
    exists g, episode. split; [exact Frontier|]. split; [apply Host|constructor].
  - change (X.run Joined.adapter s [lifecycle (D.Clean g)] = Some after).
    cbn [X.run]. now rewrite Ready.
Qed.

Theorem accepted_queue_dequeue_is_the_guarded_clean_receipt tick s g after :
  receipts tick (X.base (P.timeline (Q.publication s))) [] ->
  Q.next s (Q.Receipt (Q.clean g)) = Some after ->
  Q.queued s = g :: Q.queued after /\
  GuardedDrain.candidate started cleanup receipts tick (P.timeline (Q.publication s))
    (GuardedDrain.Physical (FairAckDrain.job [] (D.Clean g))) (P.timeline (Q.publication after)).
Proof.
  intros Empty Taken. apply Q.accepted_clean_starts_the_oldest_queued_job in Taken as [Head Step].
  apply ExpandedPublication.ordinary_accepted_projects_exact_chronological_step in Step.
  split; [exact Head|now apply checked_chronological_clean_is_a_receipt_free_guarded_job].
Qed.
End CleanOffer.

Lemma admitted_local_ack_records_the_closed_scope s id after :
  J.local_next s id I.Acknowledge = Some after ->
  D.active_batch (D.routing_state (J.base after)) = None /\
  (exists call, D.get (D.calls (J.base after)) id = Some call) /\
  J.scope_closed (J.invocation after) id = true.
Proof.
  unfold J.local_next.
  destruct (D.active_batch (D.routing_state (J.base s))) eqn:NoBatch; [discriminate|].
  unfold D.has. destruct (D.get (D.calls (J.base s)) id) as [call|] eqn:At; [|discriminate].
  destruct (J.local_authority s id I.Acknowledge); [|discriminate].
  destruct (J.advance_work (J.linkage s) id I.Acknowledge); [|discriminate].
  cbn [D.then_check]. unfold J.checked. cbn [C.next].
  destruct (I.invocations (C.model (J.invocation s)) id) as [[view status]|] eqn:Scope; [|discriminate].
  destruct (C.liveb status); [|discriminate].
  destruct (C.local_next view status I.Acknowledge) as [closed|] eqn:Local; [|discriminate].
  cbn [option_map D.then_check]. intros [= <-].
  split; [exact NoBatch|]. split; [now exists call|].
  apply C.local_next_sound in Local. apply I.acknowledgment_requires_drain in Local as (_ & _ & Phase).
  unfold J.scope_closed. cbn [J.invocation C.model I.at_invocation I.invocations].
  rewrite I.update_same. now apply C.matches_spec.
Qed.

Definition scope_closed_event id := X.Lifecycle (J.Local id I.Acknowledge).

Lemma scope_closed_event_is_idle (s after : Timeline) id :
  X.next Joined.adapter s (scope_closed_event id) = Some after ->
  X.frame s = X.Idle.
Proof.
  unfold scope_closed_event, X.next.
  destruct (X.frame s) as [|root rest seen|boundary|remaining pending].
  - reflexivity.
  - discriminate.
  - discriminate.
  - destruct remaining, pending as [[watch draft]|]; discriminate.
Qed.

Theorem checked_scope_close_opens_its_exact_outer_ack {Outcome}
    (observed : PhysicalOffers.Reports Outcome) s id after :
  X.next Joined.adapter s (scope_closed_event id) = Some after ->
  In (D.Ack id) (CheckedOffers.next_commands observed after).
Proof.
  intro Closed.
  pose proof (scope_closed_event_is_idle _ _ _ Closed) as Idle.
  assert (Profile : DrainCompletion.in_drain_profile (J.Local id I.Acknowledge)) by (split; reflexivity).
  destruct (MixedDrain.admitted_idle_drain_step_projects _ _ _ Idle Profile Closed)
    as (Projected & Frame & _).
  apply J.accepted_ordered_projection in Projected as [Local _].
  change (J.local_next (J.lifecycle (X.base s)) id I.Acknowledge =
    Some (J.lifecycle (X.base after))) in Local.
  apply admitted_local_ack_records_the_closed_scope in Local as (NoBatch & At & Status).
  apply CheckedOffers.idle_closed_outer_call_is_offered.
  - now rewrite Frame.
  - apply CheckedOffers.ack_ids_exact. exact (conj NoBatch (conj At Status)).
Qed.

Theorem accepted_queue_scope_close_offers_the_same_ack {Outcome}
    (observed : PhysicalOffers.Reports Outcome) s id after :
  Q.next s (Q.Receipt (P.Ordinary (scope_closed_event id))) = Some after ->
  In (D.Ack id) (CheckedOffers.next_commands observed (P.timeline (Q.publication after))).
Proof.
  intro Closed. apply accepted_queue_receipt_projects in Closed.
  apply ExpandedPublication.ordinary_accepted_projects_exact_chronological_step in Closed.
  eapply checked_scope_close_opens_its_exact_outer_ack; exact Closed.
Qed.

Theorem accepted_publication_close_reveals_internal_ack_offer {Outcome}
    (observed : PhysicalOffers.Reports Outcome) s scope watch draft id after :
  Q.next s (Q.Receipt (P.ClosePublication scope watch draft id)) = Some after ->
  exists drained acknowledged,
    X.next Joined.adapter (P.timeline (Q.publication s)) (scope_closed_event scope) = Some drained /\
    In (D.Ack scope) (CheckedOffers.next_commands observed drained) /\
    X.next Joined.adapter drained (lifecycle (D.Ack scope)) = Some acknowledged.
Proof.
  intro Closed. apply accepted_queue_receipt_projects in Closed.
  apply P.accepted_close_joins_local_drain_outer_ack_and_exact_draft_ack in Closed
    as (_ & drained & ack & _ & _ & _ & _ & ScopeClosed & Ack & _).
  exists drained, ack. split; [exact ScopeClosed|].
  split; [eapply checked_scope_close_opens_its_exact_outer_ack; exact ScopeClosed|exact Ack].
Qed.

Section ScopeDrainJob.
Context {Outcome : Type}.
Variable started : nat -> D.State -> nat -> Prop.
Variable cleanup : nat -> D.State -> nat -> nat -> option Outcome.
Variable receipts : nat -> J.CombinedState -> list J.Command -> Prop.

Theorem checked_scope_close_and_ack_form_one_guarded_physical_job tick s id middle after :
  receipts tick (X.base s) [J.Local id I.Acknowledge] ->
  X.next Joined.adapter s (scope_closed_event id) = Some middle ->
  X.next Joined.adapter middle (lifecycle (D.Ack id)) = Some after ->
  GuardedDrain.candidate started cleanup receipts tick s
    (GuardedDrain.Physical (FairAckDrain.job [J.Local id I.Acknowledge] (D.Ack id))) after.
Proof.
  intros Present Closed Ack.
  split; [eapply scope_closed_event_is_idle; exact Closed|]. split.
  - unfold MixedDrain.physical_job_profile.
    split; [repeat constructor|]. split; [now split|].
    split; [exact Present|]. intros host_middle Accepted. left. now exists id.
  - change (X.run Joined.adapter s [scope_closed_event id; lifecycle (D.Ack id)] = Some after).
    cbn [X.run]. rewrite Closed. cbn [D.then_check]. now rewrite Ack.
Qed.
End ScopeDrainJob.

Definition only_local_close id (_ : nat) (_ : J.CombinedState) commands :=
  commands = [J.Local id I.Acknowledge].

Theorem accepted_publication_close_spends_two_drain_credits s scope watch draft id after :
  Q.next s (Q.Receipt (P.ClosePublication scope watch draft id)) = Some after ->
  2 + GuardedDrain.rank (P.timeline (Q.publication after)) <=
    GuardedDrain.rank (P.timeline (Q.publication s)).
Proof.
  intro Closed. apply accepted_queue_receipt_projects in Closed.
  apply P.accepted_close_joins_local_drain_outer_ack_and_exact_draft_ack in Closed
    as (_ & drained & acknowledged & _ & _ & _ & _ & ScopeClose & Ack & DraftAck & _).
  pose (started := fun (_ : nat) (_ : D.State) (_ : nat) => False).
  pose (cleanup := fun (_ : nat) (_ : D.State) (_ _ : nat) => @None unit).
  pose proof (checked_scope_close_and_ack_form_one_guarded_physical_job started cleanup
    (only_local_close scope) 0 _ scope _ _ eq_refl ScopeClose Ack) as Physical.
  assert (Idle : X.frame acknowledged = X.Idle).
  { pose proof (GuardedDrain.candidate_physical_projects _ _ _ _ _ _ _ Physical) as (_ & After & _).
    now rewrite After. }
  assert (Managed : GuardedDrain.candidate started cleanup (only_local_close scope) 1 acknowledged
    (GuardedDrain.Settle (X.M.DraftEventAt watch draft (X.M.Ack id)))
    (P.timeline (Q.publication after))).
  { split; [exact Idle|]. split; [reflexivity|].
    change (X.run Joined.adapter acknowledged [X.Reactive (X.M.DraftEventAt watch draft (X.M.Ack id))] =
      Some (P.timeline (Q.publication after))).
    cbn [X.run]. change (X.next Joined.adapter acknowledged
      (X.Reactive (X.M.DraftEventAt watch draft (X.M.Ack id))) = Some (P.timeline (Q.publication after)))
      in DraftAck.
    now rewrite DraftAck. }
  pose proof (GuardedDrain.accepted_candidate_spends_combined_rank _ _ _ _ _ _ _ Physical).
  pose proof (GuardedDrain.accepted_candidate_spends_combined_rank _ _ _ _ _ _ _ Managed).
  lia.
Qed.

End ReceiptBridge.

Print Assumptions ReceiptBridge.accepted_queue_offer_is_a_checked_clean_command.
Print Assumptions ReceiptBridge.accepted_queue_dequeue_is_the_guarded_clean_receipt.
Print Assumptions ReceiptBridge.admitted_local_ack_records_the_closed_scope.
Print Assumptions ReceiptBridge.accepted_queue_scope_close_offers_the_same_ack.
Print Assumptions ReceiptBridge.accepted_publication_close_reveals_internal_ack_offer.
Print Assumptions ReceiptBridge.checked_scope_close_and_ack_form_one_guarded_physical_job.
Print Assumptions ReceiptBridge.accepted_publication_close_spends_two_drain_credits.
