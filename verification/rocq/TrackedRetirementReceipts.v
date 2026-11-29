(** Project actual worker and tracked cleanup receipts without treating
    worker readiness or an untracked undo as an observed host outcome. *)
From Stdlib Require Import List Bool PeanoNat.
Require RetirementReceiptBridge PublicationProjection JointDirectProjection
  PhysicalRetirementOffers CheckedRetirementOffers FairAcknowledgedRetirement FairDrainCompletion
  SweptRetirementProgress.
Import ListNotations.
Import RetirementReceiptBridge PublicationProjection JointDirectProjection.DirectProjection
  PhysicalRetirementOffers CheckedRetirementOffers FairAcknowledgedRetirement FairDrainCompletion
  SweptRetirementProgress.

Module TrackedRetirement.
Module Q := ReceiptBridge.Q.
Module P := ReceiptBridge.P.
Module S := J.P.
Module I := J.I.
Local Abbreviation lifecycle command := (X.Lifecycle (J.Lifecycle command)).

Lemma accepted_joint_worker_completion_consumes_pending s g after :
  J.next s (J.Lifecycle (D.StartupDone g)) = Some after ->
  exists before current,
    D.episode_at (J.direct s) g = Some before /\
    D.startup_pending before = true /\
    D.can_finish_startup (J.direct s) before = true /\
    J.worker_done s g = Some true /\
    D.episode_at (J.direct after) g = Some current /\
    D.startup_pending current = false.
Proof.
  intro Accepted.
  pose proof (combined_step_keeps_exact_direct_state _ _ _ Accepted) as Physical.
  change (D.next (J.direct s) (D.StartupDone g) = Some (J.direct after)) in Physical.
  apply J.accepted_startup_projection in Accepted as (_ & actions & Plan & _).
  cbn [J.startup_plan J.lifecycle_plan] in Plan.
  destruct (J.worker_done s g) as [[|]|] eqn:Worker; cbn [D.then_check D.guarded] in Plan;
    try discriminate.
  cbn [D.next] in Physical.
  destruct (D.active_batch (D.routing_state (J.direct s))); [discriminate|].
  cbn [D.ordinary_next] in Physical.
  destruct (D.episode_at (J.direct s) g) as [before|] eqn:Located; [|discriminate].
  cbn [D.then_check] in Physical. unfold D.mark_startup_done in Physical.
  apply D.guarded_accept in Physical as [Guards After].
  apply andb_true_iff in Guards as [Pending Done].
  exists before, (D.set_phase before (D.phase before) false).
  split; [reflexivity|]. split; [exact Pending|]. split; [exact Done|].
  split; [reflexivity|]. split; [|reflexivity].
  rewrite After. unfold D.episode_at, D.set_episode. cbn [D.with_episodes D.episodes].
  apply D.get_put_same.
Qed.

Theorem accepted_worker_receipt_consumes_exact_pending_generation s g after :
  Q.next s (Q.Receipt (P.Ordinary (lifecycle (D.StartupDone g)))) = Some after ->
  exists before current,
    D.episode_at (P.direct (Q.publication s)) g = Some before /\
    D.startup_pending before = true /\
    D.can_finish_startup (P.direct (Q.publication s)) before = true /\
    J.worker_done (P.joint (Q.publication s)) g = Some true /\
    D.episode_at (P.direct (Q.publication after)) g = Some current /\
    D.startup_pending current = false.
Proof.
  intro Accepted. apply ReceiptBridge.accepted_queue_receipt_projects in Accepted.
  apply ExpandedPublication.ordinary_accepted_projects_exact_chronological_step in Accepted.
  apply chronological_step_keeps_physical_state in Accepted. cbn [physical_command] in Accepted.
  now apply accepted_joint_worker_completion_consumes_pending in Accepted.
Qed.

Definition cleanup_slot leaked :=
  S.ResourceTicket (if leaked : bool then I.Leaked else I.Released).

Definition cleanup_event leaked :=
  if leaked : bool then J.TicketLeaked else J.TicketReleased.

Definition recorded_undo_outcome joint generation token :=
  match J.startup_ticket_index joint generation token with
  | None => None
  | Some ticket =>
      match S.lookup (J.startup_ledger joint) generation with
      | None => None
      | Some attempt =>
          match nth_error (S.tickets attempt) ticket with
          | Some (S.ResourceTicket I.Released) => Some false
          | Some (S.ResourceTicket I.Leaked) => Some true
          | _ => None
          end
      end
  end.

Lemma recorded_undo_outcome_approves_joint_undo joint g token leaked :
  recorded_undo_outcome joint g token = Some leaked ->
  J.valid_undo joint g token = true.
Proof.
  unfold recorded_undo_outcome, J.valid_undo.
  destruct (J.startup_ticket_index joint g token) as [ticket|]; [|discriminate].
  destruct (S.lookup (J.startup_ledger joint) g) as [attempt|]; [|discriminate].
  destruct (nth_error (S.tickets attempt) ticket) as [[|[]|]|]; now try discriminate.
Qed.

Lemma cleanup_step_stores_the_exact_ticket ledger g ticket leaked after :
  S.step ledger (S.Perform g (S.CompleteCleanup ticket leaked)) after ->
  exists attempt,
    S.lookup after g = Some attempt /\
    nth_error (S.tickets attempt) ticket = Some (cleanup_slot leaked).
Proof.
  intros Step. inversion Step as [|? ? ? prior later At Local _ _]; subst.
  inversion Local; subst. eexists. split.
  - unfold S.lookup, S.store. simpl find. now rewrite Nat.eqb_refl.
  - cbn [S.mark S.with_tickets S.tickets]. eapply I.replace_at_same; eassumption.
Qed.

Theorem accepted_exact_cleanup_ticket_is_a_retained_outcome joint g ticket token leaked after :
  J.startup_ticket_index joint g token = Some ticket ->
  J.next joint (J.StartupEvent g ticket (cleanup_event leaked)) = Some after ->
  J.direct after = J.direct joint /\
  (exists episode, D.episode_at (J.direct after) g = Some episode /\
    D.claimed episode = Some token) /\
  recorded_undo_outcome after g token = Some leaked.
Proof.
  intros Indexed Accepted.
  apply J.accepted_ticket_checks_base_and_ledger in Accepted
    as (episode & actual & At & Token & Guard & Same & Reservations & Step).
  assert (Exact : J.ticket_token joint g ticket = Some token).
  { unfold J.startup_ticket_index in Indexed. unfold J.ticket_token.
    destruct (D.get (J.reservation_tokens joint) g); [|discriminate].
    cbn [D.then_check] in *. now apply J.token_index_sound. }
  assert (actual = token) by congruence. subst actual.
  assert (Direct : J.direct after = J.direct joint) by (unfold J.direct; now rewrite Same).
  assert (Claimed : D.claimed episode = Some token).
  { destruct leaked; cbn [cleanup_event J.admissible_ticket] in Guard;
    apply J.startup_cleanup_reflects_claim in Guard; exact (proj2 Guard). }
  assert (S.step (J.startup_ledger joint)
    (S.Perform g (S.CompleteCleanup ticket leaked)) (J.startup_ledger after)) as Concrete.
  { now destruct leaked. }
  destruct (cleanup_step_stores_the_exact_ticket _ _ _ _ _ Concrete)
    as (attempt & Stored & Slot).
  split; [exact Direct|]. split.
  - exists episode. now rewrite Direct.
  - assert (J.startup_ticket_index after g token = Some ticket) as IndexAfter.
    { unfold J.startup_ticket_index in *. now rewrite Reservations. }
    unfold recorded_undo_outcome. rewrite IndexAfter, Stored, Slot.
    now destruct leaked.
Qed.

Theorem accepted_cleanup_receipt_offers_exact_report_observation s g ticket token leaked after :
  J.startup_ticket_index (P.joint (Q.publication s)) g token = Some ticket ->
  Q.next s (Q.Receipt (P.Ordinary (X.Lifecycle (J.StartupEvent g ticket (cleanup_event leaked))))) =
    Some after ->
  P.direct (Q.publication after) = P.direct (Q.publication s) /\
  (exists episode,
    D.episode_at (P.direct (Q.publication after)) g = Some episode /\ D.claimed episode = Some token) /\
  recorded_undo_outcome (P.joint (Q.publication after)) g token = Some leaked.
Proof.
  intros Index Accepted. apply ReceiptBridge.accepted_queue_receipt_projects in Accepted.
  apply ExpandedPublication.ordinary_accepted_projects_exact_chronological_step in Accepted.
  apply chronological_step_keeps_physical_state in Accepted. cbn [physical_command] in Accepted.
  eapply accepted_exact_cleanup_ticket_is_a_retained_outcome; eassumption.
Qed.
Definition remembered_reports startup joint :=
  PhysicalOffers.reports bool startup (recorded_undo_outcome joint).

Theorem retained_tracked_outcome_enables_checked_undo startup s g token episode leaked :
  X.frame s = X.Idle ->
  D.active_batch (D.routing_state (J.direct (X.base s))) = None ->
  RetirementProgress.frontier (J.direct (X.base s)) g episode ->
  D.invocation_held (J.direct (X.base s)) g = false ->
  D.cleaning episode = true -> D.claimed episode = Some token ->
  recorded_undo_outcome (X.base s) g token = Some leaked ->
  In (D.Undo g token) (CheckedOffers.next_commands (remembered_reports startup (X.base s)) s).
Proof.
  intros Idle Routing Frontier NoCalls Cleaning Claim Report.
  set (observed := remembered_reports startup (X.base s)).
  assert (RetirementProgress.retirement_action
    (PhysicalOffers.seen_startup observed) (PhysicalOffers.seen_cleanup observed)
    (J.direct (X.base s)) g episode (D.Undo g token)) as Record.
  { eapply RetirementProgress.record_undo; [exact Claim|exact Report]. }
  assert (exists target, D.next (J.direct (X.base s)) (D.Undo g token) = Some target) as Direct.
  { cbn [D.next]. rewrite Routing. cbn [D.ordinary_next].
    rewrite (proj1 Frontier). cbn [D.then_check]. unfold D.complete_undo.
    rewrite Claim. cbn [D.then_check]. rewrite Cleaning, Nat.eqb_refl. eexists; reflexivity. }
  destruct Direct as [target Taken].
  assert (FairAckDrain.retirement_side_ready (X.base s) (D.Undo g token)) as Side.
  { split; [discriminate|].
    exists (J.reservation_tokens (X.base s)), [], (J.startup_ledger (X.base s)).
    cbn [J.lifecycle_plan]. rewrite (recorded_undo_outcome_approves_joint_undo _ _ _ _ Report).
    now split. }
  destruct (FairAckDrain.direct_retirement_and_side_guards_enable_joined _ _ _ _ _ _ _
    Record Taken Side) as [joint Joint].
  apply CheckedOffers.next_commands_exact. split; [exact Idle|]. split.
  - right. exists g, episode, target. exact (conj Frontier (conj NoCalls (conj Record Taken))).
  - exists (X.with_base s joint X.Idle).
    assert (DrainCompletion.in_drain_profile (J.Lifecycle (D.Undo g token))) as Profile
      by (split; reflexivity).
    exact (DrainCompletion.idle_drain_step_obeys_exact_clean_gate _ _ _ Idle Profile Joint).
Qed.

End TrackedRetirement.

Print Assumptions TrackedRetirement.accepted_worker_receipt_consumes_exact_pending_generation.
Print Assumptions TrackedRetirement.recorded_undo_outcome_approves_joint_undo.
Print Assumptions TrackedRetirement.accepted_exact_cleanup_ticket_is_a_retained_outcome.
Print Assumptions TrackedRetirement.accepted_cleanup_receipt_offers_exact_report_observation.
Print Assumptions TrackedRetirement.retained_tracked_outcome_enables_checked_undo.
