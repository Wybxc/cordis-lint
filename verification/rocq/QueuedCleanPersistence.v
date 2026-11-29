(** A cleanup offer survives accepted foreign drain work until that
    exact generation's queued Clean is consumed. *)
From Stdlib Require Import List.
Require RetirementPumpCoverage ForeignRetirementFrame RetirementReceiptBridge
  PhysicalRetirementOffers CheckedRetirementOffers ChronologicalPhysicalClean
  PublicationProjection FairDrainCompletion FairAcknowledgedRetirement
  MixedDrainProgress JointDirectProjection ManagedCleanupEndpoint.
Import ListNotations.
Import RetirementPumpCoverage ForeignRetirementFrame RetirementReceiptBridge
  PhysicalRetirementOffers CheckedRetirementOffers ChronologicalPhysicalClean
  PublicationProjection FairDrainCompletion FairAcknowledgedRetirement MixedDrainProgress
  JointDirectProjection.DirectProjection.

Module QueuedClean.
Module Q := ReceiptBridge.Q.
Module P := ReceiptBridge.P.
Local Abbreviation Timeline := (@X.State J.CombinedState).
Local Abbreviation Event := (@X.Command J.Command).
Local Abbreviation direct s := (J.direct (X.base s)).

Definition chron_offer (s : Timeline) g :=
  exists target, X.next Joined.adapter s (PhysicalClean.chronological_clean g) = Some target.

Inductive chronology (g : nat) : Event -> Prop :=
| physical event : ForeignRetirement.command g event ->
    chronology g (X.Lifecycle (J.Lifecycle event))
| host_receipt event : FairAckDrain.direct_stutter event ->
    chronology g (X.Lifecycle event)
| managed_settlement watch draft event :
    ManagedCleanupEndpoint.CleanupEndpoint.ready_idle_cleanup (X.M.DraftEventAt watch draft event) ->
    chronology g (X.Reactive (X.M.DraftEventAt watch draft event)).

Lemma foreign_direct_is_in_drain_profile g event :
  ForeignRetirement.command g event -> DrainCompletion.in_drain_profile (J.Lifecycle event).
Proof. destruct 1; split; reflexivity. Qed.

Lemma chronological_clean_can_be_rebuilt (s : Timeline) g :
  X.frame s = X.Idle -> X.active_watch_drained s g = true ->
  (exists target, D.next (direct s) (D.Clean g) = Some target) ->
  chron_offer s g.
Proof.
  intros Idle Guard [direct_after Physical].
  exists (X.with_base s (PhysicalClean.joint_with_direct (X.base s) direct_after) X.Idle).
  apply PhysicalClean.chronological_clean_exact. split; [exact Idle|].
  split; [exact Guard|]. eexists. split; [|reflexivity].
  now rewrite PhysicalClean.joint_clean_is_exact_direct_step, Physical.
Qed.

Lemma chronological_offer_projects_direct (s : Timeline) g :
  chron_offer s g ->
  X.frame s = X.Idle /\ X.active_watch_drained s g = true /\
  exists target, D.next (direct s) (D.Clean g) = Some target.
Proof.
  intros [after Ready]. apply PhysicalClean.chronological_clean_exact in Ready as (Idle & Guard & joint & Step & _).
  split; [exact Idle|]. split; [exact Guard|].
  rewrite PhysicalClean.joint_clean_is_exact_direct_step in Step.
  destruct (D.next (direct s) (D.Clean g)) as [target|]; [now exists target|discriminate].
Qed.

Lemma accepted_idle_physical_preserves_chronological_clean (s : Timeline) g receipt after :
  DrainCompletion.in_drain_profile receipt ->
  (match direct_label receipt with
   | None => True
   | Some command => ForeignRetirement.command g command
   end) ->
  X.next Joined.adapter s (X.Lifecycle receipt) = Some after ->
  chron_offer s g -> chron_offer after g.
Proof.
  intros Profile Foreign Accepted Ready.
  destruct (chronological_offer_projects_direct _ _ Ready) as (Idle & Guard & Physical).
  destruct (MixedDrain.admitted_idle_drain_step_projects _ _ _ Idle Profile Accepted)
    as (JoinedStep & Frame & _).
  pose proof (combined_step_keeps_exact_direct_state _ _ _ JoinedStep) as Direct.
  apply chronological_clean_can_be_rebuilt.
  - now rewrite Frame.
  - now rewrite Frame.
  - destruct (direct_label receipt) as [command|] eqn:Label; cbn [labeled_step] in Direct.
    + eapply ForeignRetirement.accepted_foreign_retirement_preserves_direct_clean; eassumption.
    + now rewrite Direct.
Qed.

Theorem accepted_foreign_chronological_step_preserves_offer (s : Timeline) g event after :
  chronology g event -> X.next Joined.adapter s event = Some after ->
  chron_offer s g -> chron_offer after g.
Proof.
  intros Profile Step Ready. destruct Profile as [command Foreign|host Stutter|watch draft event Within].
  - eapply accepted_idle_physical_preserves_chronological_clean; [eapply foreign_direct_is_in_drain_profile; exact Foreign| |exact Step|exact Ready].
    exact Foreign.
  - eapply accepted_idle_physical_preserves_chronological_clean; [exact (DrainCompletion.label_free_is_in_drain_profile host Stutter)| |exact Step|exact Ready].
    unfold FairAckDrain.direct_stutter in Stutter. now rewrite Stutter.
  - destruct (chronological_offer_projects_direct _ _ Ready) as (Idle & Guard & Physical).
    unfold X.next in Step. rewrite Idle in Step.
    destruct (X.reactive_guard Joined.adapter s (X.M.DraftEventAt watch draft event));
      [|discriminate].
    destruct (X.M.next (X.managed s) (X.M.DraftEventAt watch draft event)) as [managed|] eqn:Managed;
      cbn [D.then_check] in Step; [|discriminate].
    injection Step as <-.
    apply chronological_clean_can_be_rebuilt; [reflexivity| |exact Physical].
    eapply ForeignRetirement.accepted_draft_local_edit_preserves_managed_clean_gate; eassumption.
Qed.

Inductive publication_event (g : nat) : P.Command -> Prop :=
| ordinary event : chronology g event -> publication_event g (P.Ordinary event)
| close_publication scope watch draft call : publication_event g (P.ClosePublication scope watch draft call).

Definition publication_offer p g :=
  exists target, P.next p (Q.clean g) = Some target.

Theorem accepted_foreign_publication_event_preserves_offer p g event after :
  publication_event g event -> P.next p event = Some after ->
  publication_offer p g -> publication_offer after g.
Proof.
  intros Profile Step [prior Ready].
  apply ExpandedPublication.ordinary_accepted_projects_exact_chronological_step in Ready.
  assert (chron_offer (P.timeline p) g) as Initial by now exists (P.timeline prior).
  assert (P.live_scopes after = true) as Live
    by (apply P.next_is_validated_candidate in Step; exact (proj2 Step)).
  assert (chron_offer (P.timeline after) g) as Later.
  { destruct Profile as [event Foreign|scope watch draft call].
    - apply ExpandedPublication.ordinary_accepted_projects_exact_chronological_step in Step.
      eapply accepted_foreign_chronological_step_preserves_offer; eassumption.
    - apply P.accepted_close_joins_local_drain_outer_ack_and_exact_draft_ack in Step
        as (_ & drained & acknowledged & _ & _ & _ & _ & Close & Ack & Draft & _).
      eapply (accepted_foreign_chronological_step_preserves_offer acknowledged g
        (X.Reactive (X.M.DraftEventAt watch draft (X.M.Ack call)))).
      + apply managed_settlement. reflexivity.
      + exact Draft.
      + eapply (accepted_foreign_chronological_step_preserves_offer drained g
          (X.Lifecycle (J.Lifecycle (D.Ack scope)))).
        * apply physical, ForeignRetirement.ack.
        * exact Ack.
        * eapply (accepted_foreign_chronological_step_preserves_offer (P.timeline p) g
            (ReceiptBridge.scope_closed_event scope)).
          -- apply host_receipt. reflexivity.
          -- exact Close.
          -- exact Initial. }
  destruct Later as [target Accepted].
  eexists. eapply PumpCoverage.checked_clean_lifts_to_publication_without_an_extra_guard; eassumption.
Qed.

Inductive command (g : nat) : Q.Command -> Prop :=
| queued other : command g (Q.EnqueueClean other)
| pump : command g Q.PumpEnd
| receipt event : publication_event g event -> command g (Q.Receipt event).

Lemma accepted_receipt_has_queue_update s event after :
  Q.next s (Q.Receipt event) = Some after ->
  Q.receipt_queue s event = Some (Q.queued after).
Proof.
  cbn [Q.next]. destruct (Q.receipt_queue s event) as [queue|]; cbn [D.then_check]; [|discriminate].
  destruct (P.next (Q.publication s) event); cbn [D.then_check]; [|discriminate].
  intros [= <-]. reflexivity.
Qed.

Lemma host_receipt_stutters_queue s host :
  FairAckDrain.direct_stutter host ->
  Q.receipt_queue s (P.Ordinary (X.Lifecycle host)) = Some (Q.queued s).
Proof.
  unfold FairAckDrain.direct_stutter, direct_label. intro Stutter.
  destruct host; try reflexivity; try discriminate.
Qed.

Lemma foreign_receipt_keeps_queue_member s g event queue :
  publication_event g event ->
  Q.receipt_queue s event = Some queue ->
  In g (Q.queued s) -> In g queue.
Proof.
  intros Profile Update Member. destruct Profile as [event Profile|].
  - destruct Profile as [command Physical|host Stutter|watch draft event Within].
    + destruct Physical; try solve [cbn [Q.receipt_queue] in Update; now injection Update as <-].
      change (Q.consume_clean (Q.queued s) generation = Some queue) in Update.
      apply Q.consumed_clean_is_at_head in Update. rewrite Update in Member.
      destruct Member as [Equal|Remaining]; [contradiction|exact Remaining].
    + rewrite (host_receipt_stutters_queue _ _ Stutter) in Update. now injection Update as <-.
    + cbn [Q.receipt_queue] in Update. now injection Update as <-.
  - cbn [Q.receipt_queue] in Update. now injection Update as <-.
Qed.

Definition pending g s := In g (Q.queued s) /\ publication_offer (Q.publication s) g.

Theorem accepted_foreign_drain_step_preserves_queued_clean s g event after :
  command g event -> Q.next s event = Some after -> pending g s -> pending g after.
Proof.
  intros Profile Step [Member Ready].
  destruct Profile as [other| |event Foreign].
  - apply Q.accepted_enqueue_has_a_fresh_guarded_offer in Step as (_ & _ & ->).
    split; [apply in_app_iff; now left|exact Ready].
  - apply Q.accepted_pump_end_has_no_unqueued_offer in Step as [-> _]. now split.
  - split.
    + eapply foreign_receipt_keeps_queue_member; [exact Foreign| |exact Member].
      eapply accepted_receipt_has_queue_update; exact Step.
    + eapply accepted_foreign_publication_event_preserves_offer; [exact Foreign| |exact Ready].
      eapply ReceiptBridge.accepted_queue_receipt_projects; exact Step.
Qed.

Theorem accepted_foreign_drain_preserves_queued_clean g before word after :
  Forall (command g) word -> Q.run Q.next before word = Some after ->
  pending g before -> pending g after.
Proof.
  intro Profile. revert before.
  induction Profile as [|event rest Allowed Tail IH]; intros before Accepted Ready; cbn [Q.run] in Accepted.
  - now injection Accepted as <-.
  - destruct (Q.next before event) as [middle|] eqn:Step; cbn [D.then_check] in Accepted; [|discriminate].
    apply (IH middle Accepted).
    eapply accepted_foreign_drain_step_preserves_queued_clean; eassumption.
Qed.

Theorem actual_foreign_drain_keeps_a_queued_checked_offer {Outcome}
    (reports : PhysicalOffers.Reports Outcome) prefix before g word after :
  Q.run Q.next Q.initial prefix = Some before ->
  In g (Q.queued before) ->
  In (D.Clean g) (CheckedOffers.next_commands reports (P.timeline (Q.publication before))) ->
  Forall (command g) word ->
  Q.run Q.next before word = Some after ->
  In g (Q.queued after) /\
  In (D.Clean g) (CheckedOffers.next_commands reports (P.timeline (Q.publication after))).
Proof.
  intros Reach Held Enabled Profile Accepted.
  pose proof (proj1 (PumpCoverage.reachable_checked_clean_is_exactly_a_publication_offer
    reports prefix before g Reach) Enabled) as Before.
  destruct (accepted_foreign_drain_preserves_queued_clean _ _ _ _ Profile Accepted (conj Held Before))
    as [Still [target Later]].
  apply ExpandedPublication.ordinary_accepted_projects_exact_chronological_step in Later.
  split; [exact Still|].
  eapply ReceiptBridge.checked_chronological_clean_produces_local_offer; exact Later.
Qed.

Module FIFOExample.
Definition before :=
  PumpCoverage.queued_prefix ++
  [PumpCoverage.lifecycle (D.Root 3 1 1);
   PumpCoverage.lifecycle (D.Begin 3 20 []);
   PumpCoverage.lifecycle (D.Publish 20);
   PumpCoverage.cut (X.VisibilityBegin (X.Published 20));
   PumpCoverage.cut X.VisibilityEnd;
   PumpCoverage.lifecycle (D.Request 3 D.Dispose);
   PumpCoverage.lifecycle (D.Close 20 [20]);
   PumpCoverage.cut (X.VisibilityBegin (X.Closed [20]));
   PumpCoverage.cut X.VisibilityEnd;
   Q.EnqueueClean 20; Q.PumpEnd].

Definition first_drains :=
  [Q.Receipt (Q.clean 10); PumpCoverage.lifecycle (D.Finish 10);
   PumpCoverage.lifecycle (D.Remove 2); Q.PumpEnd].

Example first_job_drains_in_the_foreign_profile : Forall (command 20) first_drains.
Proof. unfold first_drains. repeat constructor; discriminate. Qed.

Example second_job_is_enabled_after_the_checked_foreign_drain :
  match Q.run Q.next Q.initial before with
  | None => False
  | Some initial =>
      Q.queued initial = [10; 20] /\
      match Q.run Q.next initial first_drains with
      | None => False
      | Some ready =>
          Q.queued ready = [20] /\
          exists after, Q.next ready (Q.Receipt (Q.clean 20)) = Some after
      end
  end.
Proof. vm_compute. repeat split; eauto. Qed.
End FIFOExample.

End QueuedClean.

Print Assumptions QueuedClean.accepted_foreign_chronological_step_preserves_offer.
Print Assumptions QueuedClean.accepted_foreign_publication_event_preserves_offer.
Print Assumptions QueuedClean.accepted_foreign_drain_step_preserves_queued_clean.
Print Assumptions QueuedClean.actual_foreign_drain_keeps_a_queued_checked_offer.
Print Assumptions QueuedClean.FIFOExample.second_job_is_enabled_after_the_checked_foreign_drain.
