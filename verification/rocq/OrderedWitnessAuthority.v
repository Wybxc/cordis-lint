(** Identity and local work for a witnessed continuation refusal.
    All progress here follows the existing physical and invocation checkers. *)
From Stdlib Require Import List Bool PeanoNat.
Require JointLifecycle JointDirectProjection DirectOwnership DirectTableDomain
  OrderedContinuationHistory.
Import ListNotations.

Module OrderedWitness.
Module J := JointLifecycle.JointReplay.
Module D := DirectLifecycle.DirectReplay.
Module I := InvocationLifetime.Invocation.
Module C := InvocationReplay.Checker.
Module H := OrderedContinuationHistory.OrderedHistory.
Module DP := JointDirectProjection.DirectProjection.
Module DK := DirectTableDomain.DirectTableKeys.
Module Owners := DirectOwnership.Ownership.
Module B := PublishedObservation.SealedReads.

Definition pending s id := D.get (D.calls s) id.
Definition historically_admitted s id := In id (D.used_calls s).

Lemma historical_key_frames_put (s : D.State) id added (record : D.Call) :
  In id (D.used_calls s) ->
  negb (D.member added (D.used_calls s)) = true ->
  In id (added :: D.used_calls s) /\
  forall current, D.get (D.put (D.calls s) added record) id = Some current ->
    D.get (D.calls s) id = Some current.
Proof.
  intros Used Fresh. apply negb_true_iff, D.member_false_spec in Fresh.
  split; [now right|].
  intros current. rewrite B.get_put_other; [auto|]. intros ->. contradiction.
Qed.

(** If a consumed ID still has a row after a step, that row was already
    present before. In particular an acknowledged ID can never be reissued. *)
Lemma physical_step_preserves_call_history s command after id :
  D.next s command = Some after ->
  historically_admitted s id ->
  historically_admitted after id /\
  forall current, pending after id = Some current -> pending s id = Some current.
Proof.
  intros Step Used. unfold historically_admitted, pending in *.
  destruct command; try solve [
    apply D.atomic_close_checks_exact_tree in Step as [_ ->]; split; [exact Used|auto]].
  all: DK.expose_direct_write s Step.
  all: cbn [D.add_call D.with_calls D.with_routing D.calls D.used_calls].
  all: try solve [split; [exact Used|auto]].
  all: try solve [
    split; [exact Used|];
    intros current; rewrite Owners.drop_get; destruct (_ =? id); [discriminate|auto]].
  all: eapply historical_key_frames_put; [exact Used|].
  all: repeat rewrite andb_true_iff in Guard; tauto.
Qed.

Lemma physical_admission_remembers_call s request id owner provider token pins after :
  D.next s (D.CallEvent request id owner provider token pins) = Some after ->
  historically_admitted after id.
Proof.
  intro Step. DK.expose_direct_write s Step.
  cbn [historically_admitted D.with_routing D.add_call D.used_calls]. now left.
Qed.

Lemma joined_step_preserves_call_history s command after id :
  J.next s command = Some after ->
  historically_admitted (J.direct s) id ->
  historically_admitted (J.direct after) id /\
  forall current, pending (J.direct after) id = Some current -> pending (J.direct s) id = Some current.
Proof.
  intros Step Used. apply DP.combined_step_keeps_exact_direct_state in Step.
  destruct (DP.direct_label command) as [raw|].
  - eapply physical_step_preserves_call_history; eassumption.
  - cbn [DP.labeled_step] in Step. now rewrite Step.
Qed.

Theorem accepted_trace_preserves_call_history before word after id :
  J.AcceptedTrace before word after ->
  historically_admitted (J.direct before) id ->
  historically_admitted (J.direct after) id /\
  forall current, pending (J.direct after) id = Some current ->
    pending (J.direct before) id = Some current.
Proof.
  intro Run. induction Run; intro Used; [auto|].
  destruct (joined_step_preserves_call_history _ _ _ _ H Used) as [Middle Frame].
  destruct (IHRun Middle) as [Past Back]. split; [exact Past|].
  intros current Lookup. apply Frame, Back, Lookup.
Qed.

Lemma accepted_ack_has_pending_call before after id :
  J.next before (J.Lifecycle (D.Ack id)) = Some after ->
  exists record, pending (J.direct before) id = Some record.
Proof.
  intro Step. apply DP.combined_step_keeps_exact_direct_state in Step.
  cbn [DP.direct_label J.plain_command DP.labeled_step D.next] in Step.
  destruct (D.active_batch (D.routing_state (J.direct before))); [discriminate|].
  cbn [D.ordinary_next] in Step. unfold D.has in Step.
  destruct (D.get (D.calls (J.direct before)) id) as [record|] eqn:At; [now exists record|discriminate].
Qed.

Lemma accepted_admission_has_owned_registration
    before after request id owner provider token reported batch :
  D.active_batch (D.routing_state (J.direct before)) = Some batch ->
  J.next before (J.Lifecycle (D.CallEvent request id owner provider token reported)) = Some after ->
  exists entry entries episode item lane call,
    D.remaining_admissions batch = entry :: entries /\
    D.batch_request batch = request /\
    D.registered_owner (D.admitted_registration entry) = owner /\
    D.batch_generation batch = provider /\
    D.registered_token (D.admitted_registration entry) = token /\
    D.episode_at (J.direct before) owner = Some episode /\
    D.get (D.journal episode) token = Some item /\
    D.kind item = D.Registry /\ D.binding item = Some (lane, provider) /\
    historically_admitted (J.direct after) id /\
    pending (J.direct after) id = Some call /\
    D.handler_owner call = owner /\
    D.registry_generation call = provider /\ D.registration_token call = token.
Proof.
  intros Batch Step. apply DP.combined_step_keeps_exact_direct_state in Step.
  cbn [DP.direct_label J.plain_command DP.labeled_step] in Step.
  pose proof (physical_admission_remembers_call _ _ _ _ _ _ _ _ Step) as History.
  destruct (D.routed_admission_consumes_exact_head _ _ _ _ _ _ _ _ _ Batch Step)
    as (entry & entries & episode & Remaining & Request & Owner & Provider & Token &
      _ & _ & Episode & Registration & _ & _ & Pending).
  unfold D.bound_registration in Registration.
  destruct (D.get (D.journal episode) token) as [[kind binding slot rank]|] eqn:Owned;
    [|discriminate].
  destruct kind; destruct binding as [[lane bound]|];
    cbn [D.kind D.binding] in Registration; try discriminate.
  apply Nat.eqb_eq in Registration as <-.
  exists entry, entries, episode, (D.owned D.Registry (Some (lane, provider)) slot rank),
    lane, (D.call owner provider token (D.merged_view owner episode)
      (D.call_pins (J.direct before) owner provider episode)).
  repeat split; try assumption; symmetry; assumption.
Qed.

Lemma ordered_plan_retains_call_location state book command after id place :
  J.ordered_plan state book command = Some after ->
  D.get (J.ordered_location book) id = Some place ->
  D.get (J.ordered_location after) id = Some place.
Proof.
  intros Plan Located. destruct command; cbn [J.ordered_plan] in Plan.
  all: try solve [injection Plan as <-; exact Located].
  all: try solve [apply D.guarded_accept in Plan as [_ ->]; exact Located].
  - destruct command; cbn [J.ordered_plan] in Plan.
    all: try solve [injection Plan as <-; exact Located].
    all: try solve [apply D.guarded_accept in Plan as [_ ->]; exact Located].
    + unfold J.reserve_ordered in Plan.
      destruct (J.ordered_chain_at book request) as [chain|]; [|injection Plan as <-; exact Located].
      apply D.guarded_accept in Plan as [Valid ->].
      apply andb_true_iff in Valid as [_ Fresh].
      apply negb_true_iff in Fresh. unfold D.has in Fresh.
      cbn [J.ordered_location]. rewrite B.get_put_other; [exact Located|].
      intros ->. now rewrite Located in Fresh.
    + injection Plan as <-. unfold J.seal_ordered.
      destruct (J.ordered_chain_at book request); exact Located.
  - apply D.guarded_accept in Plan as [_ ->]. destruct mode, result; exact Located.
  - unfold J.enter_ordered in Plan.
    destruct (J.order_slot book request index call) as [[chain entry]|]; [|discriminate].
    cbn [D.then_check] in Plan. apply D.guarded_accept in Plan as [_ ->]. exact Located.
  - unfold J.forward_ordered in Plan.
    destruct (J.order_slot book request index call) as [[chain entry]|]; [|discriminate].
    cbn [D.then_check] in Plan.
    destruct (J.body_phase entry), (J.forwarded_work entry); try discriminate.
    apply D.guarded_accept in Plan as [_ ->]. exact Located.
  - unfold J.discard_ordered in Plan.
    destruct (J.order_slot book request index call) as [[chain entry]|]; [|discriminate].
    cbn [D.then_check] in Plan. apply D.guarded_accept in Plan as [_ ->]. exact Located.
Qed.

Lemma joined_step_retains_call_location before command after id place :
  J.next before command = Some after ->
  D.get (J.ordered_location (J.pending_ordered before)) id = Some place ->
  D.get (J.ordered_location (J.pending_ordered after)) id = Some place.
Proof.
  intros Run Found. eapply ordered_plan_retains_call_location; [|exact Found].
  exact (proj2 (J.accepted_ordered_projection _ _ _ Run)).
Qed.

Theorem joined_trace_retains_call_location before word after id place :
  J.AcceptedTrace before word after ->
  D.get (J.ordered_location (J.pending_ordered before)) id = Some place ->
  D.get (J.ordered_location (J.pending_ordered after)) id = Some place.
Proof.
  intros Run. induction Run; [auto|]. intros Found. apply IHRun.
  eapply joined_step_retains_call_location; eassumption.
Qed.

Lemma joined_step_lifetime_safe s command after :
  J.next s command = Some after ->
  J.lifetime_safe (J.invocation (J.lifecycle s)) ->
  J.lifetime_safe (J.invocation (J.lifecycle after)).
Proof.
  intros Run Safe. apply J.accepted_ordered_projection in Run as [Life _].
  destruct command; cbn [J.lifecycle_projection J.plain_command] in Life.
  all: try solve [eapply J.joint_next_preserves_lifetime; eassumption].
  all: try solve [
    unfold J.outside_admission_batch in Life;
    destruct (D.active_batch (D.routing_state (J.direct s))); [discriminate|];
    injection Life as <-; exact Safe].
  all: try solve [injection Life as <-; exact Safe].
  change (J.next_lifecycle (J.lifecycle s) (J.Local call (I.StartTracked work)) =
    Some (J.lifecycle after)) in Life.
  eapply J.joint_next_preserves_lifetime; eassumption.
Qed.

Lemma joined_trace_lifetime_safe before word after :
  J.AcceptedTrace before word after ->
  J.lifetime_safe (J.invocation (J.lifecycle before)) ->
  J.lifetime_safe (J.invocation (J.lifecycle after)).
Proof.
  intro Run. induction Run; [auto|]. intros Safe. apply IHRun.
  eapply joined_step_lifetime_safe; eassumption.
Qed.

Lemma joined_trace_from_init_lifetime_safe before word :
  J.AcceptedTrace J.initial word before ->
  J.lifetime_safe (J.invocation (J.lifecycle before)).
Proof.
  intros Run. eapply joined_trace_lifetime_safe; [exact Run|].
  cbn [J.initial J.lifecycle J.initial_lifecycle J.invocation].
  split; [exact C.start_covers|].
  intros g (call & view & status & At & _). discriminate.
Qed.

Lemma accepted_call_projects_exact_invocation before after request id owner provider token pins call :
  C.covers (J.invocation (J.lifecycle before)) ->
  J.next before (J.Lifecycle (D.CallEvent request id owner provider token pins)) = Some after ->
  pending (J.direct after) id = Some call ->
  exists view,
    J.snapshot (J.lifecycle before) call = Some view /\
    I.step (J.resolve request view) (fun _ => J.base_ready (J.direct before))
      (C.model (J.invocation (J.lifecycle before))) (I.Admit id request)
      (C.model (J.invocation (J.lifecycle after))) /\
    I.invocations (C.model (J.invocation (J.lifecycle after))) id = Some (view, I.running).
Proof.
  intros Covers Step Call. apply J.accepted_ordered_projection in Step as [Life _].
  cbn [J.lifecycle_projection J.plain_command J.next_lifecycle J.lifecycle_next] in Life.
  destruct (D.next (J.base (J.lifecycle before)) (D.CallEvent request id owner provider token pins)) as [direct|];
    [|discriminate].
  cbn [D.then_check] in Life. unfold J.admit in Life.
  destruct (D.get (D.calls direct) id) as [row|] eqn:Found; [|discriminate].
  cbn [D.then_check] in Life.
  destruct (J.snapshot (J.lifecycle before) row) as [view|] eqn:Snapshot;
    [|discriminate].
  cbn [D.then_check] in Life.
  destruct (C.next (J.resolve request view) (J.base_readyb (J.base (J.lifecycle before)))
    (J.invocation (J.lifecycle before)) (I.Admit id request)) as [model|] eqn:Admitted;
    [|discriminate].
  cbn [D.then_check] in Life. injection Life as Life.
  change (D.get (D.calls (J.base (J.lifecycle after))) id = Some call) in Call.
  rewrite <- Life in Call. cbn [J.base] in Call. rewrite Found in Call. injection Call as <-.
  exists view. split; [exact Snapshot|].
  apply J.checked_transition in Admitted as [Native _]; [|exact Covers].
  rewrite <- Life. cbn [J.invocation]. split; [exact Native|].
  inversion Native; subst. cbn [I.at_invocation I.invocations]. rewrite I.update_same.
  match goal with
  | Observed : J.resolve _ _ _ _ = _ |- _ =>
      unfold J.resolve in Observed; rewrite Nat.eqb_refl in Observed; congruence
  end.
Qed.

Lemma accepted_finish_is_actual_work before after id ticket :
  C.covers (J.invocation (J.lifecycle before)) ->
  J.next before (J.Local id (I.FinishWork ticket)) = Some after ->
  I.step J.no_dispatch (fun _ => J.base_ready (J.direct before))
    (C.model (J.invocation (J.lifecycle before))) (I.Perform id (I.FinishWork ticket))
    (C.model (J.invocation (J.lifecycle after))).
Proof.
  intros Cover Step. apply J.accepted_ordered_projection in Step as [Life _].
  cbn [J.lifecycle_projection J.plain_command] in Life.
  apply (J.accepted_local_checks_lifetime _ _ _ _ Cover) in Life as (_ & Native & _).
  exact Native.
Qed.

Lemma accepted_finish_requires_pending_ticket before after id ticket :
  C.covers (J.invocation (J.lifecycle before)) ->
  J.next before (J.Local id (I.FinishWork ticket)) = Some after ->
  exists view status,
    I.invocations (C.model (J.invocation (J.lifecycle before))) id = Some (view, status) /\
    nth_error (I.running_work status) ticket = Some true.
Proof.
  intros Cover Step. pose proof (accepted_finish_is_actual_work _ _ _ _ Cover Step) as Native.
  inversion Native as [| | | |model call view status action updated At Live Local]; subst.
  exists view, status. split; [exact At|]. now inversion Local.
Qed.

Lemma completed_ordered_work_drains_its_exact_successor s after request index id ticket :
  D.get (J.ordered_location (J.pending_ordered s)) id = Some (request, index) ->
  H.observed_redemption s request index id = Some ticket ->
  J.next s (J.Local id (I.FinishWork ticket)) = Some after ->
  exists chain,
    J.ordered_chain_at (J.pending_ordered s) request = Some chain /\
    forall child, J.receipt_at chain (S index) = Some child ->
      pending (J.direct s) (J.ordered_call child) = None.
Proof.
  intros Location Redemption Step.
  apply H.observed_redemption_exact in Redemption as (chain & Chain & Sealed & Receipt).
  exists chain. split; [exact Chain|]. intros child Next.
  assert (Slot : J.slot_for_call (J.pending_ordered s) id =
    Some (index, (chain, J.ordered_receipt id J.EnteredBody (Some ticket)))).
  { unfold J.slot_for_call. rewrite Location. cbn [D.then_check].
    unfold J.order_slot. rewrite Chain. cbn [D.then_check].
    rewrite Receipt. cbn [D.then_check J.ordered_call]. rewrite Sealed, Nat.eqb_refl.
    reflexivity. }
  exact (J.ordered_work_finish_requires_exact_child_outer_ack _ _ _ _ _ _ _
    _ Slot eq_refl Next Step).
Qed.

Lemma accepted_outer_ack_observes_closed_local before after id :
  J.next before (J.Lifecycle (D.Ack id)) = Some after ->
  (exists view status,
    I.invocations (C.model (J.invocation (J.lifecycle before))) id = Some (view, status) /\
    I.phase status = I.Acknowledged) /\
  pending (J.direct after) id = None.
Proof.
  intro Step. apply J.accepted_ordered_projection in Step as [Life _].
  cbn [J.lifecycle_projection J.plain_command] in Life.
  apply J.outer_ack_requires_local_scope_closed in Life as (view & status & Closed & Phase & Gone & _).
  split; [now exists view, status|exact Gone].
Qed.

Lemma accepted_trace_append before middle after first last :
  J.AcceptedTrace before first middle ->
  J.AcceptedTrace middle last after ->
  J.AcceptedTrace before (first ++ last) after.
Proof.
  intros First. induction First as [s|s event tail next final Step Tail IH];
    cbn [app]; [auto|].
  intro Last. econstructor; [exact Step|now apply IH].
Qed.

Lemma accepted_singleton before command after :
  J.next before command = Some after -> J.AcceptedTrace before [command] after.
Proof. intro Step. econstructor; [exact Step|constructor]. Qed.

(** The read at [duplicate] is an observation of the original work, between
    accepted completion of that work and actual outer acknowledgement.
    Chronology of the source attempt and JavaScript execution ownership
    are the host's evidence, not an extra logical transition. *)
Theorem accepted_joined_repeat_keeps_its_selected_registration
    initial_word opening select_word forward_word finish_word refuse_word ack_word
    before_open opened selected admitted before_forward forwarded
    before_finish finished duplicate before_ack acknowledged
    request id owner provider token pins prior batch ticket :
  J.AcceptedTrace J.initial initial_word before_open ->
  H.opens_request opening request ->
  J.next before_open opening = Some opened ->
  J.AcceptedTrace opened select_word selected ->
  D.active_batch (D.routing_state (J.direct selected)) = Some batch ->
  J.ordered_chain_at (J.pending_ordered selected) request = Some prior ->
  J.next selected (J.Lifecycle (D.CallEvent request id owner provider token pins)) = Some admitted ->
  let index := length (J.ordered_receipts prior) in
  J.AcceptedTrace admitted forward_word before_forward ->
  J.next before_forward (J.OrderedNext request index id ticket) = Some forwarded ->
  J.AcceptedTrace forwarded finish_word before_finish ->
  J.next before_finish (J.Local id (I.FinishWork ticket)) = Some finished ->
  J.AcceptedTrace finished refuse_word duplicate ->
  J.AcceptedTrace duplicate ack_word before_ack ->
  J.next before_ack (J.Lifecycle (D.Ack id)) = Some acknowledged ->
  exists looked_up call lane entry rest item snapshot,
    D.remaining_admissions batch = entry :: rest /\
    D.registered_token (D.admitted_registration entry) = token /\
    D.episode_at (J.direct selected) owner = Some looked_up /\
    D.get (D.journal looked_up) token = Some item /\
    D.kind item = D.Registry /\ D.binding item = Some (lane, provider) /\
    D.handler_owner call = owner /\ D.registry_generation call = provider /\
    D.registration_token call = token /\
    pending (J.direct admitted) id = Some call /\
    pending (J.direct before_finish) id = Some call /\
    pending (J.direct duplicate) id = Some call /\
    pending (J.direct before_ack) id = Some call /\
    I.step (J.resolve request snapshot) (fun _ => J.base_ready (J.direct selected))
      (C.model (J.invocation (J.lifecycle selected))) (I.Admit id request)
      (C.model (J.invocation (J.lifecycle admitted))) /\
    I.step J.no_dispatch (fun _ => J.base_ready (J.direct before_forward))
      (C.model (J.invocation (J.lifecycle before_forward))) (I.Perform id (I.StartTracked ticket))
      (C.model (J.invocation (J.lifecycle forwarded))) /\
    I.step J.no_dispatch (fun _ => J.base_ready (J.direct before_finish))
      (C.model (J.invocation (J.lifecycle before_finish))) (I.Perform id (I.FinishWork ticket))
      (C.model (J.invocation (J.lifecycle finished))) /\
    (exists chain, J.ordered_chain_at (J.pending_ordered before_finish) request = Some chain /\
      forall successor, J.receipt_at chain (S index) = Some successor ->
        pending (J.direct before_finish) (J.ordered_call successor) = None) /\
    H.observed_redemption duplicate request index id = Some ticket /\
    (exists capture status,
      I.invocations (C.model (J.invocation (J.lifecycle before_ack))) id = Some (capture, status) /\
      I.phase status = I.Acknowledged) /\
    pending (J.direct acknowledged) id = None.
Proof.
  intros Initial Opening Open Select Locked Chain Admit index Travel Forward Between Finish ToRefusal ToAck Ack.
  destruct (accepted_admission_has_owned_registration _ _ _ _ _ _ _ _ _ Locked Admit)
    as (entry & rest & episode & item & lane & original & Head & _ & _ & _ &
      Tag & AtEpisode & AtItem & Kind & Binding & Used & Admitted & Owner & Registry & Token).
  pose proof (joined_trace_from_init_lifetime_safe _ _ Initial) as Safe0.
  pose proof (joined_step_lifetime_safe _ _ _ Open Safe0) as Safe1.
  pose proof (joined_trace_lifetime_safe _ _ _ Select Safe1) as SafeSelected.
  pose proof (joined_step_lifetime_safe _ _ _ Admit SafeSelected) as SafeAdmitted.
  pose proof (joined_trace_lifetime_safe _ _ _ Travel SafeAdmitted) as SafeBeforeForward.
  pose proof (joined_step_lifetime_safe _ _ _ Forward SafeBeforeForward) as SafeForwarded.
  pose proof (joined_trace_lifetime_safe _ _ _ Between SafeForwarded) as SafeBeforeFinish.
  destruct (accepted_call_projects_exact_invocation _ _ _ _ _ _ _ _ _ (proj1 SafeSelected) Admit Admitted)
    as (snapshot & _ & RealAdmit & _).
  pose proof (proj1 (J.ordered_next_starts_fresh_work_and_is_one_shot _ _ _ _ _ _
    (proj1 SafeBeforeForward) Forward)) as Start.
  pose proof (accepted_finish_is_actual_work _ _ _ _ (proj1 SafeBeforeFinish) Finish) as Work.
  pose proof (proj2 (J.ordered_admission_reserves_actual_call_at_next_slot _ _ _ _ _ _ _ _ _ Chain Admit))
    as InitialLocation.
  assert (ToFinish : J.AcceptedTrace admitted
      (forward_word ++ J.OrderedNext request index id ticket :: finish_word) before_finish).
  { eapply accepted_trace_append; [exact Travel|].
    econstructor; eassumption. }
  pose proof (joined_trace_retains_call_location _ _ _ _ _ ToFinish InitialLocation) as Located.
  assert (ToDuplicate : J.AcceptedTrace before_finish
      (J.Local id (I.FinishWork ticket) :: refuse_word) duplicate)
    by (econstructor; eassumption).
  assert (FromOpen : J.AcceptedTrace opened
      (select_word ++ J.Lifecycle (D.CallEvent request id owner provider token pins) :: forward_word)
      before_forward).
  { eapply accepted_trace_append; [exact Select|].
    econstructor; eassumption. }
  assert (PastFinish : J.AcceptedTrace forwarded
      (finish_word ++ J.Local id (I.FinishWork ticket) :: refuse_word) duplicate).
  { eapply accepted_trace_append; eassumption. }
  pose proof (proj1 (H.opened_route_next_is_one_shot_through_accepted_history
    _ _ _ _ _ _ _ _ _ _ _ _ Opening Open FromOpen Forward Between)) as RedeemedAtFinish.
  pose proof (proj1 (H.opened_route_next_is_one_shot_through_accepted_history
    _ _ _ _ _ _ _ _ _ _ _ _ Opening Open FromOpen Forward PastFinish)) as RedeemedAtRefusal.
  pose proof (completed_ordered_work_drains_its_exact_successor _ _ _ _ _ _
    Located RedeemedAtFinish Finish) as Successor.
  destruct (accepted_ack_has_pending_call _ _ _ Ack) as [final_row BeforeAck].
  destruct (accepted_trace_preserves_call_history _ _ _ _ ToFinish Used) as [UsedFinish BackFinish].
  destruct (accepted_trace_preserves_call_history _ _ _ _ ToDuplicate UsedFinish) as [UsedDuplicate BackRefusal].
  destruct (accepted_trace_preserves_call_history _ _ _ _ ToAck UsedDuplicate) as [_ BackAck].
  pose proof (BackAck _ BeforeAck) as BeforeRefusal.
  pose proof (BackRefusal _ BeforeRefusal) as BeforeFinish.
  pose proof (BackFinish _ BeforeFinish) as BeforeAdmit.
  rewrite Admitted in BeforeAdmit. injection BeforeAdmit as <-.
  destruct (accepted_outer_ack_observes_closed_local _ _ _ Ack) as [Closed Removed].
  exists episode, original, lane, entry, rest, item, snapshot.
  repeat split; assumption.
Qed.

End OrderedWitness.

Print Assumptions OrderedWitness.accepted_admission_has_owned_registration.
Print Assumptions OrderedWitness.accepted_trace_preserves_call_history.
Print Assumptions OrderedWitness.accepted_call_projects_exact_invocation.
Print Assumptions OrderedWitness.accepted_finish_requires_pending_ticket.
Print Assumptions OrderedWitness.accepted_joined_repeat_keeps_its_selected_registration.
