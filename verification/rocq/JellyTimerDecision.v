(** An authenticated source demand identifies a managed timer registration
    and the authored operations of its callback. An independent runtime
    observation identifies the physical registration and its calls. Neither
    source coverage nor a host notification is an invocation admission. *)

From Stdlib Require Import Bool List PeanoNat.
Require JellyHandoffDecision ManagedTimerReplay.
Import ListNotations.

Module TimerDecision.
Module H := JellyHandoffDecision.HandoffDecision.
Module Facts := H.C.
Module T := ManagedTimerReplay.TimerReplay.
Module I := T.I.
Module C := T.C.

Record TimerRoute := timer_route {
  component_site : nat;
  activation_entry : nat;
  registration_site : nat;
  callback_entry : nat;
  source_mode : T.TimerMode;
  delay_site : nat;
  option_sites : list nat;
  source_ref : bool
}.

Definition timer_route_eq (left right : TimerRoute) : {left = right} + {left <> right}.
Proof. decide equality; try apply Nat.eq_dec; try decide equality; apply Nat.eq_dec. Defined.

Record OperationRoute := operation_route {
  operation_timer : TimerRoute;
  operation_site : nat;
  use_site : nat;
  service_site : nat;
  provision_site : nat;
  member : nat;
  provider_entry : nat
}.

Definition operation_route_eq (left right : OperationRoute) :
  {left = right} + {left <> right}.
Proof. decide equality; try apply Nat.eq_dec; apply timer_route_eq. Defined.

Inductive Role := TimerTask (path : TimerRoute) | TimerOperation (path : OperationRoute).

Definition role_eq (left right : Role) : {left = right} + {left <> right}.
Proof. decide equality; [apply timer_route_eq|apply operation_route_eq]. Defined.

Record Demand := demand { role : Role; key : nat }.

Definition target wanted :=
  match role wanted with
  | TimerTask path => callback_entry path
  | TimerOperation path => provider_entry path
  end.

Record Observation := observation { observed_role : Role; facts : H.SlotObservation }.

Definition covers wanted row :=
  if role_eq (observed_role row) (role wanted) then
    match H.expected (facts row) with
    | Some (slot, entry) =>
        (slot =? key wanted) && (entry =? target wanted) &&
        H.authenticated (facts row) && H.exact_facts (H.observed (facts row)) slot entry
    | None => false
    end
  else false.

Record Source := source {
  source_supported : bool;
  source_timer : TimerRoute;
  task_key : nat;
  operation_demands : list (OperationRoute * nat)
}.

Definition task_demand src := demand (TimerTask (source_timer src)) (task_key src).

Definition covers_operations src operations :=
  forallb (fun '(path, slot) =>
    (if timer_route_eq (operation_timer path) (source_timer src) then true else false) &&
    existsb (covers (demand (TimerOperation path) slot)) operations) (operation_demands src).

Definition verified complete src task operations :=
  complete && source_supported src && covers (task_demand src) task && covers_operations src operations.

Theorem coverage_has_exact_authored_timer_role wanted row :
  covers wanted row = true ->
  observed_role row = role wanted /\
  H.expected (facts row) = Some (key wanted, target wanted) /\
  H.authenticated (facts row) = true /\
  In (Facts.fact (key wanted) (Facts.Known (target wanted))) (H.observed (facts row)) /\
  ~ In (Facts.fact (key wanted) Facts.Open) (H.observed (facts row)) /\
  forall retained, In (Facts.fact (key wanted) (Facts.Known retained)) (H.observed (facts row)) ->
    retained = target wanted.
Proof.
  unfold covers. destruct (role_eq (observed_role row) (role wanted)) as [Role|]; [|discriminate].
  destruct (H.expected (facts row)) as [[slot entry]|] eqn:Expected; [|discriminate].
  rewrite !andb_true_iff, !Nat.eqb_eq. intros (((-> & ->) & Authenticated) & Exact).
  apply H.exact_facts_spec in Exact. tauto.
Qed.

Theorem verified_requires_task_and_each_authored_operation complete src task operations :
  verified complete src task operations = true ->
  complete = true /\ source_supported src = true /\ covers (task_demand src) task = true /\
  forall path slot, In (path, slot) (operation_demands src) ->
    operation_timer path = source_timer src /\
    exists row, In row operations /\ covers (demand (TimerOperation path) slot) row = true.
Proof.
  unfold verified, covers_operations. rewrite !andb_true_iff, forallb_forall.
  intros (((Complete & Supported) & Task) & All).
  split; [exact Complete|]. split; [exact Supported|]. split; [exact Task|].
  intros path slot InSource. specialize (All (path, slot) InSource).
  cbn in All. destruct (timer_route_eq (operation_timer path) (source_timer src)); [|discriminate].
  now apply existsb_exists in All.
Qed.

Record Coordinate := coordinate { timer_id : nat; owner_generation : nat }.

(** The interpretation consumes independent instrumentation from the
    application and runtime. It is the premise that connects source-site
    identities to physical registrations and records the actual scheduling
    arguments. The lifecycle checker does not evaluate delay or ref. *)
Record Interpretation := interpretation {
  registration_observed : TimerRoute -> Coordinate -> T.State -> T.State -> Prop;
  callback_observed : TimerRoute -> Coordinate -> nat -> I.Snapshot -> T.State -> Prop;
  operation_observed : OperationRoute -> Coordinate -> nat -> nat -> nat -> nat -> T.State -> Prop
}.

Definition bound_registration meaning path receipt current :=
  exists before registered history,
    registration_observed meaning path receipt before registered /\
    T.next before (T.Register (timer_id receipt) (owner_generation receipt) (source_mode path)) =
      Some registered /\
    T.run registered history = Some current.

Lemma accepted_registration_installs_exact_timer before id g mode after :
  T.next before (T.Register id g mode) = Some after ->
  T.timers after id = Some (T.timer g mode T.Armed []).
Proof.
  intros Accepted. apply T.next_checks_local in Accepted. cbn [T.local_timer_step] in Accepted.
  destruct (T.timers before id); [discriminate|].
  apply T.checked_guard in Accepted as [_ ->]. apply I.update_same.
Qed.

Definition retains old current :=
  T.owner current = T.owner old /\ T.mode current = T.mode old /\
  incl (T.calls old) (T.calls current).

Lemma retains_refl row : retains row row.
Proof. unfold retains; auto using incl_refl. Qed.

Lemma retains_trans old middle current :
  retains old middle -> retains middle current -> retains old current.
Proof.
  unfold retains. intros (Owner1 & Mode1 & Calls1) (Owner2 & Mode2 & Calls2).
  split; [congruence|]. split; [congruence|]. eauto using incl_tran.
Qed.

Lemma accepted_step_retains_timer before command after id old :
  T.timers before id = Some old -> T.next before command = Some after ->
  exists current, T.timers after id = Some current /\ retains old current.
Proof.
  intros At Accepted. apply T.next_checks_local in Accepted.
  destruct command as [changed g mode|changed call view|changed|changed leaked|event];
    cbn [T.local_timer_step] in Accepted.
  - destruct (T.timers before changed) eqn:Fresh; [discriminate|].
    assert (Different : id <> changed) by congruence.
    apply T.checked_guard in Accepted as [_ ->]. exists old. split; [|apply retains_refl].
    cbn [T.timers]. now rewrite I.update_different.
  - destruct (T.timers before changed) as [row|] eqn:Found; cbn [T.and_then] in Accepted; [|discriminate].
    apply T.checked_guard in Accepted as [_ ->].
    destruct (Nat.eq_dec id changed) as [->|Different].
    + rewrite At in Found. injection Found as <-.
      exists (T.deliver_record old call). split; [apply T.row_at_changed|].
      unfold retains. cbn [T.deliver_record T.owner T.mode T.calls]. auto using incl_tl, incl_refl.
    + exists old. split; [now rewrite T.row_at_other|apply retains_refl].
  - destruct (T.timers before changed) as [row|] eqn:Found; cbn [T.and_then] in Accepted; [|discriminate].
    apply T.checked_guard in Accepted as [_ ->].
    destruct (Nat.eq_dec id changed) as [->|Different].
    + rewrite At in Found. injection Found as <-.
      exists (T.with_phase old T.Canceled). split; [apply T.row_at_changed|].
      unfold retains. cbn [T.with_phase T.owner T.mode T.calls]. auto using incl_refl.
    + exists old. split; [now rewrite T.row_at_other|apply retains_refl].
  - destruct (T.timers before changed) as [row|] eqn:Found; cbn [T.and_then] in Accepted; [|discriminate].
    destruct (T.phase row); try discriminate. apply T.checked_guard in Accepted as [_ ->].
    destruct (Nat.eq_dec id changed) as [->|Different].
    + rewrite At in Found. injection Found as <-.
      exists (T.with_phase old (if leaked then T.Leaked else T.Released)).
      split; [apply T.row_at_changed|].
      unfold retains. cbn [T.with_phase T.owner T.mode T.calls]. auto using incl_refl.
    + exists old. split; [now rewrite T.row_at_other|apply retains_refl].
  - destruct event; try (injection Accepted as <-; exists old; auto using retains_refl).
    apply T.checked_guard in Accepted as [_ ->]. exists old. auto using retains_refl.
Qed.

Lemma accepted_word_retains_timer before history after id old :
  T.timers before id = Some old -> T.run before history = Some after ->
  exists current, T.timers after id = Some current /\ retains old current.
Proof.
  revert before old. induction history as [|command rest IH]; intros before old At Accepted;
    cbn [T.run] in Accepted.
  - injection Accepted as <-. exists old. auto using retains_refl.
  - destruct (T.next before command) as [middle|] eqn:Move; cbn [T.and_then] in Accepted; [|discriminate].
    destruct (accepted_step_retains_timer _ _ _ _ _ At Move) as (row & Middle & Retained).
    destruct (IH _ _ Middle Accepted) as (current & Current & Final).
    exists current. split; [exact Current|eauto using retains_trans].
Qed.

Theorem bound_registration_preserves_timer_owner_and_mode meaning path receipt current :
  bound_registration meaning path receipt current ->
  exists row, T.timers current (timer_id receipt) = Some row /\
    T.owner row = owner_generation receipt /\ T.mode row = source_mode path.
Proof.
  intros (before & registered & history & _ & Register & Run).
  apply accepted_registration_installs_exact_timer in Register.
  destruct (accepted_word_retains_timer _ _ _ _ _ Register Run) as (row & At & Owner & Mode & _).
  now exists row.
Qed.

(** A host notification can occur without a proposed admission. Even with a
    proposal, refusal has no lifecycle effect. *)
Definition notify before receipt proposal :=
  match proposal with
  | None => (false, before)
  | Some (call, view) => T.replay_one before (T.Deliver (timer_id receipt) call view)
  end.

Lemma notification_receipt_is_exact before receipt call view after :
  notify before receipt (Some (call, view)) = (true, after) <->
  T.next before (T.Deliver (timer_id receipt) call view) = Some after.
Proof.
  unfold notify, T.replay_one.
  destruct (T.next before (T.Deliver (timer_id receipt) call view)); split; congruence.
Qed.

Theorem refused_notification_creates_no_work before receipt proposal after :
  notify before receipt proposal = (false, after) -> after = before.
Proof.
  destruct proposal as [[call view]|]; unfold notify, T.replay_one.
  - destruct (T.next before (T.Deliver (timer_id receipt) call view)); congruence.
  - congruence.
Qed.

Definition bound_delivery meaning path receipt before call view admitted :=
  bound_registration meaning path receipt before /\
  callback_observed meaning path receipt call view admitted /\
  notify before receipt (Some (call, view)) = (true, admitted).

Theorem verified_notification_admits_exact_registered_callback
  complete src task operations meaning receipt before call view admitted :
  verified complete src task operations = true ->
  bound_delivery meaning (source_timer src) receipt before call view admitted ->
  covers (task_demand src) task = true /\
  exists row,
    T.timers before (timer_id receipt) = Some row /\ T.mode row = source_mode (source_timer src) /\
    I.owner_generation view = owner_generation receipt /\ I.registry_generation view = owner_generation receipt /\
    I.invocations (C.model (T.invocation admitted)) call = Some (view, I.running) /\
    forall generation, In generation (I.pins view) -> I.held (C.model (T.invocation admitted)) generation.
Proof.
  intros Verified (Registered & _ & Notice).
  destruct (verified_requires_task_and_each_authored_operation _ _ _ _ Verified) as (_ & _ & Task & _).
  split; [exact Task|].
  apply notification_receipt_is_exact in Notice.
  destruct (bound_registration_preserves_timer_owner_and_mode _ _ _ _ Registered)
    as (row & At & Owner & Mode).
  destruct (T.accepted_delivery_captures_actual_invocation _ _ _ _ _ Notice)
    as (stored & Found & _ & _ & OwnerView & Registry & _ & Capture & Holds).
  rewrite At in Found. injection Found as <-.
  exists row. repeat split; try congruence.
  intros generation InView. exact (proj2 (Holds _ InView)).
Qed.

Theorem canceled_timer_rejects_later_notifications before receipt canceled history current proposal :
  T.next before (T.Cancel (timer_id receipt)) = Some canceled ->
  T.run canceled history = Some current ->
  notify current receipt proposal = (false, current).
Proof.
  intros Cancel Run. destruct proposal as [[call view]|]; [|reflexivity].
  unfold notify, T.replay_one.
  now rewrite (T.canceled_timer_refuses_even_prequeued_delivery _ _ _ _ _ call view Cancel Run).
Qed.

Theorem nonaccepting_owner_rejects_notification meaning path receipt current proposal :
  bound_registration meaning path receipt current ->
  I.generation_phase (C.model (T.invocation current)) (owner_generation receipt) <> I.Accepting ->
  notify current receipt proposal = (false, current).
Proof.
  intros Registered Closed. destruct proposal as [[call view]|]; [|reflexivity].
  unfold notify, T.replay_one.
  destruct (T.next current (T.Deliver (timer_id receipt) call view)) as [after|] eqn:Notice; [|reflexivity].
  destruct (bound_registration_preserves_timer_owner_and_mode _ _ _ _ Registered)
    as (row & At & Owner & _).
  destruct (T.accepted_delivery_captures_actual_invocation _ _ _ _ _ Notice)
    as (stored & Found & _ & _ & ViewOwner & _ & _ & _ & Holds).
  rewrite At in Found. injection Found as <-.
  assert (Pinned : In (owner_generation receipt) (I.pins view)).
  { apply I.pins_exact. left. congruence. }
  exact (False_rect _ (Closed (proj1 (Holds _ Pinned)))).
Qed.

Lemma accepted_operation_uses_captured_provider before after call view local service provider ticket :
  I.invocations (C.model (T.invocation before)) call = Some (view, local) ->
  T.next before (T.Invocation (C.InvocationEvent call (I.StartCall service provider ticket))) = Some after ->
  I.selected_provider view service = Some provider /\ In provider (I.pins view).
Proof.
  intros At Move. apply T.accepted_step_projects_invocation in Move.
  cbn [T.project_state T.project C.apply_command C.command_action C.next] in Move.
  rewrite At in Move. destruct (C.liveb local); [|discriminate].
  destruct (C.local_next view local (I.StartCall service provider ticket)) as [status|] eqn:Local;
    [|discriminate].
  apply C.local_next_sound in Local. now apply I.call_uses_captured_generation in Local.
Qed.

Theorem verified_operation_uses_exact_captured_provider
  complete src task operations meaning path slot receipt before call view admitted history current
  service provider ticket after :
  verified complete src task operations = true ->
  In (path, slot) (operation_demands src) ->
  bound_delivery meaning (source_timer src) receipt before call view admitted ->
  operation_observed meaning path receipt call service provider ticket current ->
  C.covers (T.invocation before) ->
  T.run admitted history = Some current ->
  Forall (T.leaves_invocation_live call) history ->
  T.next current (T.Invocation (C.InvocationEvent call (I.StartCall service provider ticket))) = Some after ->
  operation_timer path = source_timer src /\
  (exists row, In row operations /\ covers (demand (TimerOperation path) slot) row = true) /\
  I.selected_provider view service = Some provider /\ I.held (C.model (T.invocation current)) provider.
Proof.
  intros Verified InSource (_ & _ & Notice) _ Cover Run NoAck Move.
  destruct (verified_requires_task_and_each_authored_operation _ _ _ _ Verified) as (_ & _ & _ & All).
  destruct (All _ _ InSource) as (SameRoute & Evidence).
  split; [exact SameRoute|]. split; [exact Evidence|].
  apply notification_receipt_is_exact in Notice.
  destruct (T.accepted_timer_delivery_keeps_exact_pins_until_ack
    _ _ _ _ _ _ _ Cover Notice Run NoAck) as (local & At & _ & Holds).
  destruct (accepted_operation_uses_captured_provider _ _ _ _ _ _ _ _ At Move) as (Selected & Pinned).
  split; [exact Selected|exact (Holds _ Pinned)].
Qed.

Lemma accepted_invocation_retains_capture before event after call view local :
  C.covers before -> C.apply_command before event = Some after ->
  I.invocations (C.model before) call = Some (view, local) ->
  exists retained, I.invocations (C.model after) call = Some (view, retained).
Proof.
  intros Covered Step At.
  apply (C.apply_command_sound _ _ _ Covered) in Step as [Actual _].
  remember (C.model before) as origin in *.
  remember (C.model after) as target in *.
  destruct Actual as [s g Fresh | s g Open | s g Closing Ready NoPins
    | s id request captured Fresh Resolve Available
    | s id captured status action status' Found Alive Local]; try (now exists local).
  - assert (Different : call <> id) by congruence.
    exists local. cbn [I.at_invocation I.invocations]. now rewrite I.update_different.
  - destruct (Nat.eq_dec call id) as [->|Different].
    + rewrite At in Found. injection Found as <- <-.
      exists status'. cbn [I.at_invocation I.invocations]. apply I.update_same.
    + exists local. cbn [I.at_invocation I.invocations]. now rewrite I.update_different.
Qed.

Lemma accepted_word_retains_capture before history after call view local :
  T.run before history = Some after -> C.covers (T.invocation before) ->
  I.invocations (C.model (T.invocation before)) call = Some (view, local) ->
  exists retained, I.invocations (C.model (T.invocation after)) call = Some (view, retained).
Proof.
  revert before local. induction history as [|command rest IH]; intros before local Run Covered At;
    cbn [T.run] in Run.
  - injection Run as <-. now exists local.
  - destruct (T.next before command) as [middle|] eqn:Move; cbn [T.and_then] in Run; [|discriminate].
    pose proof (T.accepted_step_projects_invocation _ _ _ Move) as Projected.
    unfold T.project_state in Projected.
    assert (Middle : exists status, I.invocations (C.model (T.invocation middle)) call = Some (view, status)).
    { destruct (T.project command) as [event|].
      - eapply accepted_invocation_retains_capture; eassumption.
      - injection Projected as Frame. rewrite <- Frame. now exists local. }
    destruct Middle as (status & Current).
    exact (IH middle status Run (T.projected_step_preserves_cover _ _ _ Covered Move) Current).
Qed.

Theorem accepted_timer_cleanup_requires_acknowledgment_of_admitted_call
  meaning path receipt before call view admitted history current leaked after :
  bound_delivery meaning path receipt before call view admitted ->
  C.covers (T.invocation before) ->
  T.run admitted history = Some current ->
  T.next current (T.Release (timer_id receipt) leaked) = Some after ->
  exists status,
    I.invocations (C.model (T.invocation current)) call = Some (view, status) /\
    I.phase status = I.Acknowledged.
Proof.
  intros (_ & _ & Notice) Covered Run Release.
  apply notification_receipt_is_exact in Notice.
  destruct (T.accepted_delivery_captures_actual_invocation _ _ _ _ _ Notice)
    as (row & _ & _ & _ & _ & _ & At & Captured & _).
  destruct (accepted_word_retains_timer _ _ _ _ _ At Run) as (stored & Current & _ & _ & Calls).
  destruct (T.accepted_release_requires_actual_ack _ _ _ _ _ Current Release) as (_ & _ & Acknowledged).
  assert (InTimer : In call (T.calls stored)) by (apply Calls; now left).
  destruct (Acknowledged _ InTimer) as (snapshot & status & Done & Ack).
  pose proof (T.projected_step_preserves_cover _ _ _ Covered Notice) as CoveredAfterAdmission.
  destruct (accepted_word_retains_capture _ _ _ _ _ _ Run CoveredAfterAdmission Captured)
    as (retained & Exact).
  rewrite Done in Exact. injection Exact as <- <-. now exists status.
Qed.
End TimerDecision.

Print Assumptions TimerDecision.coverage_has_exact_authored_timer_role.
Print Assumptions TimerDecision.verified_requires_task_and_each_authored_operation.
Print Assumptions TimerDecision.verified_notification_admits_exact_registered_callback.
Print Assumptions TimerDecision.refused_notification_creates_no_work.
Print Assumptions TimerDecision.canceled_timer_rejects_later_notifications.
Print Assumptions TimerDecision.nonaccepting_owner_rejects_notification.
Print Assumptions TimerDecision.verified_operation_uses_exact_captured_provider.
Print Assumptions TimerDecision.accepted_timer_cleanup_requires_acknowledgment_of_admitted_call.
