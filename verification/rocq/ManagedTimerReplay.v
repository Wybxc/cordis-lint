(** A host-independent timer handle. Clock scheduling supplies a delivery
    proposal. The lifecycle checker decides whether it can enter. *)

From Stdlib Require Import List Bool PeanoNat Lia.
Require InvocationLifetime InvocationReplay.
Import ListNotations.

Module TimerReplay.
Module I := InvocationLifetime.Invocation.
Module C := InvocationReplay.Checker.

Inductive TimerMode := TimerOnce | TimerPeriodic.
Inductive TimerPhase := Armed | Spent | Canceled | Released | Leaked.

Record Timer := timer {
  owner : nat;
  mode : TimerMode;
  phase : TimerPhase;
  calls : list nat
}.
Record State := state {
  invocation : C.CheckedState;
  timers : nat -> option Timer;
  issued : list nat
}.
Definition initial := state C.start (fun _ => None) [].

Inductive Command :=
| Register (timer owner : nat) (mode : TimerMode)
| Deliver (timer call : nat) (capture : I.Snapshot)
| Cancel (timer : nat)
| Release (timer : nat) (leaked : bool)
| Invocation (command : C.Command).

Definition with_invocation s current := state current (timers s) (issued s).
Definition with_timer s id value := state (invocation s) (I.update (timers s) id (Some value)) (issued s).
Definition with_phase row stage := timer (owner row) (mode row) stage (calls row).

Definition guard {A} (check : bool) (value : A) : option A :=
  if check then Some value else None.
Definition and_then {A B} (input : option A) (f : A -> option B) :=
  match input with Some value => f value | None => None end.

Definition may_register s generation :=
  match I.generation_phase (C.model (invocation s)) generation with
  | I.Unpublished | I.Accepting => true
  | _ => false
  end.

Definition timer_armed row :=
  match phase row with Armed => true | _ => false end.
Definition timer_cancelable row :=
  match phase row with Armed | Spent => true | _ => false end.
Definition terminal row :=
  match phase row with Released | Leaked => true | _ => false end.

Definition call_acknowledged s call :=
  match I.invocations (C.model (invocation s)) call with
  | Some (_, current) => C.matches C.phase_eq_dec (I.phase current) I.Acknowledged
  | None => false
  end.

Definition drained s row := forallb (call_acknowledged s) (calls row).

Definition owner_timers_terminal s generation :=
  forallb (fun id =>
    match timers s id with
    | Some row => negb (Nat.eqb (owner row) generation) || terminal row
    | None => true
    end) (issued s).

Definition captured_owner row view :=
  Nat.eqb (I.owner_generation view) (owner row) &&
  Nat.eqb (I.registry_generation view) (owner row).

Definition deliver_record row call :=
  timer (owner row) (mode row)
    (match mode row with TimerOnce => Spent | TimerPeriodic => Armed end) (call :: calls row).

Definition project command : option C.Command :=
  match command with
  | Deliver _ call view => Some (C.AdmitCaptured call (Some view))
  | Invocation event => Some event
  | _ => None
  end.

Definition project_state s command : option C.CheckedState :=
  match project command with
  | Some event => C.apply_command (invocation s) event
  | None => Some (invocation s)
  end.

Definition local_timer_step s command current :=
  match command with
  | Register id generation mode =>
      match timers s id with
      | None => guard (may_register s generation)
          (state current (I.update (timers s) id (Some (timer generation mode Armed []))) (id :: issued s))
      | Some _ => None
      end
  | Deliver id call view =>
      and_then (timers s id) (fun row =>
        guard (timer_armed row && captured_owner row view && drained s row)
          (with_timer (with_invocation s current) id (deliver_record row call)))
  | Cancel id =>
      and_then (timers s id) (fun row =>
        guard (timer_cancelable row)
          (with_timer (with_invocation s current) id (with_phase row Canceled)))
  | Release id leaked =>
      and_then (timers s id) (fun row =>
        match phase row with
        | Canceled => guard (drained s row)
            (with_timer (with_invocation s current) id (with_phase row (if leaked then Leaked else Released)))
        | _ => None
        end)
  | Invocation (C.Dispose generation _) =>
      guard (owner_timers_terminal s generation) (with_invocation s current)
  | Invocation _ => Some (with_invocation s current)
  end.

Definition next s command :=
  and_then (project_state s command) (local_timer_step s command).

Definition replay_one s command :=
  match next s command with Some after => (true, after) | None => (false, s) end.

Fixpoint run s word :=
  match word with [] => Some s | command::rest =>
    and_then (next s command) (fun middle => run middle rest)
  end.

Fixpoint projected_run (s : C.CheckedState) word :=
  match word with
  | [] => Some s
  | event :: rest => and_then (C.apply_command s event) (fun middle => projected_run middle rest)
  end.
Fixpoint projection word :=
  match word with
  | [] => []
  | cmd :: rest =>
      match project cmd with Some event => event :: projection rest | None => projection rest end
  end.

Lemma checked_guard {A} check (candidate after : A) :
  guard check candidate = Some after -> check = true /\ after = candidate.
Proof. destruct check; [intros [= <-]; auto|discriminate]. Qed.

Lemma local_timer_keeps_projection s command current after :
  local_timer_step s command current = Some after -> invocation after = current.
Proof.
  destruct command as [id generation kind|id call view|id|id leak|event]; cbn [local_timer_step].
  - destruct (timers s id); [discriminate|].
    intros Accepted. apply checked_guard in Accepted as [_ ->]. reflexivity.
  - destruct (timers s id); cbn [and_then]; [|discriminate].
    intros Accepted. apply checked_guard in Accepted as [_ ->]. reflexivity.
  - destruct (timers s id); cbn [and_then]; [|discriminate].
    intros Accepted. apply checked_guard in Accepted as [_ ->]. reflexivity.
  - destruct (timers s id) as [row|]; cbn [and_then]; [|discriminate].
    destruct (phase row); try discriminate.
    intros Accepted. apply checked_guard in Accepted as [_ ->]. reflexivity.
  - destruct event; try (now intros [= <-]).
    intros Accepted. apply checked_guard in Accepted as [_ ->]. reflexivity.
Qed.

Lemma next_checks_local s command after :
  next s command = Some after ->
  local_timer_step s command (invocation after) = Some after.
Proof.
  unfold next. destruct (project_state s command) as [current|];
    cbn [and_then]; [|discriminate]. intros Move.
  now rewrite (local_timer_keeps_projection _ _ _ _ Move).
Qed.

Theorem accepted_step_projects_invocation s command after :
  next s command = Some after -> project_state s command = Some (invocation after).
Proof.
  unfold next. destruct (project_state s command) as [current|];
    cbn [and_then]; [|discriminate]. intros Move.
  now rewrite (local_timer_keeps_projection _ _ _ _ Move).
Qed.

Theorem accepted_word_projects s word after :
  run s word = Some after -> projected_run (invocation s) (projection word) = Some (invocation after).
Proof.
  revert s. induction word as [|command rest IH]; intros s Accepted; cbn [run] in Accepted.
  - now injection Accepted as <-.
  - destruct (next s command) as [mid|] eqn:Move; cbn [and_then] in Accepted; [|discriminate].
    specialize (IH _ Accepted). pose proof (accepted_step_projects_invocation _ _ _ Move) as Real.
    unfold project_state in Real. cbn [projection].
    destruct (project command) as [event|].
    + cbn [projected_run]. now rewrite Real.
    + injection Real as Same. now rewrite Same.
Qed.

Lemma row_at_changed s id value :
  timers (with_timer s id value) id = Some value.
Proof. cbn [with_timer timers]. apply I.update_same. Qed.

Lemma row_at_other s id other value :
  other <> id -> timers (with_timer s id value) other = timers s other.
Proof. cbn [with_timer timers]. apply I.update_different. Qed.

Lemma checked_admit_installs_snapshot s call view current :
  C.apply_command s (C.AdmitCaptured call (Some view)) = Some current ->
  I.invocations (C.model s) call = None /\
  I.invocations (C.model current) call = Some (view, I.running) /\
  forall g, In g (I.pins view) ->
    I.generation_phase (C.model s) g = I.Accepting /\ I.held (C.model current) g.
Proof.
  unfold C.apply_command. cbn [C.next C.command_action C.observed_dispatch].
  rewrite Nat.eqb_refl.
  destruct (I.invocations (C.model s) call); [discriminate|].
  unfold C.when. destruct (C.availableb (C.model s) view) eqn:Available; [|discriminate].
  intros [= <-].
  assert (Installed :
    I.invocations (I.at_invocation (C.model s) call view I.running) call = Some (view, I.running)).
  { cbn [I.at_invocation I.invocations]. apply I.update_same. }
  split; [reflexivity|]. split; [exact Installed|].
  intros g InView. split.
  - exact (proj1 (C.availableb_spec _ _) Available g InView).
  - exists call, view, I.running. split; [exact Installed|].
    split; [discriminate|exact InView].
Qed.

Theorem accepted_delivery_captures_actual_invocation s id call view after :
  next s (Deliver id call view) = Some after ->
  exists row,
    timers s id = Some row /\ timer_armed row = true /\ drained s row = true /\
    I.owner_generation view = owner row /\ I.registry_generation view = owner row /\
    timers after id = Some (deliver_record row call) /\
    I.invocations (C.model (invocation after)) call = Some (view, I.running) /\
    forall g, In g (I.pins view) ->
      I.generation_phase (C.model (invocation s)) g = I.Accepting /\
      I.held (C.model (invocation after)) g.
Proof.
  intro Accepted. pose proof (accepted_step_projects_invocation _ _ _ Accepted) as Projected.
  cbn [project_state project] in Projected.
  destruct (checked_admit_installs_snapshot _ _ _ _ Projected) as (_ & Call & Holds).
  apply next_checks_local in Accepted. cbn [local_timer_step] in Accepted.
  destruct (timers s id) as [row|] eqn:At; cbn [and_then] in Accepted; [|discriminate].
  apply checked_guard in Accepted as [Guards Shape].
  unfold captured_owner in Guards. rewrite !andb_true_iff, !Nat.eqb_eq in Guards.
  destruct Guards as [[Armed [Owner Registry]] Idle].
  exists row. repeat split; try assumption.
  - rewrite Shape. apply row_at_changed.
  - exact (proj1 (Holds _ H)).
  - exact (proj2 (Holds _ H)).
Qed.

Lemma acknowledged_reflects_phase s call :
  call_acknowledged s call = true ->
  exists snapshot local,
    I.invocations (C.model (invocation s)) call = Some (snapshot, local) /\
    I.phase local = I.Acknowledged.
Proof.
  unfold call_acknowledged.
  destruct (I.invocations (C.model (invocation s)) call) as [[snapshot local]|];
    [|discriminate].
  intro Acked. apply C.matches_spec in Acked. now exists snapshot, local.
Qed.

Theorem accepted_release_requires_actual_ack s id leaked after row :
  timers s id = Some row -> next s (Release id leaked) = Some after ->
  phase row = Canceled /\
  timers after id = Some (with_phase row (if leaked then Leaked else Released)) /\
  forall call, In call (calls row) ->
    exists snapshot local,
      I.invocations (C.model (invocation s)) call = Some (snapshot, local) /\
      I.phase local = I.Acknowledged.
Proof.
  intros At Accepted. apply next_checks_local in Accepted. cbn [local_timer_step] in Accepted.
  rewrite At in Accepted. cbn [and_then] in Accepted.
  destruct (phase row) eqn:CanceledBefore; try discriminate.
  apply checked_guard in Accepted as [Drained Shape].
  split; [reflexivity|]. split.
  - rewrite Shape. apply row_at_changed.
  - unfold drained in Drained. intros call Earlier.
    apply acknowledged_reflects_phase, (proj1 (forallb_forall _ _) Drained call Earlier).
Qed.

Theorem cancel_preserves_exact_invocation_state s id after :
  next s (Cancel id) = Some after -> invocation after = invocation s.
Proof.
  intro Accepted. apply accepted_step_projects_invocation in Accepted.
  now injection Accepted as <-.
Qed.

Definition permanently_disarmed s id :=
  exists row, timers s id = Some row /\ timer_armed row = false.

Lemma checked_cancel_disarms s id after :
  next s (Cancel id) = Some after -> permanently_disarmed after id.
Proof.
  intros Accepted. apply next_checks_local in Accepted. cbn [local_timer_step] in Accepted.
  destruct (timers s id) as [row|]; cbn [and_then] in Accepted; [|discriminate].
  apply checked_guard in Accepted as [_ ->].
  exists (with_phase row Canceled). split; [apply row_at_changed|reflexivity].
Qed.

Lemma step_preserves_disarm s command after id :
  permanently_disarmed s id -> next s command = Some after -> permanently_disarmed after id.
Proof.
  intros (old & Old & Closed) Accepted. apply next_checks_local in Accepted.
  destruct command as [target generation kind|target call view|target|target leaked|event];
    cbn [local_timer_step] in Accepted.
  - destruct (timers s target) eqn:At; [discriminate|].
    assert (Different : id <> target) by congruence.
    apply checked_guard in Accepted as [_ ->]. exists old. split; [|exact Closed].
    cbn [timers]. now rewrite I.update_different.
  - destruct (timers s target) as [row|] eqn:At; cbn [and_then] in Accepted; [|discriminate].
    apply checked_guard in Accepted as [Checks ->].
    assert (Different : id <> target).
    { intros ->. rewrite At in Old. injection Old as <-.
      rewrite Closed in Checks. discriminate. }
    exists old. split; [|exact Closed]. now rewrite row_at_other.
  - destruct (timers s target) as [row|]; cbn [and_then] in Accepted; [|discriminate].
    apply checked_guard in Accepted as [_ ->].
    destruct (Nat.eq_dec id target) as [->|Different].
    + exists (with_phase row Canceled). split; [apply row_at_changed|reflexivity].
    + exists old. split; [|exact Closed]. now rewrite row_at_other.
  - destruct (timers s target) as [row|]; cbn [and_then] in Accepted; [|discriminate].
    destruct (phase row); try discriminate. apply checked_guard in Accepted as [_ ->].
    destruct (Nat.eq_dec id target) as [->|Different].
    + exists (with_phase row (if leaked then Leaked else Released)).
      split; [apply row_at_changed|now destruct leaked].
    + exists old. split; [|exact Closed]. now rewrite row_at_other.
  - destruct event; try (injection Accepted as <-; now exists old).
    apply checked_guard in Accepted as [_ ->]. now exists old.
Qed.

Theorem disarmed_timer_refuses_any_later_delivery s id history after call view :
  permanently_disarmed s id -> run s history = Some after -> next after (Deliver id call view) = None.
Proof.
  intros Disarmed Accepted.
  assert (Stayed : permanently_disarmed after id).
  { revert s Disarmed Accepted.
    induction history as [|head rest IH]; intros s Disarmed Accepted; cbn [run] in Accepted.
    - now injection Accepted as <-.
    - destruct (next s head) as [mid|] eqn:Move; cbn [and_then] in Accepted; [|discriminate].
      exact (IH mid (step_preserves_disarm _ _ _ _ Disarmed Move) Accepted). }
  destruct (next after (Deliver id call view)) as [target|] eqn:Move; [|reflexivity].
  destruct Stayed as (old & Old & Closed).
  destruct (accepted_delivery_captures_actual_invocation _ _ _ _ _ Move) as (row & Found & ArmedBefore & _).
  rewrite Old in Found. injection Found as <-. congruence.
Qed.

Corollary canceled_timer_refuses_even_prequeued_delivery s id canceled history after call view :
  next s (Cancel id) = Some canceled -> run canceled history = Some after ->
  next after (Deliver id call view) = None.
Proof.
  intros CancelStep Later. eapply disarmed_timer_refuses_any_later_delivery;
    [exact (checked_cancel_disarms _ _ _ CancelStep)|exact Later].
Qed.

Corollary accepted_timeout_refuses_another_delivery s id call view after row :
  timers s id = Some row -> mode row = TimerOnce ->
  next s (Deliver id call view) = Some after ->
  permanently_disarmed after id.
Proof.
  intros Old Once Accepted.
  destruct (accepted_delivery_captures_actual_invocation _ _ _ _ _ Accepted)
    as (stored & At & _ & _ & _ & _ & NextRow & _).
  rewrite Old in At. injection At as <-.
  exists (deliver_record row call). split; [exact NextRow|].
  unfold deliver_record, timer_armed. cbn [phase]. now rewrite Once.
Qed.

Theorem accepted_owner_dispose_has_no_invocation_holder s generation ready after :
  C.covers (invocation s) -> next s (Invocation (C.Dispose generation ready)) = Some after ->
  ~ I.held (C.model (invocation s)) generation.
Proof.
  intros Covered Accepted.
  apply accepted_step_projects_invocation in Accepted. cbn [project_state project] in Accepted.
  apply (C.apply_command_sound _ _ _ Covered) in Accepted as [Move _].
  inversion Move; assumption.
Qed.

Definition outcome_at s id :=
  match timers s id with
  | Some row => match phase row with Released => Some false | Leaked => Some true | _ => None end
  | None => None
  end.

Definition terminal_credit s id :=
  match outcome_at s id with Some _ => 1 | None => 0 end.
Definition outcome_receipt id command :=
  match command with Release target _ => if Nat.eqb id target then 1 else 0 | _ => 0 end.

Fixpoint outcome_receipts id word :=
  match word with [] => 0 | command :: rest => outcome_receipt id command + outcome_receipts id rest end.

Lemma step_counts_exact_outcome s command after id :
  next s command = Some after ->
  terminal_credit after id = terminal_credit s id + outcome_receipt id command.
Proof.
  intro Accepted. apply next_checks_local in Accepted.
  unfold terminal_credit, outcome_at.
  destruct command as [target generation kind|target call view|target|target leaked|event];
    cbn [local_timer_step outcome_receipt] in *.
  - destruct (timers s target) eqn:At; [discriminate|].
    apply checked_guard in Accepted as [_ ->]. cbn [timers].
    destruct (Nat.eq_dec id target) as [->|Different].
    + rewrite I.update_same, At. reflexivity.
    + rewrite I.update_different by exact Different. now rewrite Nat.add_0_r.
  - destruct (timers s target) as [row|] eqn:At; cbn [and_then] in Accepted; [|discriminate].
    apply checked_guard in Accepted as [Checks ->].
    destruct (Nat.eq_dec id target) as [->|Different].
    + rewrite row_at_changed, At. unfold deliver_record. cbn [phase].
      rewrite !andb_true_iff in Checks. destruct Checks as [[ArmedBefore _] _].
      unfold timer_armed in ArmedBefore. destruct (phase row); try discriminate.
      now destruct (mode row).
    + rewrite row_at_other by exact Different. now rewrite Nat.add_0_r.
  - destruct (timers s target) as [row|] eqn:At; cbn [and_then] in Accepted; [|discriminate].
    apply checked_guard in Accepted as [Cancelable ->].
    destruct (Nat.eq_dec id target) as [->|Different].
    + rewrite row_at_changed, At. unfold timer_cancelable in Cancelable.
      destruct (phase row); try discriminate; reflexivity.
    + rewrite row_at_other by exact Different. now rewrite Nat.add_0_r.
  - destruct (timers s target) as [row|] eqn:At; cbn [and_then] in Accepted; [|discriminate].
    destruct (phase row) eqn:Prior; try discriminate.
    apply checked_guard in Accepted as [_ ->].
    destruct (Nat.eq_dec id target) as [->|Different].
    + rewrite row_at_changed, At, Prior, Nat.eqb_refl. now destruct leaked.
    + rewrite row_at_other, (proj2 (Nat.eqb_neq _ _) Different) by exact Different.
      now rewrite Nat.add_0_r.
  - destruct event; try (injection Accepted as <-; now rewrite Nat.add_0_r).
    apply checked_guard in Accepted as [_ ->]. now rewrite Nat.add_0_r.
Qed.

Lemma word_counts_exact_outcome s word after id :
  run s word = Some after ->
  terminal_credit after id = terminal_credit s id + outcome_receipts id word.
Proof.
  revert s. induction word as [|event rest IH]; intros s Accepted; cbn [run] in Accepted.
  - injection Accepted as <-. cbn [outcome_receipts]. now rewrite Nat.add_0_r.
  - destruct (next s event) as [mid|] eqn:Step; cbn [and_then] in Accepted; [|discriminate].
    pose proof (step_counts_exact_outcome _ _ _ id Step) as First.
    specialize (IH _ Accepted). cbn [outcome_receipts]. lia.
Qed.

Theorem timer_outcome_receipt_is_exact word after id :
  run initial word = Some after ->
  outcome_receipts id word = match outcome_at after id with Some _ => 1 | None => 0 end.
Proof.
  intro Accepted.
  exact (eq_sym (word_counts_exact_outcome _ _ _ id Accepted)).
Qed.

Corollary terminal_timer_has_exactly_one_outcome word after id leaked :
  run initial word = Some after -> outcome_at after id = Some leaked ->
  outcome_receipts id word = 1.
Proof.
  intros Accepted Found. now rewrite (timer_outcome_receipt_is_exact _ _ _ Accepted), Found.
Qed.

Lemma invocation_command_keeps_live_capture current event after call view local :
  C.covers current -> C.apply_command current event = Some after ->
  I.invocations (C.model current) call = Some (view, local) -> I.live local ->
  event <> C.InvocationEvent call I.Acknowledge ->
  exists retained, I.invocations (C.model after) call = Some (view, retained) /\ I.live retained.
Proof.
  intros Cover Step Found Live Other.
  apply (C.apply_command_sound _ _ _ Cover) in Step as [Real _].
  assert (NotAck : C.command_action event <> I.Perform call I.Acknowledge).
  { destruct event; cbn [C.command_action]; try discriminate. congruence. }
  remember (C.model current) as origin in *.
  remember (C.model after) as target in *.
  destruct Real as [s g Fresh| s g Open | s g Closing Ready NoPins
    |s id request captured Fresh Resolve Available|s id captured status action status' At Alive Local];
    try (now exists local).
  - assert (Different : call <> id) by congruence.
    exists local. split; [|exact Live]. cbn [I.at_invocation I.invocations].
    now rewrite I.update_different.
  - destruct (Nat.eq_dec call id) as [->|Different].
    + rewrite At in Found. injection Found as <- <-. exists status'.
      split; [cbn [I.at_invocation I.invocations]; apply I.update_same|].
      unfold I.live in *. intro Ended. apply NotAck.
      f_equal. eapply I.only_ack_ends_holdership; try eassumption. now intros H.
    + exists local. split; [|exact Live]. cbn [I.at_invocation I.invocations].
      now rewrite I.update_different.
Qed.

Lemma projected_step_preserves_cover s command after :
  C.covers (invocation s) -> next s command = Some after -> C.covers (invocation after).
Proof.
  intros Cover Accepted. apply accepted_step_projects_invocation in Accepted.
  unfold project_state in Accepted. destruct (project command) as [event|].
  - exact (proj2 (C.apply_command_sound _ _ _ Cover Accepted)).
  - now injection Accepted as <-.
Qed.

Definition leaves_invocation_live call command :=
  project command <> Some (C.InvocationEvent call I.Acknowledge).

Lemma projected_word_keeps_live_capture s word after call view local :
  run s word = Some after -> C.covers (invocation s) ->
  I.invocations (C.model (invocation s)) call = Some (view, local) -> I.live local ->
  Forall (leaves_invocation_live call) word ->
  exists retained, I.invocations (C.model (invocation after)) call = Some (view, retained) /\
    I.live retained.
Proof.
  revert s local. induction word as [|head rest IH]; intros s local Accepted Covered At Live Keep;
    cbn [run] in Accepted.
  - injection Accepted as <-. now exists local.
  - destruct (next s head) as [mid|] eqn:Move; cbn [and_then] in Accepted; [|discriminate].
    inversion Keep as [|? ? Head Rest]; subst.
    pose proof (accepted_step_projects_invocation _ _ _ Move) as Projected.
    unfold project_state in Projected.
    assert (Middle : exists status, I.invocations (C.model (invocation mid)) call =
      Some (view, status) /\ I.live status).
    { destruct (project head) as [event|] eqn:Event.
      - eapply invocation_command_keeps_live_capture; try eassumption.
        intro Ack; subst. now apply Head.
      - injection Projected as Frame. rewrite <- Frame. now exists local. }
    destruct Middle as (status & Current & Active).
    exact (IH mid status Accepted (projected_step_preserves_cover _ _ _ Covered Move) Current Active Rest).
Qed.

Theorem accepted_timer_delivery_keeps_exact_pins_until_ack s timer_id call view admitted word after :
  C.covers (invocation s) ->
  next s (Deliver timer_id call view) = Some admitted ->
  run admitted word = Some after ->
  Forall (leaves_invocation_live call) word ->
  exists retained,
    I.invocations (C.model (invocation after)) call = Some (view, retained) /\
    I.live retained /\
    forall generation, In generation (I.pins view) -> I.held (C.model (invocation after)) generation.
Proof.
  intros Cover Accepted Run NoAck.
  destruct (accepted_delivery_captures_actual_invocation _ _ _ _ _ Accepted)
    as (row & _ & _ & _ & _ & _ & _ & At & _).
  assert (Covered : C.covers (invocation admitted))
    by exact (projected_step_preserves_cover _ _ _ Cover Accepted).
  destruct (projected_word_keeps_live_capture _ _ _ _ _ _ Run Covered At
    ltac:(unfold I.live; discriminate) NoAck) as (retained & Current & Live).
  exists retained. split; [exact Current|]. split; [exact Live|].
  intros generation Pinned. exists call, view, retained. tauto.
Qed.
End TimerReplay.

Print Assumptions TimerReplay.accepted_word_projects.
Print Assumptions TimerReplay.accepted_delivery_captures_actual_invocation.
Print Assumptions TimerReplay.accepted_release_requires_actual_ack.
Print Assumptions TimerReplay.cancel_preserves_exact_invocation_state.
Print Assumptions TimerReplay.canceled_timer_refuses_even_prequeued_delivery.
Print Assumptions TimerReplay.accepted_timeout_refuses_another_delivery.
Print Assumptions TimerReplay.accepted_owner_dispose_has_no_invocation_holder.

Print Assumptions TimerReplay.timer_outcome_receipt_is_exact.
Print Assumptions TimerReplay.terminal_timer_has_exactly_one_outcome.
Print Assumptions TimerReplay.accepted_timer_delivery_keeps_exact_pins_until_ack.
