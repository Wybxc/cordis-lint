(** Exact chronological checking of a fair joined acknowledgment drain. *)
From Stdlib Require Import List Bool.
Require FairAcknowledgedRetirement JointDirectProjection ReactiveFinalQuiet SweptQuiescentRows
  SweptRetirementDrain DirectTableDomain SweptAcknowledgment SweptRetirementProgress.
Import ListNotations.
Import JointDirectProjection FairAcknowledgedRetirement.

Module DrainCompletion.
Import DirectProjection.
Local Abbreviation Timeline := (@X.State J.CombinedState).

Definition drain_label_ok label :=
  match label with
  | None | Some (D.Ack _ | D.StartupDone _ | D.Clean _ | D.Claim _ _ | D.Undo _ _
        | D.Finish _ | D.Remove _) => true
  | _ => false
  end.
Definition in_drain_profile command :=
  Joined.physical_complete command = false /\ drain_label_ok (Joined.physical_label command) = true.

Definition clean_gate (s : Timeline) command :=
  match Joined.physical_label command with
  | Some (D.Clean generation) => X.active_watch_drained s generation
  | _ => true
  end.
Definition clean_gates s word := forallb (clean_gate s) word.

Lemma label_free_is_in_drain_profile command :
  FairAckDrain.direct_stutter command -> in_drain_profile command.
Proof.
  unfold FairAckDrain.direct_stutter, direct_label, in_drain_profile, Joined.physical_label.
  intro Stutter. split.
  - destruct command; reflexivity || discriminate.
  - destruct (J.plain_command command); reflexivity || discriminate.
Qed.

Lemma scheduled_job_is_in_drain_profile {Outcome} startup
    (report : nat -> D.State -> nat -> nat -> option Outcome) receipts tick before work after :
  FairAckDrain.candidate startup report receipts tick before work after ->
  Forall in_drain_profile (FairAckDrain.commands_of_job work).
Proof.
  intros (middle & _ & Stutter & Run & Shape & Step).
  unfold FairAckDrain.commands_of_job. apply Forall_app. split.
  - eapply Forall_impl; [exact label_free_is_in_drain_profile|exact Stutter].
  - constructor; [|constructor]. unfold in_drain_profile.
    destruct Shape as [(id & ->) | (generation & episode & _ & _ & Action)]; [now split|].
    now destruct Action; split.
Qed.

Lemma schedule_word_is_in_drain_profile {Outcome} startup
    (report : nat -> D.State -> nat -> nat -> option Outcome) receipts states events :
  (forall tick,
    FairAckDrain.transition startup report receipts (FairAckDrain.observed states tick)
      (events tick) (FairAckDrain.observed states (S tick))) ->
  forall tick, Forall in_drain_profile (FairAckDrain.emitted events tick).
Proof.
  intro Actual. induction tick as [|tick IH]; [constructor|].
  pose proof (Actual tick) as [_ Accepted]. cbn [FairAckDrain.emitted].
  apply Forall_app. split; [exact IH|].
  destruct (events tick) as [work|]; [eapply scheduled_job_is_in_drain_profile; exact Accepted|constructor].
Qed.

Lemma drain_profile_no_cut_or_data (model : @X.Adapter J.CombinedState J.Command) (state : Timeline) label :
  drain_label_ok label = true ->
  X.is_data_label label = false /\
  X.after_idle_event (X.physical_state model (X.base state)) label = X.Idle.
Proof.
  intros Allowed. destruct label as [d|]; [|now split].
  destruct d; try discriminate; now split.
Qed.

Lemma idle_drain_step_obeys_exact_clean_gate (s : Timeline) command after :
  X.frame s = X.Idle -> in_drain_profile command ->
  J.next (X.base s) command = Some after ->
  X.next Joined.adapter s (X.Lifecycle command) =
    if clean_gate s command then Some (X.with_base s after X.Idle) else None.
Proof.
  intros Idle [NotComplete Allowed] Accepted.
  unfold X.next. rewrite Idle.
  change (X.physical_label Joined.adapter command) with (Joined.physical_label command).
  unfold clean_gate.
  assert (Guard : X.physical_guard Joined.adapter s command (Joined.physical_label command) =
    match Joined.physical_label command with Some (D.Clean generation) => X.active_watch_drained s generation
      | _ => true end).
  { unfold X.physical_guard.
    change (X.physical_complete Joined.adapter command) with (Joined.physical_complete command).
    rewrite NotComplete. destruct (Joined.physical_label command) as [d|]; [|reflexivity].
    destruct d; reflexivity || discriminate. }
  assert (NoCut : X.after_idle_event (X.physical_state Joined.adapter (X.base s))
    (Joined.physical_label command) = X.Idle).
  { exact (proj2 (drain_profile_no_cut_or_data Joined.adapter s _ Allowed)). }
  destruct (Joined.physical_label command) as [d|] eqn:Label.
  - destruct d; try discriminate; rewrite Guard;
    change (X.physical_step Joined.adapter (X.base s) command) with (J.next (X.base s) command);
    rewrite Accepted; cbn [D.then_check];
    try rewrite NoCut; try reflexivity.
  - rewrite Guard.
    change (X.physical_step Joined.adapter (X.base s) command) with (J.next (X.base s) command).
    rewrite Accepted. reflexivity.
Qed.

Lemma clean_gate_keeps_managed_ledger s joint frame command :
  clean_gate (X.with_base s joint frame) command = clean_gate s command.
Proof. unfold clean_gate. destruct (Joined.physical_label command) as [d|]; [destruct d|]; reflexivity. Qed.

Lemma clean_gates_keep_managed_ledger s joint frame word :
  clean_gates (X.with_base s joint frame) word = clean_gates s word.
Proof.
  unfold clean_gates. induction word as [|command rest IH]; [reflexivity|].
  cbn [forallb]. now rewrite (clean_gate_keeps_managed_ledger s joint frame command), IH.
Qed.

Theorem chronological_drain_word_obeys_exact_clean_gates (s : Timeline) word after :
  X.frame s = X.Idle -> Forall in_drain_profile word ->
  FairAckDrain.run_joint (X.base s) word = Some after ->
  X.run Joined.adapter s (map X.Lifecycle word) =
    if clean_gates s word then Some (X.with_base s after X.Idle) else None.
Proof.
  intros Idle Profile. revert s Idle.
  induction Profile as [|command rest Allowed Tail IH]; intros s Idle Run.
  - cbn [FairAckDrain.run_joint] in Run. injection Run as <-.
    cbn [clean_gates forallb map X.run]. destruct s; cbn [X.frame] in Idle. now subst.
  - cbn [FairAckDrain.run_joint] in Run.
    destruct (J.next (X.base s) command) as [middle|] eqn:Step; [|discriminate].
    cbn [D.then_check] in Run.
    cbn [map X.run clean_gates forallb].
    rewrite (idle_drain_step_obeys_exact_clean_gate s command middle Idle Allowed Step).
    destruct (clean_gate s command) eqn:Guard; [|reflexivity].
    change (X.run Joined.adapter (X.with_base s middle X.Idle) (map X.Lifecycle rest) =
      if clean_gates s rest then Some (X.with_base s after X.Idle) else None).
    rewrite (IH (X.with_base s middle X.Idle) eq_refl Run).
    rewrite clean_gates_keep_managed_ledger. reflexivity.
Qed.

Definition joint_endpoint s :=
  D.active_batch (D.routing_state (J.direct s)) = None /\
  D.pending_routes (D.routing_state (J.direct s)) = [] /\
  D.calls (J.direct s) = [] /\
  ReactiveFinalQuiet.FinalQuiet.complete_base (J.direct s) = true /\
  (exists order, J.R.fixed_catalog_order (D.declarations (J.direct s)) = Some order) /\
  forallb (fun row => J.startup_settled (snd row)) (J.startup_ledger s) = true.

Theorem checked_joint_complete_iff s :
  J.next s J.JointComplete = Some s <-> joint_endpoint s.
Proof.
  split.
  - intro Accepted. apply J.accepted_startup_projection in Accepted as (Base & actions & Plan & _).
    cbn [J.lifecycle_projection J.plain_command] in Base.
    pose proof (J.joint_complete_has_no_open_route_or_outer_call _ _ Base)
      as (Batch & Routes & Calls & _).
    pose proof (J.lifecycle_complete_checks_exact_direct_quiet _ _ Base) as Quiet.
    pose proof (J.lifecycle_complete_has_fixed_catalog_order _ _ Base) as Ranked.
    cbn [J.startup_plan] in Plan. apply D.guarded_accept in Plan as [Startup _].
    exact (conj Batch (conj Routes (conj Calls (conj Quiet (conj Ranked Startup))))).
  - intros (Batch & Routes & Calls & Quiet & (order & Ranked) & Startup).
    assert (Routing : D.next (J.direct s) D.RoutingComplete = Some (J.direct s)).
    { cbn [D.next D.ordinary_next]. unfold D.routing_complete. now rewrite Batch, Routes. }
    unfold J.next. cbn [J.lifecycle_projection J.plain_command J.next_lifecycle].
    unfold J.complete.
    change (D.next (J.base (J.lifecycle s)) D.RoutingComplete) with
      (D.next (J.direct s) D.RoutingComplete).
    rewrite Routing. cbn [D.then_check]. rewrite Calls.
    change (JointLifecycle.Quiet.complete_base (J.direct s)) with (ReactiveFinalQuiet.FinalQuiet.complete_base (J.direct s)).
    rewrite Quiet. unfold J.ranked_catalog. rewrite Ranked.
    change (J.startup_plan s J.JointComplete) with
      (D.guarded (forallb (fun row => J.startup_settled (snd row)) (J.startup_ledger s)) (J.quiet_plan s [])).
    rewrite Startup. now destruct s as [[base inv resources links] ledger tokens ordered grants observations realms].
Qed.

Theorem checked_chronological_complete_iff (s : Timeline) :
  X.next Joined.adapter s (X.Lifecycle J.JointComplete) = Some s <->
  X.frame s = X.Idle /\ X.M.complete (X.managed s) = true /\ joint_endpoint (X.base s).
Proof.
  split.
  - intro Accepted.
    destruct (X.accepted_full_physical_completion _ _ _ _ Accepted eq_refl eq_refl) as (Idle & Managed & Physical).
    split; [exact Idle|]. split; [exact Managed|].
    now apply checked_joint_complete_iff.
  - intros (Idle & Managed & Endpoint). apply checked_joint_complete_iff in Endpoint.
    unfold X.next. rewrite Idle. unfold X.physical_guard. cbn [Joined.adapter Joined.physical_label
      Joined.physical_complete J.plain_command X.physical_label X.physical_complete X.is_data_label].
    rewrite Managed. cbn [andb orb negb].
    change (X.physical_step Joined.adapter (X.base s) J.JointComplete) with (J.next (X.base s) J.JointComplete).
    rewrite Endpoint. destruct s. cbn [X.frame] in Idle. now subst.
Qed.

Definition residual_endpoint (s : Timeline) :=
  D.pending_routes (D.routing_state (J.direct (X.base s))) = [] /\
  SweptQuiescentRows.QuiescentRows.continuing_episode_ready (J.direct (X.base s)) /\
  SweptQuiescentRows.QuiescentRows.dormant_row_ready (J.direct (X.base s)) /\
  (exists order, J.R.fixed_catalog_order (D.declarations (J.direct (X.base s))) = Some order) /\
  forallb (fun row => J.startup_settled (snd row)) (J.startup_ledger (X.base s)) = true /\
  X.M.complete (X.managed s) = true.

Theorem swept_chronological_drain_leaves_exact_residual_completion history (s : Timeline) :
  D.run_checked D.initial history = Some (J.direct (X.base s)) ->
  SweptRetirementDrain.SweptDrain.boundary (J.direct (X.base s)) ->
  SweptRetirementDrain.SweptDrain.no_retiring_episode (J.direct (X.base s)) ->
  D.calls (J.direct (X.base s)) = [] ->
  X.frame s = X.Idle ->
  (X.next Joined.adapter s (X.Lifecycle J.JointComplete) = Some s <-> residual_endpoint s).
Proof.
  intros Reach Boundary Drained Calls Idle.
  pose proof (SweptQuiescentRows.QuiescentRows.actual_swept_drained_completion_iff_remaining_rows
    history _ Reach Boundary Drained) as Rows.
  rewrite checked_chronological_complete_iff. unfold residual_endpoint, joint_endpoint.
  pose proof (proj2 (proj2 Boundary)) as Batch.
  change (D.active_batch (D.routing_state (J.direct (X.base s))) = None) in Batch.
  rewrite Rows, Idle, Batch, Calls. tauto.
Qed.

(** A checked fair drain lifts to the chronological runner exactly when all
    its Clean commands satisfy the unchanged managed ledger. The chosen
    terminal state can still owe independent strict completion checks. *)
Theorem fair_checked_drain_lifts_with_managed_clean_gates {Outcome}
    startup_present (cleanup_report : nat -> D.State -> nat -> nat -> option Outcome)
    receipts_present events history (initial : Timeline) states :
  states 0 = X.base initial ->
  X.frame initial = X.Idle ->
  (forall tick, FairAckDrain.transition startup_present cleanup_report receipts_present
      (FairAckDrain.observed states tick) (events tick) (FairAckDrain.observed states (S tick))) ->
  (forall tick before generation,
     startup_present tick before generation -> startup_present (S tick) before generation) ->
  (forall tick before generation token outcome,
     cleanup_report tick before generation token = Some outcome ->
     cleanup_report (S tick) before generation token = Some outcome) ->
  (forall tick before receipts,
     receipts_present tick before receipts -> receipts_present (S tick) before receipts) ->
  D.run_checked D.initial history = Some (FairAckDrain.state_digest states 0) ->
  SweptRetirementDrain.SweptDrain.boundary (FairAckDrain.state_digest states 0) ->
  FairAckDrain.host_eventually_ready startup_present cleanup_report receipts_present states events ->
  FairAckDrain.weakly_fair startup_present cleanup_report receipts_present states events ->
  exists since, let word := FairAckDrain.emitted events since in
    let drained := X.with_base initial (states since) X.Idle in
    (forall later, since <= later -> FairAckDrain.finished (FairAckDrain.observed states later)) /\
    length (FairAckDrain.physical_receipts events since) + FairAckDrain.rank (FairAckDrain.observed states since) <=
      FairAckDrain.rank (FairAckDrain.observed states 0) /\
    X.run Joined.adapter initial (map X.Lifecycle word) =
      (if clean_gates initial word then Some drained else None) /\
    (X.next Joined.adapter drained (X.Lifecycle J.JointComplete) = Some drained <->
      residual_endpoint drained).
Proof.
  intros Start Idle Actual Startup Cleanup Receipts Reach Swept Hosts Fair.
  destruct (FairAckDrain.fair_checked_ack_and_retirement_eventually_drain
    startup_present cleanup_report receipts_present states events Actual Startup Cleanup
    Receipts history Reach Swept Hosts Fair) as (since & Done & Run & Physical & Debit).
  exists since. cbn zeta. split; [exact Done|]. split; [exact Debit|]. split.
  - apply chronological_drain_word_obeys_exact_clean_gates; [exact Idle| |now rewrite <- Start].
    eapply schedule_word_is_in_drain_profile. exact Actual.
  - eapply swept_chronological_drain_leaves_exact_residual_completion.
    + exact Physical.
    + destruct (FairAckDrain.actual_schedule_projects_prefix
        startup_present cleanup_report receipts_present states events Actual history Reach Swept since)
        as (_ & _ & Boundary).
      exact Boundary.
    + exact (proj2 (Done since (le_n since))).
    + exact (proj1 (Done since (le_n since))).
    + reflexivity.
Qed.

(* Two real installation prefixes distinguish completion from retirement emptiness. *)
Definition root_word requirements :=
  [J.Declare 0 (D.declaration 0 requirements [] []) []; J.Lifecycle (D.Root 0 0 0)].
Definition run_root requirements := FairAckDrain.run_joint J.initial (root_word requirements).

Example locally_drained_root_still_owes_startup :
  exists reached,
    run_root [] = Some reached /\
    D.calls (J.direct reached) = [] /\ D.episodes (J.direct reached) = [] /\
    J.next reached J.JointComplete = None.
Proof. vm_compute. eexists. repeat split; reflexivity. Qed.

Example unresolved_required_root_can_complete :
  exists reached, run_root [D.dependency 1 false false] = Some reached /\
    D.calls (J.direct reached) = [] /\ D.episodes (J.direct reached) = [] /\
    J.next reached J.JointComplete = Some reached.
Proof. vm_compute. eexists. repeat split; reflexivity. Qed.

End DrainCompletion.

Print Assumptions DrainCompletion.chronological_drain_word_obeys_exact_clean_gates.
Print Assumptions DrainCompletion.checked_joint_complete_iff.
Print Assumptions DrainCompletion.checked_chronological_complete_iff.
Print Assumptions DrainCompletion.locally_drained_root_still_owes_startup.
Print Assumptions DrainCompletion.unresolved_required_root_can_complete.
Print Assumptions DrainCompletion.swept_chronological_drain_leaves_exact_residual_completion.
Print Assumptions DrainCompletion.fair_checked_drain_lifts_with_managed_clean_gates.
