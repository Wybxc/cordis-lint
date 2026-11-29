(** A checked guarded-drain schedule can obtain fairness from a local
    dispatch rule. Local blockers identify the object whose receipt is
    due, and the actual checker validates each managed discharge. *)
From Stdlib Require Import List Bool PeanoNat Arith.Wf_nat Lia.
Require JointDirectProjection GuardedDrainProgress FairAcknowledgedRetirement
  FairDrainCompletion SweptRetirementDrain SweptRetirementProgress
  ConditionalSchedulerProgress ManagedCleanupEndpoint ManagedCleanupBudget
  StartupLifetime InvocationLifetime.
Import ListNotations.
Import JointDirectProjection.DirectProjection GuardedDrainProgress FairAcknowledgedRetirement
  FairDrainCompletion SweptRetirementDrain SweptRetirementProgress ConditionalSchedulerProgress.

Module LocalDischarge.
Module M := X.M.
Module S := StartupLifetime.Startup.
Module I := InvocationLifetime.Invocation.
Module E := ManagedCleanupEndpoint.CleanupEndpoint.
Module B := ManagedCleanupBudget.ManagedCleanup.
Local Abbreviation Timeline := (@X.State J.CombinedState).
Local Abbreviation Event := (@X.Command J.Command).
Local Abbreviation direct s := (J.direct (X.base s)).

Definition draft_at (s : Timeline) id slot w a :=
  D.get (X.managed s) id = Some w /\ D.get (M.drafts w) slot = Some a.

Definition outcome_event acquired := if acquired : bool then M.Acquired else M.Refused.
Definition released_event leaked := if leaked : bool then M.Leaked else M.Released.

Definition unfenced_discharge event :=
  match event with
  | M.Lease _ M.Start | M.Lease _ M.Prepared | M.Show _ | M.Call _ => false
  | _ => true
  end.

Lemma exact_idle_draft_discharge s id slot w a event updated :
  X.frame s = X.Idle -> draft_at s id slot w a ->
  unfenced_discharge event = true -> M.draft_step w slot a event = Some updated ->
  E.ready_idle_cleanup (M.DraftEventAt id slot event) /\
  X.next Joined.adapter s (X.Reactive (M.DraftEventAt id slot event)) =
    Some (X.with_managed s (D.put (X.managed s) id updated) X.Idle).
Proof.
  intros Idle [Watch Draft] Allowed Managed.
  assert (Step : X.next Joined.adapter s (X.Reactive (M.DraftEventAt id slot event)) =
    Some (X.with_managed s (D.put (X.managed s) id updated) X.Idle)).
  { assert (M.next (X.managed s) (M.DraftEventAt id slot event) =
        Some (D.put (X.managed s) id updated)) as ManagedStep.
    { cbn [M.next]. unfold M.modify. rewrite Watch. cbn [D.then_check].
      rewrite Draft. cbn [D.then_check]. now rewrite Managed. }
    assert (X.reactive_guard Joined.adapter s (M.DraftEventAt id slot event) = true) as Guard.
    { destruct event; try discriminate; try reflexivity. now destruct event. }
    unfold X.next. rewrite Idle, Guard, ManagedStep. reflexivity. }
  split; [|exact Step].
  cbn [E.ready_idle_cleanup B.cleanup_event].
  destruct event as [ordinal event|success|rev| |call|call|]; try discriminate; try reflexivity.
  now destruct event.
Qed.

Lemma idle_discharge_can_step s id slot w a event :
  X.frame s = X.Idle -> draft_at s id slot w a ->
  unfenced_discharge event = true ->
  (exists updated, M.draft_step w slot a event = Some updated) ->
  exists after, X.next Joined.adapter s (X.Reactive (M.DraftEventAt id slot event)) = Some after.
Proof.
  intros Idle At Allowed [updated Accepted].
  eexists. exact (proj2 (exact_idle_draft_discharge s id slot w a event updated Idle At Allowed Accepted)).
Qed.

Ltac exact_idle_case Idle At :=
  match goal with
  | |- exists after, X.next Joined.adapter ?s (X.Reactive (M.DraftEventAt ?id ?slot ?event)) = Some after =>
      eapply (idle_discharge_can_step s id slot _ _ event Idle At eq_refl)
  end.

Lemma managed_acquire_outcome_checked s id slot w a lease ordinal acquired :
  X.frame s = X.Idle -> draft_at s id slot w a ->
  M.phase a = M.Running -> M.lease a = Some lease ->
  S.settling lease ->
  nth_error (S.tickets lease) ordinal = Some (S.ResourceTicket I.Awaiting) ->
  exists after,
    X.next Joined.adapter s
      (X.Reactive (M.DraftEventAt id slot (M.Lease ordinal (outcome_event acquired)))) = Some after.
Proof.
  intros Idle At Phase Lease Settling Ticket.
  destruct acquired; cbn [outcome_event].
  all: assert (Running : M.phase_is a M.Running = true) by (now apply M.phase_is_exact).
  all: exact_idle_case Idle At.
  all: cbn [M.draft_step]; unfold M.lease_step; cbn [M.lease_allowed]; rewrite Running, Lease;
    cbn [D.then_check]; unfold M.update_lease; cbn [M.lease_action].
  - rewrite (S.local_next_complete _ _ _ (S.acquired lease ordinal Settling Ticket)). eexists; reflexivity.
  - rewrite (S.local_next_complete _ _ _ (S.refused lease ordinal Settling Ticket)). eexists; reflexivity.
Qed.

Lemma managed_release_outcome_checked s id slot w a lease ordinal leaked :
  X.frame s = X.Idle -> draft_at s id slot w a ->
  M.phase a = M.Retired -> M.idle a = true -> M.lease a = Some lease ->
  S.phase lease = S.Closing ->
  nth_error (S.tickets lease) ordinal = Some (S.ResourceTicket I.Releasing) ->
  exists after,
    X.next Joined.adapter s
      (X.Reactive (M.DraftEventAt id slot (M.Lease ordinal (released_event leaked)))) = Some after.
Proof.
  intros Idle At Phase NoCalls Lease Closing Ticket.
  destruct leaked; cbn [released_event].
  all: assert (Retired : M.phase_is a M.Retired = true) by (now apply M.phase_is_exact).
  all: exact_idle_case Idle At.
  all: cbn [M.draft_step]; unfold M.lease_step; cbn [M.lease_allowed]; rewrite Retired, NoCalls, Lease;
    cbn [D.then_check]; unfold M.update_lease; cbn [M.lease_action].
  - rewrite (S.local_next_complete _ _ _ (S.complete_cleanup lease ordinal true Closing Ticket)). eexists; reflexivity.
  - rewrite (S.local_next_complete _ _ _ (S.complete_cleanup lease ordinal false Closing Ticket)). eexists; reflexivity.
Qed.

Lemma managed_last_claim_checked s id slot w a lease ordinal entry :
  X.frame s = X.Idle -> draft_at s id slot w a ->
  M.phase a = M.Retired -> M.idle a = true -> M.lease a = Some lease ->
  S.phase lease = S.Closing ->
  nth_error (S.tickets lease) ordinal = Some entry -> S.claimable entry ->
  Forall S.terminal (skipn (S ordinal) (S.tickets lease)) ->
  exists after, X.next Joined.adapter s
    (X.Reactive (M.DraftEventAt id slot (M.Lease ordinal M.Claim))) = Some after.
Proof.
  intros Idle At Phase NoCalls Lease Closing Ticket Claimable Tail.
  assert (Retired : M.phase_is a M.Retired = true) by (now apply M.phase_is_exact).
  exact_idle_case Idle At.
  cbn [M.draft_step]. unfold M.lease_step. cbn [M.lease_allowed].
  rewrite Retired, NoCalls, Lease. cbn [D.then_check]. unfold M.update_lease. cbn [M.lease_action].
  rewrite (S.local_next_complete _ _ _ (S.claim lease ordinal entry Closing Ticket Claimable Tail)).
  eexists; reflexivity.
Qed.

Lemma managed_terminal_draft_finishes s id slot w a :
  X.frame s = X.Idle -> draft_at s id slot w a ->
  M.phase a = M.Retired -> M.idle a = true ->
  (forall lease, M.lease a = Some lease ->
    S.phase lease = S.Closing /\ Forall S.terminal (S.tickets lease)) ->
  exists after, X.next Joined.adapter s (X.Reactive (M.DraftEventAt id slot M.Finish)) = Some after.
Proof.
  intros Idle At Phase NoCalls Ready.
  assert (Retired : M.phase_is a M.Retired = true) by (now apply M.phase_is_exact).
  exact_idle_case Idle At.
  cbn [M.draft_step]. rewrite Retired, NoCalls.
  unfold M.when_has_lease. destruct (M.lease a) as [lease|] eqn:AtLease; [|eexists; reflexivity].
  destruct (Ready lease eq_refl) as [Closing Terminal].
  rewrite (S.local_next_complete _ _ _ (S.dispose lease Closing Terminal)). eexists; reflexivity.
Qed.

Lemma managed_terminal_body_checked s id slot w a successful :
  X.frame s = X.Idle -> draft_at s id slot w a -> M.phase a = M.Running ->
  M.lease_settled a = true ->
  (successful = true -> M.current w a = true /\ M.lease_prepared a = true) ->
  exists after, X.next Joined.adapter s
    (X.Reactive (M.DraftEventAt id slot (M.EndAttempt successful))) = Some after.
Proof.
  intros Idle At Phase Settled Returned.
  assert (Running : M.phase_is a M.Running = true) by (now apply M.phase_is_exact).
  exact_idle_case Idle At.
  cbn [M.draft_step]. rewrite Running, Settled. destruct successful.
  - destruct (Returned eq_refl) as [Current Prepared]. rewrite Current, Prepared. eexists; reflexivity.
  - eexists; reflexivity.
Qed.

Lemma managed_held_call_ack_checked s id slot w a call :
  X.frame s = X.Idle -> draft_at s id slot w a ->
  In call (M.calls a) ->
  exists after, X.next Joined.adapter s
    (X.Reactive (M.DraftEventAt id slot (M.Ack call))) = Some after.
Proof.
  intros Idle At Held. exact_idle_case Idle At.
  cbn [M.draft_step]. unfold D.guarded. rewrite (proj2 (D.member_spec _ _) Held). eexists; reflexivity.
Qed.

Lemma managed_closed_draft_retires s id slot w a :
  X.frame s = X.Idle -> draft_at s id slot w a ->
  M.closed w = true ->
  (M.phase a = M.Rejected \/ M.phase a = M.Ready \/ M.phase a = M.Shown) ->
  (forall lease, M.lease a = Some lease -> S.may_close lease) ->
  exists after, X.next Joined.adapter s (X.Reactive (M.DraftEventAt id slot M.Retire)) = Some after.
Proof.
  intros Idle At Closed Phase Leases. exact_idle_case Idle At.
  assert (Stale : M.current w a = false) by (unfold M.current; now rewrite Closed).
  assert (MayRetire : (M.phase_is a M.Rejected ||
    (M.phase_is a M.Ready && negb (M.current w a)) ||
    (M.phase_is a M.Shown && (M.closed w || negb (M.points_to w slot)))) = true).
  { rewrite Stale, Closed. destruct Phase as [One|[One|One]];
      apply M.phase_is_exact in One; rewrite One; cbn [negb orb andb];
      now rewrite ?andb_true_r, ?orb_true_r. }
  cbn [M.draft_step]. rewrite MayRetire. unfold M.when_has_lease.
  destruct (M.lease a) as [lease|] eqn:AtLease; [|eexists; reflexivity].
  rewrite (S.local_next_complete _ _ _ (S.close lease (Leases lease eq_refl))). eexists; reflexivity.
Qed.

Lemma forallb_rejected_item {A} (check : A -> bool) items :
  forallb check items = false -> exists item, In item items /\ check item = false.
Proof.
  induction items as [|item rest IH]; cbn [forallb]; [discriminate|].
  destruct (check item) eqn:Head; cbn [andb].
  - intros [entry [Member Fails]] % IH. exists entry. now split; [right|].
  - intros _. exists item. now split; [left|].
Qed.

Theorem managed_clean_blocker_is_owned (s : Timeline) generation :
  X.active_watch_drained s generation = false ->
  exists id intent watch,
    In (id, intent) (X.intents s) /\ X.owner intent = generation /\
    D.get (X.managed s) id = Some watch /\
    (M.closed watch = false \/
     exists slot draft, In (slot, draft) (M.drafts watch) /\ M.phase draft <> M.Finished).
Proof.
  unfold X.active_watch_drained. intro Rejected.
  destruct (forallb_rejected_item _ _ Rejected) as ([id intent] & Found & False).
  cbn [fst snd] in False.
  destruct (Nat.eqb (X.owner intent) generation) eqn:Owner; [|discriminate].
  destruct (D.get (X.managed s) id) as [watch|] eqn:Watch; [|discriminate].
  apply Nat.eqb_eq in Owner. apply andb_false_iff in False.
  exists id, intent, watch. do 3 (split; [assumption|]).
  destruct False as [Open|Busy]; [now left|right].
  destruct (forallb_rejected_item _ _ Busy) as ([slot draft] & Stored & Test).
  exists slot, draft. split; [exact Stored|].
  intro Finished. cbn in Test.
  pose proof (proj2 (M.phase_is_exact draft M.Finished) Finished) as Pass. congruence.
Qed.

Theorem unfinished_swept_state_has_a_local_cause history s :
  D.run_checked D.initial history = Some (direct s) ->
  SweptDrain.boundary (direct s) ->
  ~ GuardedDrain.finished s ->
  (exists id call, D.get (D.calls (direct s)) id = Some call) \/
  (exists generation episode, RetirementProgress.frontier (direct s) generation episode /\
       D.invocation_held (direct s) generation = false) \/
  X.M.complete (X.managed s) = false.
Proof.
  intros Reach (Fresh & Outside & _) NotFinished.
  destruct (D.calls (direct s)) as [|[id call] tail] eqn:Calls.
  2:{ left. exists id, call. unfold D.get. simpl find. now rewrite Nat.eqb_refl. }
  destruct (SweptDrain.no_retiring_episode_or_present _ _ Reach) as [Quiet|Retired].
  - right. right. destruct (X.M.complete (X.managed s)) eqn:Managed; [|reflexivity].
    exfalso. apply NotFinished. exact (conj (conj Calls Quiet) Managed).
  - right. left.
    destruct (RetirementProgress.swept_prefix_has_structural_retirement_frontier
      _ _ Reach Fresh Outside Retired) as (generation & episode & Front).
    exists generation, episode. split; [exact Front|].
    unfold D.invocation_held. now rewrite Calls.
Qed.

(** External outcomes are receipts for one exact state and command.
    A claim, retirement mark, or final removal is computed internally. *)
Inductive draft_discharge (seen : M.Command -> Prop) (s : Timeline) :
    nat -> nat -> M.DraftEvent -> Prop :=
| acquire_receipt id slot w a lease ordinal acquired :
    draft_at s id slot w a -> M.phase a = M.Running -> M.lease a = Some lease ->
    S.settling lease ->
    nth_error (S.tickets lease) ordinal = Some (S.ResourceTicket I.Awaiting) ->
    seen (M.DraftEventAt id slot (M.Lease ordinal (outcome_event acquired))) ->
    draft_discharge seen s id slot (M.Lease ordinal (outcome_event acquired))
| release_receipt id slot w a lease ordinal leaked :
    draft_at s id slot w a -> M.phase a = M.Retired -> M.idle a = true ->
    M.lease a = Some lease -> S.phase lease = S.Closing ->
    nth_error (S.tickets lease) ordinal = Some (S.ResourceTicket I.Releasing) ->
    seen (M.DraftEventAt id slot (M.Lease ordinal (released_event leaked))) ->
    draft_discharge seen s id slot (M.Lease ordinal (released_event leaked))
| body_receipt id slot w a successful :
    draft_at s id slot w a -> M.phase a = M.Running -> M.lease_settled a = true ->
    (successful = true -> M.current w a = true /\ M.lease_prepared a = true) ->
    seen (M.DraftEventAt id slot (M.EndAttempt successful)) ->
    draft_discharge seen s id slot (M.EndAttempt successful)
| call_receipt id slot w a call :
    draft_at s id slot w a -> In call (M.calls a) ->
    seen (M.DraftEventAt id slot (M.Ack call)) ->
    draft_discharge seen s id slot (M.Ack call)
| claim_last id slot w a lease ordinal entry :
    draft_at s id slot w a -> M.phase a = M.Retired -> M.idle a = true ->
    M.lease a = Some lease -> S.phase lease = S.Closing ->
    nth_error (S.tickets lease) ordinal = Some entry -> S.claimable entry ->
    Forall S.terminal (skipn (S ordinal) (S.tickets lease)) ->
    draft_discharge seen s id slot (M.Lease ordinal M.Claim)
| retire_closed id slot w a :
    draft_at s id slot w a -> M.closed w = true ->
    (M.phase a = M.Rejected \/ M.phase a = M.Ready \/ M.phase a = M.Shown) ->
    (forall lease, M.lease a = Some lease -> S.may_close lease) ->
    draft_discharge seen s id slot M.Retire
| finish_draft id slot w a :
    draft_at s id slot w a -> M.phase a = M.Retired -> M.idle a = true ->
    (forall lease, M.lease a = Some lease ->
      S.phase lease = S.Closing /\ Forall S.terminal (S.tickets lease)) ->
    draft_discharge seen s id slot M.Finish.

Theorem local_draft_discharge_runs_checked_command seen s id slot event :
  X.frame s = X.Idle -> draft_discharge seen s id slot event ->
  unfenced_discharge event = true /\
  exists after, X.next Joined.adapter s (X.Reactive (M.DraftEventAt id slot event)) = Some after.
Proof.
  intros Idle Discharge. destruct Discharge.
  - split; [now destruct acquired|]. eapply managed_acquire_outcome_checked; eassumption.
  - split; [now destruct leaked|]. eapply managed_release_outcome_checked; eassumption.
  - split; [reflexivity|]. eapply managed_terminal_body_checked; eassumption.
  - split; [reflexivity|]. eapply managed_held_call_ack_checked; eassumption.
  - split; [reflexivity|]. eapply managed_last_claim_checked; eassumption.
  - split; [reflexivity|]. eapply managed_closed_draft_retires; eassumption.
  - split; [reflexivity|]. eapply managed_terminal_draft_finishes; eassumption.
Qed.

Section ReadySlots.
Context {Outcome : Type}.
Variable started : nat -> D.State -> nat -> Prop.
Variable cleanup : nat -> D.State -> nat -> nat -> option Outcome.
Variable receipts : nat -> J.CombinedState -> list J.Command -> Prop.

Theorem a_checked_outer_scope_receipt_supplies_ack_readiness tick s id call host middle :
  D.get (D.calls (direct s)) id = Some call ->
  receipts tick (X.base s) host ->
  Forall FairAckDrain.direct_stutter host ->
  FairAckDrain.run_joint (X.base s) host = Some middle ->
  J.scope_closed (J.invocation (J.lifecycle middle)) id = true ->
  GuardedDrain.ready started cleanup receipts tick s.
Proof.
  intros At Receipt Stutter Accepted Closed. left.
  exists host, middle. split; [exact Receipt|]. split; [exact Stutter|].
  split; [exact Accepted|left].
  exists id, call. split; [|exact Closed].
  now rewrite (FairAckDrain.joined_host_word_frames_direct _ _ _ Stutter Accepted).
Qed.

Theorem a_checked_idle_draft_receipt_supplies_managed_readiness tick s id slot event after :
  unfenced_discharge event = true ->
  X.next Joined.adapter s (X.Reactive (M.DraftEventAt id slot event)) = Some after ->
  GuardedDrain.ready started cleanup receipts tick s.
Proof.
  intros Allowed Step. right. exists (M.DraftEventAt id slot event), after.
  split; [|exact Step]. cbn [E.ready_idle_cleanup B.cleanup_event].
  destruct event; try discriminate; try reflexivity. now destruct event.
Qed.
Variable observed_managed : nat -> Timeline -> M.Command -> Prop.

Inductive local_inputs tick (s : Timeline) : Prop :=
| outer_scope_input id call host middle :
    D.get (D.calls (direct s)) id = Some call ->
    receipts tick (X.base s) host -> Forall FairAckDrain.direct_stutter host ->
    FairAckDrain.run_joint (X.base s) host = Some middle ->
    J.scope_closed (J.invocation (J.lifecycle middle)) id = true ->
    local_inputs tick s
| retiring_episode_input generation episode :
    RetirementProgress.frontier (direct s) generation episode ->
    D.invocation_held (direct s) generation = false ->
    (D.startup_pending episode = true ->
      started tick (direct s) generation /\ D.can_finish_startup (direct s) episode = true) ->
    (forall token, D.claimed episode = Some token ->
      exists result, cleanup tick (direct s) generation token = Some result) ->
    (forall command after,
      RetirementProgress.retirement_action (started tick) (cleanup tick) (direct s)
        generation episode command ->
      D.next (direct s) command = Some after ->
      FairAckDrain.retirement_side_ready (X.base s) command /\
      DrainCompletion.clean_gate s (J.Lifecycle command) = true) ->
    local_inputs tick s
| managed_draft_input id slot event :
    draft_discharge (observed_managed tick s) s id slot event ->
    local_inputs tick s.

Theorem local_inputs_supply_exact_guarded_readiness tick s :
  X.frame s = X.Idle -> receipts tick (X.base s) [] ->
  local_inputs tick s ->
  GuardedDrain.ready started cleanup receipts tick s.
Proof.
  intros Idle Empty Inputs. destruct Inputs as
    [id call host middle At Report Word Run Closed |
      generation episode Front Unheld Startup Undo Gate |
      id slot event Draft].
  - eapply a_checked_outer_scope_receipt_supplies_ack_readiness; eassumption.
  - left. exists [], (X.base s).
    split; [exact Empty|]. split; [constructor|]. split; [reflexivity|right].
    exists generation, episode. split; [exact Front|].
    split; [now constructor|exact Gate].
  - destruct (local_draft_discharge_runs_checked_command _ _ _ _ _ Idle Draft)
      as (Allowed & after & Accepted).
    eapply a_checked_idle_draft_receipt_supplies_managed_readiness; eassumption.
Qed.

End ReadySlots.

Section Dispatch.
Context {Outcome : Type}.
Variable started : nat -> D.State -> nat -> Prop.
Variable cleanup : nat -> D.State -> nat -> nat -> option Outcome.
Variable receipts : nat -> J.CombinedState -> list J.Command -> Prop.
Variable states : nat -> Timeline.
Variable jobs : nat -> option GuardedDrain.Job.
Hypothesis Actual : forall tick, GuardedDrain.transition started cleanup receipts
  (GuardedDrain.observed states tick) (jobs tick) (GuardedDrain.observed states (S tick)).

(** This local rule permits any accepted candidate. A poll is only a
    record that dispatch observed no presently enabled job. *)
Definition work_conserving :=
  forall tick, jobs tick = None ->
  forall job after, ~ GuardedDrain.candidate started cleanup receipts tick (states tick) job after.

Lemma reaches_a_poll_within_remaining_rank now :
  exists tick, now <= tick <= now + GuardedDrain.rank (states now) /\ jobs tick = None.
Proof.
  remember (GuardedDrain.rank (states now)) as rank eqn:Balance. revert now Balance.
  induction rank as [rank Less] using lt_wf_ind.
  intros now Balance. destruct (jobs now) as [job|] eqn:Chosen.
  - pose proof (proj2 (Actual now)) as Step. rewrite Chosen in Step.
    cbn [GuardedDrain.observed fst snd] in Step.
    pose proof (GuardedDrain.accepted_candidate_spends_combined_rank
      _ _ _ _ _ _ _ Step) as Drop.
    rewrite <- Balance in Drop.
    destruct (Less _ Drop (S now) eq_refl) as (tick & Window & Poll).
    exists tick. split; [lia|exact Poll].
  - exists now. split; [lia|exact Chosen].
Qed.

Theorem local_dispatch_implies_guarded_weak_fairness :
  work_conserving -> GuardedDrain.weakly_fair started cleanup receipts states jobs.
Proof.
  intros Dispatch now job Offered.
  destruct (reaches_a_poll_within_remaining_rank now) as (tick & Window & Poll).
  exists tick. split; [lia|right].
  intros [after Candidate]. exact (Dispatch tick Poll job after Candidate).
Qed.

Theorem work_conserving_guarded_schedule_settles history :
  X.run Joined.adapter Joined.initial history = Some (states 0) ->
  SweptDrain.boundary (direct (states 0)) ->
  X.frame (states 0) = X.Idle ->
  GuardedDrain.host_eventually_ready started cleanup receipts states jobs ->
  work_conserving ->
  (forall tick s generation, started tick s generation -> started (S tick) s generation) ->
  (forall tick s generation token result,
    cleanup tick s generation token = Some result -> cleanup (S tick) s generation token = Some result) ->
  (forall tick s host, receipts tick s host -> receipts (S tick) s host) ->
  exists since,
    (forall later, since <= later ->
      jobs later = None /\ states later = states since /\ GuardedDrain.finished (states later)) /\
    X.run Joined.adapter Joined.initial (history ++
      map MixedDrainInterleaving.InterleavedDrain.chronological (GuardedDrain.emitted jobs since)) =
        Some (states since) /\
    (X.next Joined.adapter (states since) (X.Lifecycle J.JointComplete) = Some (states since) <->
        DrainCompletion.residual_endpoint (states since)).
Proof.
  intros Prefix Boundary Idle Host Dispatch Startup Cleanup Receipts.
  destruct (GuardedDrain.fair_guarded_schedule_settles started cleanup receipts states jobs Actual
    Startup Cleanup Receipts history Prefix Boundary Idle Host
    (local_dispatch_implies_guarded_weak_fairness Dispatch)) as
    (since & Poll & Replay & _ & _ & Residual).
  exists since. exact (conj Poll (conj Replay Residual)).
Qed.

Variable observed_managed : nat -> Timeline -> M.Command -> Prop.

(** The obligation is due on a persistent poll, for one locally
    identified blocker. Earlier work discharges that poll interval. *)
Definition local_discharge_deadlines :=
  forall now, ~ GuardedDrain.finished (states now) ->
  exists deadline, now <= deadline /\
    ((forall tick, now <= tick < deadline -> jobs tick = None) ->
      X.frame (states now) = X.Idle /\
      local_inputs started cleanup receipts observed_managed deadline (states now)).

Theorem local_discharge_deadlines_supply_host_readiness :
  (forall tick s, receipts tick s []) ->
  local_discharge_deadlines ->
  GuardedDrain.host_eventually_ready started cleanup receipts states jobs.
Proof.
  intros NoReceipts Deadlines now Pending.
  destruct (Deadlines now Pending) as (deadline & Later & Due).
  exists deadline. split; [exact Later|].
  intros Poll. destruct (Due Poll) as [Idle Local].
  eapply local_inputs_supply_exact_guarded_readiness; [exact Idle|apply NoReceipts|exact Local].
Qed.

Corollary local_discharge_schedule_settles history :
  X.run Joined.adapter Joined.initial history = Some (states 0) ->
  SweptDrain.boundary (direct (states 0)) -> X.frame (states 0) = X.Idle ->
  local_discharge_deadlines ->
  work_conserving ->
  (forall tick s, receipts tick s []) ->
  (forall tick s generation, started tick s generation -> started (S tick) s generation) ->
  (forall tick s generation token result,
    cleanup tick s generation token = Some result -> cleanup (S tick) s generation token = Some result) ->
  (forall tick s host, receipts tick s host -> receipts (S tick) s host) ->
  exists since,
    (forall later, since <= later ->
      jobs later = None /\ states later = states since /\ GuardedDrain.finished (states later)) /\
    X.run Joined.adapter Joined.initial (history ++
      map MixedDrainInterleaving.InterleavedDrain.chronological (GuardedDrain.emitted jobs since)) =
        Some (states since) /\
    (X.next Joined.adapter (states since) (X.Lifecycle J.JointComplete) = Some (states since) <->
        DrainCompletion.residual_endpoint (states since)).
Proof.
  intros Prefix Boundary Idle Due Dispatch Empty Startup Cleanup Receipts.
  apply (work_conserving_guarded_schedule_settles history Prefix Boundary Idle).
  - now apply local_discharge_deadlines_supply_host_readiness.
  - exact Dispatch.
  - exact Startup.
  - exact Cleanup.
  - exact Receipts.
Qed.

End Dispatch.
End LocalDischarge.
Print Assumptions LocalDischarge.managed_acquire_outcome_checked.
Print Assumptions LocalDischarge.managed_release_outcome_checked.
Print Assumptions LocalDischarge.managed_last_claim_checked.
Print Assumptions LocalDischarge.managed_terminal_draft_finishes.
Print Assumptions LocalDischarge.managed_clean_blocker_is_owned.
Print Assumptions LocalDischarge.unfinished_swept_state_has_a_local_cause.
Print Assumptions LocalDischarge.a_checked_outer_scope_receipt_supplies_ack_readiness.
Print Assumptions LocalDischarge.a_checked_idle_draft_receipt_supplies_managed_readiness.
Print Assumptions LocalDischarge.local_dispatch_implies_guarded_weak_fairness.
Print Assumptions LocalDischarge.work_conserving_guarded_schedule_settles.
Print Assumptions LocalDischarge.local_draft_discharge_runs_checked_command.
Print Assumptions LocalDischarge.local_inputs_supply_exact_guarded_readiness.
Print Assumptions LocalDischarge.local_discharge_deadlines_supply_host_readiness.
Print Assumptions LocalDischarge.local_discharge_schedule_settles.
