(** Fair drain on the chronological checker. A physical batch executes
    a finite host word before one acknowledgment or retirement step.
    Managed settlement can change the guard for a later physical Clean. *)
From Stdlib Require Import List Bool PeanoNat Lia.
Require ConditionalSchedulerProgress JointDirectProjection FairAcknowledgedRetirement
  FairDrainCompletion MixedDrainProgress MixedDrainInterleaving SweptAcknowledgment
  SweptRetirementDrain SweptRetirementProgress RankedComputationProgress ReactiveCutAutomatic
  ManagedCleanupBudget ManagedCleanupEndpoint.
Import ListNotations.
Import ConditionalSchedulerProgress JointDirectProjection.DirectProjection FairAcknowledgedRetirement FairDrainCompletion
  MixedDrainProgress MixedDrainInterleaving SweptAcknowledgment SweptRetirementDrain
  SweptRetirementProgress.

Module GuardedDrain.
Local Abbreviation Timeline := (@X.State J.CombinedState).
Local Abbreviation Event := (@X.Command J.Command).

Inductive Job :=
| Physical (job : FairAckDrain.Job)
| Settle (command : X.M.Command).

Definition word (job : Job) : list InterleavedDrain.Receipt :=
  match job with
  | Physical move => map InterleavedDrain.physical (FairAckDrain.commands_of_job move)
  | Settle command => [InterleavedDrain.managed command]
  end.

Section Drain.
Context {Outcome : Type}.
Variable started : nat -> D.State -> nat -> Prop.
Variable cleanup : nat -> D.State -> nat -> nat -> option Outcome.
Variable receipts : nat -> J.CombinedState -> list J.Command -> Prop.
Local Abbreviation eligible := ManagedCleanupEndpoint.CleanupEndpoint.ready_idle_cleanup.
Local Abbreviation managed_rank := ManagedCleanupBudget.ManagedCleanup.managed_remaining.

Definition candidate tick (before : Timeline) job after :=
  X.frame before = X.Idle /\
  (match job with
   | Physical move =>
       MixedDrain.physical_job_profile started cleanup receipts tick before (Some move)
   | Settle action => eligible action
   end) /\
  X.run Joined.adapter before (map InterleavedDrain.chronological (word job)) = Some after.

Definition rank (s : Timeline) :=
  SweepAck.mixed_potential (J.direct (X.base s)) + managed_rank (X.managed s).

Definition finished (s : Timeline) :=
  FairAckDrain.finished (0, X.base s) /\ X.M.complete (X.managed s) = true.

Lemma candidate_physical_projects tick before move after :
  candidate tick before (Physical move) after ->
  FairAckDrain.candidate started cleanup receipts tick (X.base before) move (X.base after) /\
  after = X.with_base before (X.base after) X.Idle /\
  DrainCompletion.clean_gates before (FairAckDrain.commands_of_job move) = true.
Proof.
  intros (Idle & Profile & Accepted).
  cbn [word] in Accepted. rewrite map_map in Accepted.
  change (X.run Joined.adapter before
    (map X.Lifecycle (FairAckDrain.commands_of_job move)) = Some after) in Accepted.
  assert (Forall DrainCompletion.in_drain_profile (FairAckDrain.commands_of_job move)) as Allowed.
  { destruct Profile as [Stutter [Final _]]. unfold FairAckDrain.commands_of_job.
    apply Forall_app. split.
    - eapply Forall_impl; [exact DrainCompletion.label_free_is_in_drain_profile|exact Stutter].
    - now constructor. }
  destruct (MixedDrain.admitted_idle_drain_word_projects _ _ _ Idle Allowed Accepted)
    as (_ & After & Gates).
  destruct (MixedDrain.accepted_idle_batch_yields_joined_retirement_transition
    started cleanup receipts tick before after (Some move) Idle Profile Accepted)
    as [[_ Joint] _]. exact (conj Joint (conj After Gates)).
Qed.

Lemma candidate_managed_projects tick before action after :
  candidate tick before (Settle action) after ->
  X.base after = X.base before /\ X.frame after = X.Idle /\
  X.M.next (X.managed before) action = Some (X.managed after).
Proof.
  intros (Idle & _ & Accepted).
  cbn [word map InterleavedDrain.chronological X.run] in Accepted.
  destruct (X.next Joined.adapter before (X.Reactive action)) as [step|] eqn:Step; [|discriminate].
  cbn [D.then_check] in Accepted. injection Accepted as <-.
  destruct (InterleavedDrain.admitted_idle_reactive_receipt_keeps_joined_and_frame
    _ _ _ Idle Step) as (Base & Frame & _).
  exact (conj Base (conj Frame (ReactiveCutAutomatic.AutomaticCutBound.reactive_step_projects _ _ _ _ Step))).
Qed.

Theorem accepted_candidate_spends_combined_rank tick before job after :
  candidate tick before job after -> rank after < rank before.
Proof.
  intro Accepted. unfold rank. destruct job as [move|action].
  - destruct (candidate_physical_projects _ _ _ _ Accepted) as (Joint & Frame & _).
    destruct (FairAckDrain.scheduled_job_projects_real_steps started cleanup receipts _ _ _ _ Joint)
      as (_ & Direct & Step).
    pose proof (SweepAck.retirement_or_ack_spends_combined_potential
      (started tick) (cleanup tick) _ _ _ Step Direct) as Drop.
    assert (X.managed after = X.managed before) as Same by (rewrite Frame at 1; reflexivity).
    now rewrite Same; lia.
  - destruct (candidate_managed_projects _ _ _ _ Accepted) as (Base & _ & Managed).
    destruct Accepted as (_ & Admitted & _).
    pose proof (ManagedCleanupEndpoint.CleanupEndpoint.ready_idle_cleanup_is_positive _ Admitted) as Positive.
    pose proof (ManagedCleanupBudget.ManagedCleanup.accepted_positive_managed_cleanup_strict
      _ _ _ Positive Managed) as Drop. now rewrite Base; lia.
Qed.

Lemma finished_has_no_candidate tick before job after history :
  X.M.run X.M.initial history = Some (X.managed before) ->
  finished before -> candidate tick before job after -> False.
Proof.
  intros Reach [PhysicalDone ManagedDone] Accept.
  destruct job as [move|action].
  - destruct (candidate_physical_projects _ _ _ _ Accept) as (Joint & _).
    change (FairAckDrain.finished (tick, X.base before)) in PhysicalDone.
    destruct (MixedDrain.a_finished_joined_tick_is_a_poll started cleanup receipts tick
      (X.base before) (X.base after) (Some move) PhysicalDone (conj eq_refl Joint)) as [Impossible _].
    discriminate.
  - destruct (candidate_managed_projects _ _ _ _ Accept) as (_ & _ & Managed).
    destruct Accept as (_ & Admitted & _).
    rewrite (ManagedCleanupEndpoint.CleanupEndpoint.reachable_managed_complete_excludes_ready_idle_cleanup
      history _ _ Reach ManagedDone Admitted) in Managed. discriminate.
Qed.

Theorem joined_offer_admitted_at_actual_guard tick before move joint :
  X.frame before = X.Idle ->
  FairAckDrain.candidate started cleanup receipts tick (X.base before) move joint ->
  DrainCompletion.clean_gates before (FairAckDrain.commands_of_job move) = true ->
  candidate tick before (Physical move) (X.with_base before joint X.Idle).
Proof.
  intros Idle JoinedOffer Guards. split; [exact Idle|].
  destruct (FairAckDrain.scheduled_job_projects_real_steps started cleanup receipts
    tick (X.base before) move joint JoinedOffer) as [Run _].
  pose proof (DrainCompletion.scheduled_job_is_in_drain_profile
    started cleanup receipts _ _ _ _ JoinedOffer) as Profile.
  split.
  - destruct JoinedOffer as (middle & Present & Stutter & Host & Justified & _).
    split; [exact Stutter|]. split.
    + unfold FairAckDrain.commands_of_job in Profile. apply Forall_app in Profile as [_ Last].
      now inversion Last.
    + split; [exact Present|]. intros other Accepted. rewrite Host in Accepted.
      now injection Accepted as <-.
  - cbn [word]. rewrite map_map.
    change (X.run Joined.adapter before (map X.Lifecycle (FairAckDrain.commands_of_job move)) =
      Some (X.with_base before joint X.Idle)).
    now rewrite (DrainCompletion.chronological_drain_word_obeys_exact_clean_gates
      _ _ _ Idle Profile Run), Guards.
Qed.

(** Host receipts can ready a call or one retirement frontier. The
    selected physical action must also satisfy the current managed gate. *)
Definition physical_ready tick (s : Timeline) :=
  exists host middle,
    receipts tick (X.base s) host /\
    Forall FairAckDrain.direct_stutter host /\
    FairAckDrain.run_joint (X.base s) host = Some middle /\
    ((exists id call, D.get (D.calls (J.direct middle)) id = Some call /\
      J.scope_closed (J.invocation (J.lifecycle middle)) id = true) \/
     (exists generation episode,
       RetirementProgress.frontier (J.direct middle) generation episode /\
       RetirementProgress.host_ready (started tick) (cleanup tick) (J.direct middle) generation episode /\
       forall command after,
         RetirementProgress.retirement_action (started tick) (cleanup tick)
           (J.direct middle) generation episode command ->
         D.next (J.direct middle) command = Some after ->
         FairAckDrain.retirement_side_ready middle command /\
         DrainCompletion.clean_gate s (J.Lifecycle command) = true)).

Lemma stuttering_host_word_passes_cleanup_gate s host :
  Forall FairAckDrain.direct_stutter host -> DrainCompletion.clean_gates s host = true.
Proof.
  unfold DrainCompletion.clean_gates. induction 1 as [|c rest Label _ Tail]; [reflexivity|].
  unfold FairAckDrain.direct_stutter, direct_label in Label.
  cbn [forallb]. unfold DrainCompletion.clean_gate, Joined.physical_label.
  destruct (J.plain_command c); try discriminate; exact Tail.
Qed.

Lemma lifted_batch_has_exact_gates s host command :
  Forall FairAckDrain.direct_stutter host ->
  DrainCompletion.clean_gate s (J.Lifecycle command) = true ->
  DrainCompletion.clean_gates s (FairAckDrain.commands_of_job (FairAckDrain.job host command)) = true.
Proof.
  intros Stutter Last. unfold FairAckDrain.commands_of_job, DrainCompletion.clean_gates.
  cbn [FairAckDrain.receipts FairAckDrain.physical_command].
  rewrite forallb_app. cbn [forallb].
  pose proof (stuttering_host_word_passes_cleanup_gate s host Stutter) as Host.
  unfold DrainCompletion.clean_gates in Host. now rewrite Host, Last.
Qed.

Theorem structural_readiness_enables_guarded_physical_job history tick s :
  D.run_checked D.initial history = Some (J.direct (X.base s)) ->
  SweptDrain.boundary (J.direct (X.base s)) ->
  X.frame s = X.Idle -> physical_ready tick s ->
  exists move after, candidate tick s (Physical move) after.
Proof.
  intros Reach [_ [_ Routing]] Idle (host & middle & Present & Stutter & Run & Choice).
  pose proof (FairAckDrain.joined_host_word_frames_direct _ _ _ Stutter Run) as Same.
  rewrite <- Same in Reach, Routing.
  assert (Assemble : forall command joint,
      FairAckDrain.justified started cleanup tick middle command ->
      J.next middle (J.Lifecycle command) = Some joint ->
      DrainCompletion.clean_gate s (J.Lifecycle command) = true ->
      exists move after, candidate tick s (Physical move) after).
  { intros command joint Justified Step Gate.
    exists (FairAckDrain.job host command), (X.with_base s joint X.Idle).
    apply joined_offer_admitted_at_actual_guard; [exact Idle| |].
    - exists middle. exact (conj Present (conj Stutter (conj Run (conj Justified Step)))).
    - now apply lifted_batch_has_exact_gates. }
  destruct Choice as [(id & call & At & Closed) | (generation & episode & Front & Host & Check)].
  - destruct (FairAckDrain.idle_closed_call_enables_actual_joined_ack _ _ _ Routing At Closed)
      as [joint Step].
    apply (Assemble (D.Ack id) joint); [left; now exists id|exact Step|reflexivity].
  - destruct (RetirementProgress.ready_structural_frontier_has_actual_next
      (started tick) (cleanup tick) history (J.direct middle) generation episode Reach Routing Front Host)
      as (command & physical & Action & Step).
    destruct (Check _ _ Action Step) as [Side Gate].
    destruct (FairAckDrain.direct_retirement_and_side_guards_enable_joined _ _ _ _ _ _ _
      Action Step Side) as [joint JoinedStep].
    apply (Assemble command joint); [right|exact JoinedStep|exact Gate].
    exists generation, episode. now split.
Qed.

Definition ready tick (s : Timeline) :=
  physical_ready tick s \/
  exists action after, eligible action /\ X.next Joined.adapter s (X.Reactive action) = Some after.

Lemma readiness_enables_candidate history tick s :
  D.run_checked D.initial history = Some (J.direct (X.base s)) ->
  SweptDrain.boundary (J.direct (X.base s)) ->
  X.frame s = X.Idle -> ready tick s -> exists job after, candidate tick s job after.
Proof.
  intros Reach Boundary Idle [PhysicalReady|(action & after & Eligible & Accepted)].
  - destruct (structural_readiness_enables_guarded_physical_job _ _ _ Reach Boundary Idle PhysicalReady)
      as (move & after & Offer). now exists (Physical move), after.
  - exists (Settle action), after. repeat split; try assumption.
    cbn [word map InterleavedDrain.chronological X.run]. now rewrite Accepted.
Qed.

Section Schedule.
Variable states : nat -> Timeline.
Variable jobs : nat -> option Job.

Definition clocked := (nat * Timeline)%type.
Definition observed tick : clocked := (tick, states tick).
Definition transition (before : clocked) event (after : clocked) :=
  fst after = S (fst before) /\
  match event with
  | None => snd after = snd before
  | Some job => candidate (fst before) (snd before) job (snd after)
  end.

Definition offered (clock : clocked) job := exists after, candidate (fst clock) (snd clock) job after.
Definition delivered (event : option Job) job := event = Some job.
Definition classify (event : option Job) :=
  match event with None => ConditionalProgress.Neutral | Some _ => ConditionalProgress.Minor end.
Definition state_rank (clock : clocked) := rank (snd clock).
Definition quiet (clock : clocked) := finished (snd clock).

Hypothesis actual : forall tick, transition (observed tick) (jobs tick) (observed (S tick)).
Hypothesis stable_started : forall tick s generation,
  started tick s generation -> started (S tick) s generation.
Hypothesis stable_cleanup : forall tick s generation token result,
  cleanup tick s generation token = Some result -> cleanup (S tick) s generation token = Some result.
Hypothesis stable_receipts : forall tick s host,
  receipts tick s host -> receipts (S tick) s host.

(** A readiness witness is required only if polling persists to its
    deadline. A productive tick can instead clear the pending work. *)
Definition host_eventually_ready :=
  forall now, ~ finished (states now) ->
    exists deadline, now <= deadline /\
      ((forall tick, now <= tick < deadline -> jobs tick = None) -> ready deadline (states now)).

Definition weakly_fair := ConditionalProgress.weakly_fair offered delivered observed jobs.

Fixpoint emitted tick :=
  match tick with
  | 0 => []
  | S tick => emitted tick ++ match jobs tick with None => [] | Some job => word job end
  end.
Fixpoint debits tick :=
  match tick with
  | 0 => 0
  | S tick => debits tick + match jobs tick with None => 0 | Some _ => 1 end
  end.

Lemma selected_job_has_declared_drain_profile tick before job after :
  candidate tick before job after -> Forall InterleavedDrain.in_scope (word job).
Proof.
  intro Selected. destruct job as [move|action]; [|repeat constructor].
  destruct (candidate_physical_projects _ _ _ _ Selected) as [Joint _].
  pose proof (DrainCompletion.scheduled_job_is_in_drain_profile
    started cleanup receipts _ _ _ _ Joint) as Allowed.
  unfold word. induction Allowed; cbn [map]; constructor; assumption.
Qed.

Lemma job_preserves_boundary history tick before job after :
  D.run_checked D.initial history = Some (J.direct (X.base before)) ->
  SweptDrain.boundary (J.direct (X.base before)) ->
  candidate tick before job after ->
  SweptDrain.boundary (J.direct (X.base after)) /\ X.frame after = X.Idle.
Proof.
  intros Reach Boundary Accepted. destruct job as [move|action].
  - destruct (candidate_physical_projects _ _ _ _ Accepted) as [Joint [Frame _]].
    destruct (FairAckDrain.scheduled_job_projects_real_steps started cleanup receipts _ _ _ _ Joint)
      as (_ & Direct & Label).
    split; [|now rewrite Frame].
    exact (SweepAck.retirement_or_ack_preserves_swept_boundary (started tick) (cleanup tick)
      history _ _ _ Reach Boundary Label Direct).
  - destruct (candidate_managed_projects _ _ _ _ Accepted) as (Same & Idle & _).
    now rewrite Same.
Qed.

Lemma chronological_run_app s first rest :
  X.run Joined.adapter s (first ++ rest) =
    match X.run Joined.adapter s first with
    | Some middle => X.run Joined.adapter middle rest
    | None => None
    end.
Proof.
  revert s. induction first as [|event tail IH]; intro s; [reflexivity|].
  cbn [app X.run]. destruct (X.next Joined.adapter s event); [apply IH|reflexivity].
Qed.

Lemma actual_prefix_replays history :
  X.run Joined.adapter Joined.initial history = Some (states 0) ->
  forall tick,
    X.run Joined.adapter Joined.initial
      (history ++ map InterleavedDrain.chronological (emitted tick)) = Some (states tick) /\
    Forall InterleavedDrain.in_scope (emitted tick).
Proof.
  intros Prefix. induction tick as [|tick IH].
  - cbn [emitted map]. now rewrite app_nil_r.
  - destruct IH as [Replay Profile].
    pose proof (actual tick) as [_ Step]. cbn [observed snd fst] in Step.
    cbn [emitted]. destruct (jobs tick) as [job|].
    + destruct (Step) as (_ & _ & Run).
      split.
      * rewrite map_app, app_assoc. eapply RankedComputationProgress.RankedComputation.run_app; eassumption.
      * apply Forall_app. split; [exact Profile|exact (selected_job_has_declared_drain_profile _ _ _ _ Step)].
    + now rewrite app_nil_r, Step.
Qed.

Lemma timeline_stays_swept history :
  X.run Joined.adapter Joined.initial history = Some (states 0) ->
  SweptDrain.boundary (J.direct (X.base (states 0))) ->
  X.frame (states 0) = X.Idle ->
  forall tick, SweptDrain.boundary (J.direct (X.base (states tick))) /\ X.frame (states tick) = X.Idle.
Proof.
  intros Prefix Boundary Idle. induction tick as [|tick IH]; [now split|].
  pose proof (actual tick) as [_ Step]. cbn [observed snd fst] in Step.
  destruct (jobs tick) as [job|].
  - apply (job_preserves_boundary
      (only_direct (history ++ map InterleavedDrain.chronological (emitted tick))) tick
      (states tick) job (states (S tick))); [|exact (proj1 IH)|exact Step].
    exact (accepted_chronology_projects_exact_direct_run _ _ _ (proj1 (actual_prefix_replays history Prefix tick))).
  - now rewrite Step.
Qed.

Lemma scheduled_work_within_initial_rank tick :
  debits tick + rank (states tick) <= rank (states 0).
Proof.
  induction tick as [|tick IH]; [cbn [debits]; lia|].
  pose proof (actual tick) as [_ Step]. cbn [observed snd fst] in Step.
  cbn [debits]. destruct (jobs tick) as [job|].
  - pose proof (accepted_candidate_spends_combined_rank _ _ _ _ Step). lia.
  - now rewrite Step, Nat.add_0_r.
Qed.

Lemma a_poll_keeps_offers before event after job :
  transition before event after -> classify event = ConditionalProgress.Neutral ->
  offered before job -> quiet after \/ offered after job.
Proof.
  destruct event as [some|]; [discriminate|]. intros [Tick Same] _ [target Accepted].
  right. exists target. unfold candidate in *. rewrite Tick, Same.
  destruct Accepted as [Idle [Profile Run]]. split; [exact Idle|]. split; [|exact Run].
  destruct job as [move|action]; [|exact Profile].
  destruct Profile as (Stutter & Final & Present & Ready).
  split; [exact Stutter|]. split; [exact Final|].
  split; [now apply stable_receipts|].
  intros middle Host.
  exact (FairAckDrain.invocation_or_cleanup_offer_persists started cleanup
    stable_started stable_cleanup _ _ _ (Ready _ Host)).
Qed.

Lemma scan_to_deadline now span :
  (exists tick job, now <= tick < now + span /\ jobs tick = Some job) \/
  ((forall tick, now <= tick < now + span -> jobs tick = None) /\
    states (now + span) = states now).
Proof.
  induction span as [|span IH].
  - right. rewrite Nat.add_0_r. split; [lia|reflexivity].
  - destruct IH as [(tick & job & Window & At)|[Poll Same]].
    + left. exists tick, job. split; [lia|exact At].
    + destruct (jobs (now + span)) as [job|] eqn:Next.
      * left. exists (now + span), job. split; [lia|exact Next].
      * right. split.
        -- intros tick Window. destruct (Nat.eq_dec tick (now+span)) as [->|Earlier]; [exact Next|].
           apply Poll. lia.
        -- replace (now + S span) with (S (now + span)) by lia.
           pose proof (actual (now + span)) as [_ Still]. rewrite Next in Still.
           cbn [observed snd] in Still. congruence.
Qed.

Lemma reached_finished_or_unfinished s history :
  D.run_checked D.initial history = Some (J.direct (X.base s)) ->
  finished s \/ ~ finished s.
Proof.
  intro Reach. unfold finished.
  destruct (X.M.complete (X.managed s)) eqn:Managed.
  2:{ right. intros [_ Impossible]. discriminate. }
  unfold FairAckDrain.finished; cbn [snd].
  destruct (D.calls (J.direct (X.base s))) as [|row tail].
  - destruct (SweptDrain.no_retiring_episode_or_present _ _ Reach) as [No|Present].
    + left. now split.
    + right. intros [[_ No] _]. destruct Present as (generation & episode & At & Retired).
      pose proof (No _ _ At). congruence.
  - right. intros [[Calls _] _]. discriminate.
Qed.

Theorem finite_readiness_gives_actual_offers history :
  X.run Joined.adapter Joined.initial history = Some (states 0) ->
  SweptDrain.boundary (J.direct (X.base (states 0))) ->
  X.frame (states 0) = X.Idle -> host_eventually_ready ->
  ConditionalProgress.eventually_offers quiet offered observed.
Proof.
  intros Prefix Boundary Idle Hosts now.
  pose proof (proj1 (actual_prefix_replays history Prefix now)) as Observed.
  pose proof (accepted_chronology_projects_exact_direct_run _ _ _ Observed) as Reach.
  destruct (reached_finished_or_unfinished _ _ Reach) as [Done|Pending].
  - exists now. split; [lia|now left].
  - destruct (Hosts now Pending) as (deadline & Later & Readiness).
    destruct (scan_to_deadline now (deadline-now)) as [(tick & job & Window & Fired)|[Poll Same]].
    + exists tick. split; [lia|right]. exists job, (states (S tick)).
      pose proof (actual tick) as [_ Step]. now rewrite Fired in Step.
    + replace (now + (deadline-now)) with deadline in Poll, Same by lia.
      destruct (timeline_stays_swept history Prefix Boundary Idle now) as [Swept StillIdle].
      destruct (readiness_enables_candidate _ deadline (states now) Reach Swept StillIdle (Readiness Poll))
        as (job & final & Offer).
      exists deadline. split; [exact Later|right]. exists job, final.
      change (candidate deadline (states deadline) job final). now rewrite Same.
Qed.

Lemma a_finished_tick_is_a_poll history :
  X.run Joined.adapter Joined.initial history = Some (states 0) ->
  forall tick, finished (states tick) ->
  jobs tick = None /\ states (S tick) = states tick.
Proof.
  intros Prefix tick Done.
  pose proof (proj1 (actual_prefix_replays history Prefix tick)) as Replay.
  pose proof (ReactiveCutAutomatic.AutomaticCutBound.actual_chronology_projects_managed_attempt_trace
    _ _ _ _ Replay) as ManagedReach.
  pose proof (actual tick) as [_ Taken]. cbn [observed snd fst] in Taken.
  destruct (jobs tick) as [job|]; [|now split].
  exfalso. exact (finished_has_no_candidate _ _ _ _ _ ManagedReach Done Taken).
Qed.

(** Managed housekeeping and physical retirement may enable one another.
    The sum charges one for each accepted batch or managed settlement
    receipt. Once both checkers are done every remaining tick is a poll. *)
Theorem fair_guarded_schedule_settles history :
  X.run Joined.adapter Joined.initial history = Some (states 0) ->
  SweptDrain.boundary (J.direct (X.base (states 0))) ->
  X.frame (states 0) = X.Idle ->
  host_eventually_ready -> weakly_fair ->
  exists since,
    (forall later, since <= later ->
      jobs later = None /\ states later = states since /\ finished (states later)) /\
    X.run Joined.adapter Joined.initial
      (history ++ map InterleavedDrain.chronological (emitted since)) = Some (states since) /\
    FairAckDrain.run_joint (X.base (states 0)) (InterleavedDrain.physical_word (emitted since)) =
      Some (X.base (states since)) /\
    debits since + rank (states since) <= rank (states 0) /\
    (X.next Joined.adapter (states since) (X.Lifecycle J.JointComplete) = Some (states since) <->
      DrainCompletion.residual_endpoint (states since)).
Proof.
  intros Prefix Boundary Idle Hosts Fair.
  assert (Budget : forall tick, ConditionalProgress.major_spent classify jobs tick <= 0).
  { induction tick as [|tick IH]; [reflexivity|].
    cbn [ConditionalProgress.major_spent]. destruct (jobs tick); cbn [classify]; lia. }
  assert (Debits : forall before event after,
    transition before event after -> classify event = ConditionalProgress.Minor ->
    state_rank after < state_rank before).
  { intros before [job|] after [_ Selected] Class; [|discriminate].
    exact (accepted_candidate_spends_combined_rank _ _ _ _ Selected). }
  assert (PollRank : forall before event after,
    transition before event after -> classify event = ConditionalProgress.Neutral ->
    state_rank after <= state_rank before).
  { intros before [job|] after [_ Same] Class; [discriminate|].
    unfold state_rank. now rewrite Same. }
  assert (Delivers : forall event job,
    delivered event job -> classify event <> ConditionalProgress.Neutral).
  { intros event job At. unfold delivered in At. rewrite At. discriminate. }
  destruct (ConditionalProgress.fair_schedule_eventually_reaches_quiet transition classify state_rank quiet
    offered delivered observed jobs 0 actual Budget Debits PollRank a_poll_keeps_offers Delivers
    (finite_readiness_gives_actual_offers history Prefix Boundary Idle Hosts) Fair 0) as (since & _ & Done).
  change (finished (states since)) in Done.
  destruct (actual_prefix_replays history Prefix since) as [Replay Profile].
  destruct (timeline_stays_swept history Prefix Boundary Idle since) as [Swept EndIdle].
  assert (FromStart : X.run Joined.adapter (states 0)
      (map InterleavedDrain.chronological (emitted since)) = Some (states since)).
  { pose proof (actual_prefix_replays history Prefix since) as [Full _].
    rewrite chronological_run_app, Prefix in Full. exact Full. }
  destruct (InterleavedDrain.accepted_idle_mixed_drain_projects _ _ _ Idle Profile FromStart) as [Joint _].
  exists since. split.
  - intros later Beyond.
    assert (Same : states later = states since).
    { induction Beyond as [|tick _ IH]; [reflexivity|].
      rewrite (proj2 (a_finished_tick_is_a_poll history Prefix tick ltac:(now rewrite IH))), IH.
      reflexivity. }
    split; [|split; [exact Same|now rewrite Same]].
    exact (proj1 (a_finished_tick_is_a_poll history Prefix later ltac:(now rewrite Same))).
  - split; [exact Replay|]. split; [exact Joint|].
    split; [exact (scheduled_work_within_initial_rank since)|].
    destruct Done as [[Calls NoRetire] _].
    eapply DrainCompletion.swept_chronological_drain_leaves_exact_residual_completion.
    + exact (accepted_chronology_projects_exact_direct_run _ _ _ Replay).
    + exact Swept.
    + exact NoRetire.
    + exact Calls.
    + exact EndIdle.
Qed.

End Schedule.

End Drain.
End GuardedDrain.

Print Assumptions GuardedDrain.accepted_candidate_spends_combined_rank.
Print Assumptions GuardedDrain.joined_offer_admitted_at_actual_guard.

Print Assumptions GuardedDrain.structural_readiness_enables_guarded_physical_job.

Print Assumptions GuardedDrain.finite_readiness_gives_actual_offers.
Print Assumptions GuardedDrain.fair_guarded_schedule_settles.
