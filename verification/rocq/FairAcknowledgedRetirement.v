(** Fair scheduling of checked batches ending in an outer Ack or retirement.
    Each batch may first emit a finite accepted host word that stutters on
    the direct state. The batch boundary is a scheduling abstraction. *)
From Stdlib Require Import List Bool PeanoNat Lia.
Require ConditionalSchedulerProgress SweptAcknowledgment JointDirectProjection
  DirectOwnership SweptRetirementDrain SweptRetirementProgress DirectRetirementPotential.
Import ListNotations.
Import ConditionalSchedulerProgress SweptAcknowledgment JointDirectProjection
  SweptRetirementDrain SweptRetirementProgress DirectRetirementPotential.

Module FairAckDrain.
Import DirectProjection.
Definition direct_stutter command := direct_label command = None.

Fixpoint run_joint s (commands : list J.Command) : option J.CombinedState :=
  match commands with
  | [] => Some s
  | command :: rest => D.then_check (J.next s command) (fun next => run_joint next rest)
  end.

Lemma run_joint_app before left middle right after :
  run_joint before left = Some middle -> run_joint middle right = Some after ->
  run_joint before (left ++ right) = Some after.
Proof.
  revert before. induction left as [|command rest IH]; intros before Prefix Suffix.
  - cbn [run_joint app] in *. now injection Prefix as ->.
  - cbn [run_joint app] in *. destruct (J.next before command); [now eapply IH|discriminate].
Qed.

Lemma joined_host_word_frames_direct before word after :
  Forall direct_stutter word -> run_joint before word = Some after ->
  J.direct after = J.direct before.
Proof.
  intro Stutters. revert before. induction Stutters as [|command rest Stutter _ IH];
    intros before Run; cbn [run_joint] in Run.
  - now injection Run as <-.
  - destruct (J.next before command) as [middle|] eqn:Step; [|discriminate].
    unfold direct_stutter in Stutter.
    pose proof (combined_step_keeps_exact_direct_state _ _ _ Step) as Frame.
    rewrite Stutter in Frame. cbn [labeled_step] in Frame.
    rewrite (IH _ Run). exact Frame.
Qed.

Definition collect_physical (word : list J.Command) : list D.Command :=
  flat_map (fun command => match direct_label command with Some label => [label] | None => [] end) word.

Lemma accepted_joint_word_has_exact_direct_projection before word after :
  run_joint before word = Some after ->
  D.run_checked (J.direct before) (collect_physical word) = Some (J.direct after).
Proof.
  revert before. induction word as [|command rest IH]; intros before Run.
  - cbn [run_joint] in Run. now injection Run as <-.
  - cbn [run_joint] in Run. destruct (J.next before command) as [middle|] eqn:Step; [|discriminate].
    specialize (IH _ Run).
    pose proof (combined_step_keeps_exact_direct_state _ _ _ Step) as Physical.
    unfold collect_physical. cbn [flat_map].
    destruct (direct_label command) as [label|] eqn:Label;
      cbn [labeled_step app D.run_checked] in *.
    + now rewrite Physical.
    + now rewrite <- Physical.
Qed.

Lemma idle_closed_call_enables_actual_joined_ack s id call :
  D.active_batch (D.routing_state (J.direct s)) = None ->
  D.get (D.calls (J.direct s)) id = Some call ->
  J.scope_closed (J.invocation (J.lifecycle s)) id = true ->
  exists after, J.next s (J.Lifecycle (D.Ack id)) = Some after.
Proof.
  intros Idle Found Closed.
  assert (D.next (J.direct s) (D.Ack id) =
    Some (D.with_calls (J.direct s) (D.drop (D.calls (J.direct s)) id))) as Direct.
  { cbn [D.next]. rewrite Idle. cbn [D.ordinary_next]. unfold D.has. now rewrite Found. }
  unfold J.next. cbn [J.lifecycle_projection J.plain_command J.next_lifecycle J.lifecycle_next].
  change (D.next (J.base (J.lifecycle s)) (D.Ack id)) with
    (D.next (J.direct s) (D.Ack id)).
  rewrite Direct. cbn [D.then_check]. rewrite Closed. eexists. reflexivity.
Qed.

Definition retirement_side_ready s command :=
  (forall generation, command = D.Finish generation ->
      exists invocation,
        J.finish_published (J.direct s) generation (J.invocation (J.lifecycle s)) =
        Some invocation) /\
  exists tokens actions ledger,
    J.lifecycle_plan s command = Some (tokens, actions) /\
    J.execute_startup (J.startup_ledger s) actions = Some ledger.

Lemma direct_retirement_and_side_guards_enable_joined {Outcome} startup_settled
    (cleanup_report : D.State -> nat -> nat -> option Outcome) s generation episode command after :
  RetirementProgress.retirement_action startup_settled cleanup_report (J.direct s)
    generation episode command ->
  D.next (J.direct s) command = Some after ->
  retirement_side_ready s command ->
  exists next, J.next s (J.Lifecycle command) = Some next.
Proof.
  intros Move Physical [Gone (tokens & actions & ledger & Plan & Ledger)].
  change (D.next (J.base (J.lifecycle s)) command = Some after) in Physical.
  destruct Move;
    unfold J.next; cbn [J.lifecycle_projection J.plain_command J.next_lifecycle J.lifecycle_next];
    rewrite Physical; cbn [D.then_check].
  all: try solve [cbn [J.startup_plan]; rewrite Plan; cbn [D.then_check]; rewrite Ledger; eexists; reflexivity].
  match goal with
  | |- context [J.finish_published _ ?g _] =>
      destruct (Gone g eq_refl) as (new_invocation & Dispose)
  end.
  change (J.finish_published (J.direct s) generation (J.invocation (J.lifecycle s)))
    with (J.finish_published (J.base (J.lifecycle s)) generation (J.invocation (J.lifecycle s))) in Dispose.
  rewrite Dispose. cbn [D.then_check J.startup_plan]. rewrite Plan.
  cbn [D.then_check]. rewrite Ledger. eexists; reflexivity.
Qed.

Record Job := job {
  receipts : list J.Command;
  physical_command : D.Command
}.
Definition commands_of_job work := receipts work ++ [J.Lifecycle (physical_command work)].

Section Schedule.
Context {Outcome : Type}.
Variable startup_present : nat -> D.State -> nat -> Prop.
Variable cleanup_report : nat -> D.State -> nat -> nat -> option Outcome.
Variable receipts_present : nat -> J.CombinedState -> list J.Command -> Prop.
Variable states : nat -> J.CombinedState.
Variable events : nat -> option Job.

Definition retirement_offer tick (middle : J.CombinedState) command :=
  exists actor episode,
    RetirementProgress.frontier (J.direct middle) actor episode /\
    RetirementProgress.host_ready (startup_present tick) (cleanup_report tick)
      (J.direct middle) actor episode /\
    RetirementProgress.retirement_action (startup_present tick) (cleanup_report tick)
      (J.direct middle) actor episode command.
Definition justified tick middle command :=
  (exists id, command = D.Ack id) \/ retirement_offer tick middle command.

Definition candidate tick before work after :=
  exists middle,
    receipts_present tick before (receipts work) /\
    Forall direct_stutter (receipts work) /\ run_joint before (receipts work) = Some middle /\
    justified tick middle (physical_command work) /\
    J.next middle (J.Lifecycle (physical_command work)) = Some after.

Definition clocked := (nat * J.CombinedState)%type.
Definition observed tick : clocked := (tick, states tick).
Definition finished (s : clocked) :=
  D.calls (J.direct (snd s)) = [] /\ SweptDrain.no_retiring_episode (J.direct (snd s)).
Definition offered (s : clocked) work := exists after, candidate (fst s) (snd s) work after.
Definition delivers (event : option Job) work := event = Some work.
Definition transition (before : clocked) event (after : clocked) :=
  fst after = S (fst before) /\
  match event with
  | None => snd after = snd before
  | Some work => candidate (fst before) (snd before) work (snd after)
  end.
Definition classify (event : option Job) :=
  match event with None => ConditionalProgress.Neutral | Some _ => ConditionalProgress.Minor end.
Definition rank (s : clocked) :=
  SweepAck.mixed_potential (J.direct (snd s)).
Definition weakly_fair := ConditionalProgress.weakly_fair offered delivers observed events.

Hypothesis actual : forall tick, transition (observed tick) (events tick) (observed (S tick)).
Hypothesis stable_startup : forall tick before generation,
  startup_present tick before generation -> startup_present (S tick) before generation.
Hypothesis stable_cleanup : forall tick before generation token result,
  cleanup_report tick before generation token = Some result ->
  cleanup_report (S tick) before generation token = Some result.
Hypothesis stable_receipts : forall tick before word,
  receipts_present tick before word -> receipts_present (S tick) before word.

Definition ready_after_host_word tick before :=
  exists word middle,
    receipts_present tick before word /\
    Forall direct_stutter word /\ run_joint before word = Some middle /\
    ((exists id call, D.get (D.calls (J.direct middle)) id = Some call /\
       J.scope_closed (J.invocation (J.lifecycle middle)) id = true) \/
     (exists generation episode,
       RetirementProgress.frontier (J.direct middle) generation episode /\
       RetirementProgress.host_ready (startup_present tick) (cleanup_report tick)
        (J.direct middle) generation episode /\
       forall command after,
         RetirementProgress.retirement_action (startup_present tick) (cleanup_report tick)
           (J.direct middle) generation episode command ->
         D.next (J.direct middle) command = Some after ->
         retirement_side_ready middle command)).

(** This separation leaves time to report body/work completion, startup
    settlement, or release. Readiness proves no physical D.next premise:
    the checker derives that step from the known call or frontier. *)
Definition host_eventually_ready :=
  forall now,
   D.calls (J.direct (states now)) <> [] \/ SweptDrain.has_retiring_episode (J.direct (states now)) ->
   exists deadline, now <= deadline /\
    ((forall tick, now <= tick < deadline -> events tick = None) ->
     ready_after_host_word deadline (states now)).

Lemma retention_on_poll tick before generation episode :
  RetirementProgress.host_ready (startup_present tick) (cleanup_report tick) before generation episode ->
  RetirementProgress.host_ready (startup_present (S tick)) (cleanup_report (S tick)) before generation episode.
Proof.
  intros [Holds Startup Undo]. constructor; [exact Holds| |].
  - intro Pending. destruct (Startup Pending) as [Reported Done]. split; [now apply stable_startup|exact Done].
  - intros token Claimed. destruct (Undo token Claimed) as (outcome & Receipt).
    exists outcome. now apply stable_cleanup.
Qed.

Lemma invocation_or_cleanup_offer_persists tick middle command :
  justified tick middle command -> justified (S tick) middle command.
Proof.
  intros [Ack | (generation & episode & Frontier & Ready & Action)]; [now left|right].
  exists generation, episode. split; [exact Frontier|]. split; [now apply retention_on_poll|].
  destruct Action.
  - eapply RetirementProgress.remove_child; eassumption.
  - apply RetirementProgress.finish_startup; try assumption. now apply stable_startup.
  - constructor.
  - eapply RetirementProgress.claim_head; eassumption.
  - eapply RetirementProgress.record_undo with (outcome := outcome); [eassumption|eapply stable_cleanup; eassumption].
  - constructor.
Qed.

Lemma scheduled_job_projects_real_steps tick before work after :
  candidate tick before work after ->
  run_joint before (commands_of_job work) = Some after /\
  D.next (J.direct before) (physical_command work) = Some (J.direct after) /\
  SweepAck.retirement_or_ack (startup_present tick) (cleanup_report tick)
    (J.direct before) (physical_command work).
Proof.
  intros (middle & _ & Stutter & Host & Shape & Accepted).
  pose proof (joined_host_word_frames_direct _ _ _ Stutter Host) as Same.
  split.
  - unfold commands_of_job. eapply run_joint_app; [exact Host|].
    cbn [run_joint]. now rewrite Accepted.
  - pose proof (combined_step_keeps_exact_direct_state _ _ _ Accepted) as Step.
    change (D.next (J.direct middle) (physical_command work) = Some (J.direct after)) in Step.
    rewrite <- Same. split; [exact Step|].
    destruct Shape as [(id & ->) | (generation & episode & _ & _ & Action)].
    + constructor.
    + eapply SweepAck.retire_step; exact Action.
Qed.

Lemma minor_spends before event after :
  transition before event after -> classify event = ConditionalProgress.Minor ->
  rank after < rank before.
Proof.
  destruct event as [work|]; [|discriminate].
  intros [_ Accepted] _. unfold rank.
  destruct (scheduled_job_projects_real_steps _ _ _ _ Accepted) as [_ [Direct Action]].
  eapply SweepAck.retirement_or_ack_spends_combined_potential; eassumption.
Qed.

Lemma poll_preserves_rank before event after :
  transition before event after -> classify event = ConditionalProgress.Neutral ->
  rank after <= rank before.
Proof. destruct event; [discriminate|]. intros [_ Same] _. unfold rank. now rewrite Same. Qed.

Lemma poll_preserves_offers before event after work :
  transition before event after -> classify event = ConditionalProgress.Neutral ->
  offered before work -> finished after \/ offered after work.
Proof.
  destruct event; [discriminate|].
  intros [Tick Same] _ (target & middle & Present & Project & Host & Shape & Accepted).
  right. exists target, middle. rewrite Tick, Same.
  split; [now apply stable_receipts|]. split; [exact Project|]. split; [exact Host|].
  split; [now apply invocation_or_cleanup_offer_persists|exact Accepted].
Qed.

Definition state_digest tick := J.direct (states tick).
Fixpoint emitted tick : list J.Command :=
  match tick with 0 => []
  | S prev => emitted prev ++ match events prev with Some work => commands_of_job work | None => [] end
  end.
Fixpoint physical_receipts tick : list D.Command :=
  match tick with 0 => []
  | S prev => physical_receipts prev ++ match events prev with Some work => [physical_command work] | None => [] end
  end.

Lemma actual_schedule_projects_prefix history :
  D.run_checked D.initial history = Some (state_digest 0) ->
  SweptDrain.boundary (state_digest 0) ->
  forall tick, run_joint (states 0) (emitted tick) = Some (states tick) /\
    D.run_checked D.initial (history ++ physical_receipts tick) = Some (state_digest tick) /\
    SweptDrain.boundary (state_digest tick).
Proof.
  intros Initial Stable. induction tick as [|tick IH].
  - cbn [emitted physical_receipts run_joint]. now rewrite app_nil_r.
  - destruct IH as (Joint & Physical & Boundary).
    pose proof (actual tick) as [_ Accepted].
    cbn [emitted physical_receipts]. destruct (events tick) as [work|] eqn:Event.
    + destruct (scheduled_job_projects_real_steps _ _ _ _ Accepted) as (Local & Direct & Action).
      split; [eapply run_joint_app; eassumption|]. split.
      * rewrite app_assoc. eapply DirectOwnership.Ownership.accepted_run_append; [exact Physical|].
        change (D.next (state_digest tick) (physical_command work) = Some (state_digest (S tick))) in Direct.
        cbn [DirectOwnership.Ownership.D.run_checked].
        change (D.then_check (D.next (state_digest tick) (physical_command work)) (@Some D.State) =
          Some (state_digest (S tick))).
        now rewrite Direct.
      * exact (SweepAck.retirement_or_ack_preserves_swept_boundary _ _
          (history ++ physical_receipts tick) (state_digest tick)
          (physical_command work) (state_digest (S tick)) Physical Boundary Action Direct).
    + change (states (S tick) = states tick) in Accepted.
      unfold state_digest in *. now rewrite !app_nil_r, Accepted.
Qed.

Lemma poll_window now span :
  (exists tick work, now <= tick < now + span /\ events tick = Some work) \/
  ((forall tick, now <= tick < now + span -> events tick = None) /\
   states (now + span) = states now).
Proof.
  induction span as [|span IH].
  - right. replace (now + 0) with now by lia. split; [lia|reflexivity].
  - destruct IH as [(tick & work & Window & Move)|[Poll Same]].
    + left. exists tick, work. split; [lia|exact Move].
    + destruct (events (now + span)) as [work|] eqn:Event.
      * left. exists (now + span), work. split; [lia|exact Event].
      * right. split.
        -- intros tick Window. assert (tick < now + span \/ tick = now + span) as [Earlier|Last] by lia.
           ++ apply Poll. lia.
           ++ now rewrite Last.
        -- pose proof (actual (now + span)) as [_ Equality]. rewrite Event in Equality.
           change (states (S (now + span)) = states (now + span)) in Equality.
           replace (now + S span) with (S (now + span)) by lia. congruence.
Qed.

Lemma ready_host_yields_actual_offer history tick before :
  D.run_checked D.initial history = Some (J.direct before) ->
  SweptDrain.boundary (J.direct before) ->
  ready_after_host_word tick before -> exists work after, candidate tick before work after.
Proof.
  intros Reach Boundary (word & middle & Present & Frame & Accepted & Reason).
  pose proof (joined_host_word_frames_direct _ _ _ Frame Accepted) as Same.
  assert (Middle : D.run_checked D.initial history = Some (J.direct middle)) by now rewrite Same.
  destruct Boundary as [_ [_ Idle]]. rewrite <- Same in Idle.
  destruct Reason as [(id & call & At & Closed) | (generation & episode & Front & Host & Side)].
  - destruct (idle_closed_call_enables_actual_joined_ack _ _ _ Idle At Closed) as [after Ack].
    exists (job word (D.Ack id)), after, middle. split; [exact Present|].
    split; [exact Frame|]. split; [exact Accepted|]. split; [left; now exists id|exact Ack].
  - destruct (RetirementProgress.ready_structural_frontier_has_actual_next _ _
        _ _ _ _ Middle Idle Front Host) as (command & physical & Action & Direct).
    destruct (direct_retirement_and_side_guards_enable_joined _ _ _ _ _ _ _
      Action Direct (Side command physical Action Direct)) as [after Joint].
    exists (job word command), after, middle. split; [exact Present|].
    split; [exact Frame|]. split; [exact Accepted|]. split; [|exact Joint].
    right. exists generation, episode. split; [exact Front|]. now split.
Qed.

Lemma opportunities history :
  D.run_checked D.initial history = Some (state_digest 0) ->
  SweptDrain.boundary (state_digest 0) -> host_eventually_ready ->
  ConditionalProgress.eventually_offers finished offered observed.
Proof.
  intros Initial Swept Hosts now.
  destruct (actual_schedule_projects_prefix history Initial Swept now) as (_ & Reach & Boundary).
  assert (finished (observed now) \/
    D.calls (state_digest now) <> [] \/ SweptDrain.has_retiring_episode (state_digest now)) as [Done|Work].
  { destruct (D.calls (state_digest now)) as [|call rest] eqn:Calls.
    - destruct (SweptDrain.no_retiring_episode_or_present _ _ Reach) as [Done|Remain].
      + left. now split.
      + now right; right.
    - right; left; discriminate. }
  - exists now. split; [lia|now left].
  - destruct (Hosts now Work) as (deadline & After & Ready).
    destruct (poll_window now (deadline - now)) as [(tick & work & Window & Fired)|[Poll Same]].
    + exists tick. split; [lia|right]. exists work, (states (S tick)).
      pose proof (actual tick) as [_ Accept]. now rewrite Fired in Accept.
    + replace (now + (deadline - now)) with deadline in Poll, Same by lia.
      specialize (Ready Poll).
      destruct (ready_host_yields_actual_offer _ _ _ Reach Boundary Ready) as (work & future & Candidate).
      exists deadline. split; [exact After|right]. exists work, future.
      change (candidate deadline (states deadline) work future). now rewrite Same.
Qed.

Lemma finished_is_persistent tick : finished (observed tick) -> finished (observed (S tick)).
Proof.
  intros [NoCalls NoRetire]. pose proof (actual tick) as [_ Accepted].
  destruct (events tick) as [work|].
  - destruct Accepted as (middle & _ & Frame & Word & Shape & Step).
    pose proof (joined_host_word_frames_direct _ _ _ Frame Word) as Same.
    change (J.direct middle = J.direct (states tick)) in Same.
    change (D.calls (J.direct (states tick)) = []) in NoCalls.
    change (SweptDrain.no_retiring_episode (J.direct (states tick))) in NoRetire.
    destruct Shape as [(id & Label)|Retiring].
    + rewrite Label in Step. apply combined_step_keeps_exact_direct_state in Step.
      change (D.next (J.direct middle) (D.Ack id) = Some (J.direct (states (S tick)))) in Step.
      destruct (SweepAck.ack_rewrites_only_its_call_table _ _ _ Step) as (call & Found & _).
      change (D.get (D.calls (J.direct middle)) id = Some call) in Found.
      rewrite Same, NoCalls in Found. discriminate.
    + destruct Retiring as (generation & episode & (At & Retired & _) & _).
      rewrite Same in At. pose proof (NoRetire _ _ At) as No. congruence.
  - change (states (S tick) = states tick) in Accepted.
    unfold finished, observed. cbn [snd]. now rewrite Accepted.
Qed.

Lemma physical_word_within_initial_potential tick :
  length (physical_receipts tick) + rank (observed tick) <= rank (observed 0).
Proof.
  induction tick as [|tick IH]; [cbn [physical_receipts length]; lia|].
  cbn [physical_receipts]. destruct (events tick) as [work|] eqn:Event.
  - rewrite length_app. cbn [length].
    pose proof (minor_spends _ _ _ (actual tick) ltac:(now rewrite Event)). lia.
  - rewrite app_nil_r.
    pose proof (poll_preserves_rank _ _ _ (actual tick) ltac:(now rewrite Event)). lia.
Qed.

Theorem fair_checked_ack_and_retirement_eventually_drain history :
  D.run_checked D.initial history = Some (state_digest 0) ->
  SweptDrain.boundary (state_digest 0) ->
  host_eventually_ready -> weakly_fair ->
  exists since, (forall later, since <= later -> finished (observed later)) /\
    run_joint (states 0) (emitted since) = Some (states since) /\
    D.run_checked D.initial (history ++ physical_receipts since) = Some (state_digest since) /\
    length (physical_receipts since) + rank (observed since) <= rank (observed 0).
Proof.
  intros Reach Boundary Hosts Fair.
  assert (Budget : forall tick, ConditionalProgress.major_spent classify events tick <= 0).
  { induction tick as [|tick IH]; [reflexivity|].
    cbn [ConditionalProgress.major_spent]. destruct (events tick); cbn [classify]; lia. }
  assert (Deliver : forall event work, delivers event work -> classify event <> ConditionalProgress.Neutral).
  { intros event work Same. unfold delivers in Same. rewrite Same. discriminate. }
  destruct (ConditionalProgress.fair_schedule_stays_quiet transition classify rank finished offered delivers
    observed events 0 actual Budget minor_spends poll_preserves_rank poll_preserves_offers
    Deliver (opportunities history Reach Boundary Hosts) Fair finished_is_persistent) as (since & Done).
  destruct (actual_schedule_projects_prefix history Reach Boundary since) as (Joint & Direct & _).
  exists since. split; [exact Done|]. split; [exact Joint|]. split; [exact Direct|].
  apply physical_word_within_initial_potential.
Qed.
Corollary fair_drain_extends_an_actual_reachable_joint_history history :
  run_joint J.initial history = Some (states 0) ->
  SweptDrain.boundary (state_digest 0) ->
  host_eventually_ready -> weakly_fair ->
  exists since, (forall later, since <= later -> finished (observed later)) /\
    run_joint J.initial (history ++ emitted since) = Some (states since) /\
    D.run_checked D.initial (collect_physical history ++ physical_receipts since) = Some (state_digest since) /\
    length (physical_receipts since) + rank (observed since) <= rank (observed 0).
Proof.
  intros Initial Swept Hosts Fair.
  pose proof (accepted_joint_word_has_exact_direct_projection _ _ _ Initial) as Exact.
  destruct (fair_checked_ack_and_retirement_eventually_drain (collect_physical history)
    Exact Swept Hosts Fair) as (since & Drained & Joint & Direct & Bound).
  exists since. split; [exact Drained|]. split.
  - eapply run_joint_app; eassumption.
  - now split.
Qed.
End Schedule.
End FairAckDrain.

Print Assumptions FairAckDrain.idle_closed_call_enables_actual_joined_ack.
Print Assumptions FairAckDrain.direct_retirement_and_side_guards_enable_joined.
Print Assumptions FairAckDrain.actual_schedule_projects_prefix.
Print Assumptions FairAckDrain.fair_checked_ack_and_retirement_eventually_drain.
Print Assumptions FairAckDrain.fair_drain_extends_an_actual_reachable_joint_history.
