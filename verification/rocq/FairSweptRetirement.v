(** Schedule retirement moves through the actual DirectReplay checker.
    Poll ticks can wait for host evidence without adding direct receipts. *)
From Stdlib Require Import List PeanoNat Lia.
Require ConditionalSchedulerProgress DirectLifecycle DirectOwnership
  SweptRetirementDrain SweptRetirementProgress DirectRetirementPotential.
Import ListNotations.
Import DirectLifecycle SweptRetirementDrain SweptRetirementProgress
  DirectRetirementPotential ConditionalSchedulerProgress.

Module FairSweptDrain.
Section Run.
Context {Outcome : Type}.
Variable startup_settled : nat -> DirectReplay.State -> nat -> Prop.
Variable cleanup_report : nat -> DirectReplay.State -> nat -> nat -> option Outcome.
Variable states : nat -> DirectReplay.State.
Variable emissions : nat -> option DirectReplay.Command.

Definition candidate tick before command after :=
  exists generation episode,
    RetirementProgress.frontier before generation episode /\
    RetirementProgress.host_ready (startup_settled tick) (cleanup_report tick) before generation episode /\
    RetirementProgress.retirement_action (startup_settled tick) (cleanup_report tick)
      before generation episode command /\
    DirectReplay.next before command = Some after.

Definition clocked_state := (nat * DirectReplay.State)%type.
Definition observed tick : clocked_state := (tick, states tick).
Definition finished (state : clocked_state) := SweptDrain.no_retiring_episode (snd state).
Definition offers (state : clocked_state) command :=
  exists after, candidate (fst state) (snd state) command after.
Definition delivers (emission : option DirectReplay.Command) command := emission = Some command.

Definition transition (before : clocked_state) emission (after : clocked_state) :=
  fst after = S (fst before) /\
  match emission with
  | None => snd after = snd before
  | Some command => candidate (fst before) (snd before) command (snd after)
  end.

Definition classify (emission : option DirectReplay.Command) :=
  match emission with None => ConditionalProgress.Neutral | Some _ => ConditionalProgress.Minor end.
Definition potential (state : clocked_state) := RetirementPotential.potential (snd state).

Hypothesis actual : forall tick, transition (observed tick) (emissions tick) (observed (S tick)).
Hypothesis retained_startup : forall tick before generation,
  startup_settled tick before generation -> startup_settled (S tick) before generation.
Hypothesis retained_cleanup : forall tick before generation token outcome,
  cleanup_report tick before generation token = Some outcome ->
  cleanup_report (S tick) before generation token = Some outcome.

Definition weakly_fair :=
  ConditionalProgress.weakly_fair offers delivers observed emissions.

(** The host is allowed to settle only if the state is still waiting.
    A different accepted cleanup move can already have advanced the
    schedule before the chosen finite deadline. *)
Definition host_eventually_ready :=
  forall now generation episode,
    RetirementProgress.frontier (states now) generation episode ->
    exists deadline, now <= deadline /\
    ((forall tick, now <= tick < deadline -> emissions tick = None) ->
    RetirementProgress.host_ready (startup_settled deadline) (cleanup_report deadline)
      (states now) generation episode).

Fixpoint emitted_prefix length :=
  match length with
  | 0 => []
  | S tick => emitted_prefix tick ++ match emissions tick with Some command => [command] | None => [] end
  end.

Lemma poll_holds_state tick :
  emissions tick = None -> states (S tick) = states tick.
Proof.
  intro Poll. pose proof (actual tick) as [_ Accepted].
  now rewrite Poll in Accepted.
Qed.

Lemma candidate_persists_on_poll tick before command after :
  candidate tick before command after -> candidate (S tick) before command after.
Proof.
  intros (generation & episode & Frontier & Ready & Action & Step).
  exists generation, episode. split; [exact Frontier|].
  split; [|split; [|exact Step]].
  - destruct Ready as [Hold Startup Undo]. constructor; [exact Hold| |].
    + intro Pending. destruct (Startup Pending) as [Settled Complete].
      split; [now apply retained_startup|exact Complete].
    + intros token Claimed. destruct (Undo token Claimed) as (outcome & Recorded).
      exists outcome. now apply retained_cleanup.
  - destruct Action.
    + eapply RetirementProgress.remove_child; eassumption.
    + apply RetirementProgress.finish_startup; try assumption. now apply retained_startup.
    + constructor.
    + eapply RetirementProgress.claim_head; eassumption.
    + eapply RetirementProgress.record_undo with (outcome := outcome); [eassumption|eapply retained_cleanup; eassumption].
    + constructor.
Qed.

Lemma retirement_decreases_potential before event after :
  transition before event after -> classify event = ConditionalProgress.Minor ->
  potential after < potential before.
Proof.
  destruct event as [command|]; [|discriminate].
  intros [_ (generation & episode & _ & _ & Action & Accepted)] _.
  exact (RetirementPotential.accepted_retirement_action_strictly_decreases _ _ _ _ _ _ _ Action Accepted).
Qed.

Lemma polling_frames_potential before event after :
  transition before event after -> classify event = ConditionalProgress.Neutral ->
  potential after <= potential before.
Proof.
  destruct event; [discriminate|]. intros [_ Equal] _.
  unfold potential. now rewrite Equal.
Qed.

Lemma polling_preserves_offer before event after command :
  transition before event after -> classify event = ConditionalProgress.Neutral ->
  offers before command -> finished after \/ offers after command.
Proof.
  destruct event; [discriminate|]. intros [Tick Same] _ [result Move].
  right. exists result. now rewrite Tick, Same; apply candidate_persists_on_poll.
Qed.

Lemma emitted_prefix_preserves_swept_boundary history :
  DirectReplay.run_checked DirectReplay.initial history = Some (states 0) ->
  SweptDrain.boundary (states 0) ->
  forall tick,
  DirectReplay.run_checked DirectReplay.initial (history ++ emitted_prefix tick) = Some (states tick) /\
  SweptDrain.boundary (states tick).
Proof.
  intros Initial Stable. induction tick as [|tick IH].
  - cbn [emitted_prefix]. now rewrite app_nil_r.
  - destruct IH as [Prefix Boundary]. pose proof (actual tick) as [_ Accepted].
    destruct (emissions tick) as [command|] eqn:Event.
    + cbn [observed fst snd] in Accepted.
      destruct Accepted as (generation & episode & _ & _ & Action & Step). split.
      * cbn [emitted_prefix]. rewrite Event, app_assoc.
        eapply DirectOwnership.Ownership.accepted_run_append; [exact Prefix|].
        cbn [DirectReplay.run_checked]. now rewrite Step.
      * exact (SweptDrain.accepted_retirement_preserves_swept_boundary _ _
          (history ++ emitted_prefix tick) (states tick) generation episode command (states (S tick))
          Prefix Boundary Action Step).
    + pose proof (poll_holds_state tick Event) as Same. rewrite Same.
      cbn [emitted_prefix]. now rewrite Event, app_nil_r.
Qed.

Lemma waiting_interval now span :
  (exists tick command, now <= tick < now + span /\ emissions tick = Some command) \/
  ((forall tick, now <= tick < now + span -> emissions tick = None) /\
   states (now + span) = states now).
Proof.
  induction span as [|span IH].
  - right. replace (now + 0) with now by lia. split; [lia|reflexivity].
  - destruct IH as [(tick & command & Window & Move)|[Poll Same]].
    + left. exists tick, command. split; [lia|exact Move].
    + destruct (emissions (now + span)) as [command|] eqn:Event.
      * left. exists (now + span), command. split; [lia|exact Event].
      * right. split.
        -- intros tick Window. assert (tick < now + span \/ tick = now + span) as [Earlier|Last] by lia.
           ++ apply Poll. lia.
           ++ now rewrite Last.
        -- replace (now + S span) with (S (now + span)) by lia.
           now rewrite (poll_holds_state _ Event).
Qed.

Lemma host_readiness_supplies_an_opportunity history :
  DirectReplay.run_checked DirectReplay.initial history = Some (states 0) ->
  SweptDrain.boundary (states 0) -> host_eventually_ready ->
  ConditionalProgress.eventually_offers finished offers observed.
Proof.
  intros Initial Stable Hosts now.
  destruct (emitted_prefix_preserves_swept_boundary history Initial Stable now) as [Reach [Swept [Outside Idle]]].
  destruct (SweptDrain.no_retiring_episode_or_present _ _ Reach) as [Done | Remaining].
  - exists now. split; [lia|now left].
  - destruct (RetirementProgress.swept_prefix_has_structural_retirement_frontier _ _ Reach Swept Outside Remaining)
      as (generation & episode & Frontier).
    destruct (Hosts now generation episode Frontier) as (deadline & After & Ready).
    destruct (waiting_interval now (deadline - now)) as [(tick & command & Window & Move)|[Poll Same]].
    + exists tick. split; [lia|right]. exists command, (states (S tick)).
      pose proof (actual tick) as [_ Accepted]. now rewrite Move in Accepted.
    + replace (now + (deadline - now)) with deadline in Poll, Same by lia.
      specialize (Ready Poll).
      destruct (RetirementProgress.ready_structural_frontier_has_actual_next _ _
        _ _ _ _ Reach Idle Frontier Ready) as (command & future & Action & Move).
      exists deadline. split; [exact After|right].
      exists command, future. cbn [observed fst snd]. rewrite Same.
      exists generation, episode. split; [exact Frontier|].
      split; [exact Ready|]. now split.
Qed.

Lemma without_retirements_only_polls tick :
  finished (observed tick) -> emissions tick = None.
Proof.
  intros Done. destruct (emissions tick) as [command|] eqn:Event; [|reflexivity].
  pose proof (actual tick) as [_ Accepted]. rewrite Event in Accepted.
  destruct Accepted as (generation & episode & (Located & Retiring & _) & _).
  pose proof (Done _ _ Located) as No. congruence.
Qed.

Lemma scheduled_cleanup_steps_within_credit tick :
  length (emitted_prefix tick) + RetirementPotential.potential (states tick) <=
  RetirementPotential.potential (states 0).
Proof.
  induction tick as [|tick IH]; [cbn [emitted_prefix length]; lia|].
  cbn [emitted_prefix]. destruct (emissions tick) as [command|] eqn:Event.
  - rewrite length_app. cbn [length].
    pose proof (retirement_decreases_potential _ _ _ (actual tick)
      ltac:(now rewrite Event)) as Drops.
    change (RetirementPotential.potential (states (S tick)) <
      RetirementPotential.potential (states tick)) in Drops. lia.
  - now rewrite app_nil_r, (poll_holds_state _ Event).
Qed.

Theorem fair_swept_retirement_eventually_stays_drained history :
  DirectReplay.run_checked DirectReplay.initial history = Some (states 0) ->
  SweptDrain.boundary (states 0) -> host_eventually_ready -> weakly_fair ->
  exists since, (forall later, since <= later -> SweptDrain.no_retiring_episode (states later)) /\
    DirectReplay.run_checked DirectReplay.initial (history ++ emitted_prefix since) = Some (states since) /\
    length (emitted_prefix since) + RetirementPotential.potential (states since) <=
      RetirementPotential.potential (states 0).
Proof.
  intros Initial Stable Hosts Fair.
  assert (Budget : forall tick, ConditionalProgress.major_spent classify emissions tick <= 0).
  { induction tick as [|tick IH]; [reflexivity|].
    cbn [ConditionalProgress.major_spent]. destruct (emissions tick); cbn [classify]; lia. }
  assert (Deliver : forall event command, delivers event command -> classify event <> ConditionalProgress.Neutral).
  { intros event command Same. unfold delivers in Same. rewrite Same. discriminate. }
  assert (Closed : forall tick, finished (observed tick) -> finished (observed (S tick))).
  { intros tick Done. unfold finished, observed in *. cbn [snd] in *.
    now rewrite (poll_holds_state tick (without_retirements_only_polls _ Done)). }
  destruct (ConditionalProgress.fair_schedule_stays_quiet transition classify potential finished offers delivers
    observed emissions 0 actual Budget retirement_decreases_potential polling_frames_potential
    polling_preserves_offer Deliver (host_readiness_supplies_an_opportunity history Initial Stable Hosts)
    Fair Closed) as (since & Final).
  exists since. split; [exact Final|]. split.
  - exact (proj1 (emitted_prefix_preserves_swept_boundary history Initial Stable since)).
  - exact (scheduled_cleanup_steps_within_credit since).
Qed.
End Run.
End FairSweptDrain.

Print Assumptions FairSweptDrain.emitted_prefix_preserves_swept_boundary.
Print Assumptions FairSweptDrain.host_readiness_supplies_an_opportunity.
Print Assumptions FairSweptDrain.scheduled_cleanup_steps_within_credit.
Print Assumptions FairSweptDrain.fair_swept_retirement_eventually_stays_drained.
