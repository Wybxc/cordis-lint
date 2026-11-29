(** A checked sweep and visibility cut establish the stale-view part of
    the fair retirement handoff on the actual chronological endpoint. *)
From Stdlib Require Import List Bool PeanoNat Permutation.
Require JointDirectProjection SchedulerSweep SweptRetirementDrain.
Import ListNotations.
Import JointDirectProjection.DirectProjection SchedulerSweep SweptRetirementDrain.

Module CheckedSweepBoundary.
Local Abbreviation Timeline := (@X.State J.CombinedState).
Local Abbreviation direct s := (J.direct (X.base s)).

Lemma close_label_projects_direct raw root closed :
  Joined.physical_label raw = Some (D.Close root closed) ->
  direct_label raw = Some (D.Close root closed).
Proof.
  unfold Joined.physical_label, direct_label.
  now destruct (J.plain_command raw); try discriminate.
Qed.

Lemma closing_word_projects_actual_direct_run s commands marks after :
  X.close_marks Joined.adapter commands = Some marks ->
  X.run Joined.adapter s (map X.Lifecycle commands) = Some after ->
  Sweep.direct_replay (direct s) marks = Some (direct after).
Proof.
  revert s marks. induction commands as [|command rest IH]; intros s marks Labels Run.
  - cbn [X.close_marks map X.run] in *. inversion Labels; inversion Run. reflexivity.
  - cbn [X.close_marks] in Labels.
    change (X.physical_label Joined.adapter command) with (Joined.physical_label command) in Labels.
    destruct (Joined.physical_label command) as [physical|] eqn:Label; [destruct physical|]; try discriminate.
    destruct (X.close_marks Joined.adapter rest) as [tail|] eqn:Rest; [|discriminate].
    injection Labels as <-. cbn [map X.run] in Run.
    destruct (X.next Joined.adapter s (X.Lifecycle command)) as [middle|] eqn:Step; [|discriminate].
    cbn [D.then_check] in Run.
    pose proof (chronological_step_keeps_exact_direct_state _ _ _ Step) as Direct.
    change (labeled_step (direct s) (direct_label command) (direct middle)) in Direct.
    apply close_label_projects_direct in Label. rewrite Label in Direct.
    cbn [labeled_step] in Direct.
    cbn [Sweep.direct_replay]. rewrite Direct. exact (IH middle tail eq_refl Run).
Qed.

Theorem accepted_closing_frames_reach_actual_scheduler_fixed_point s started commands before reported :
  X.next Joined.adapter s X.StartSweep = Some started ->
  X.run Joined.adapter started (map X.Lifecycle commands) = Some before ->
  X.frame before = X.Pending (X.Closed reported) ->
  direct before = Sweep.settled (direct s).
Proof.
  intros Origin CloseWord Pending.
  destruct (X.accepted_sweep_consumes_exact_recomputed_roots _ _ _ _ _ _ Origin CloseWord Pending)
    as (marks & Labels & Itinerary & _).
  pose proof (closing_word_projects_actual_direct_run _ _ _ _ Labels CloseWord) as Physical.
  rewrite (X.sweep_origin_preserves_base _ _ _ Origin) in Physical.
  exact (proj1 (Sweep.accepted_root_itinerary_reaches_exact_fixed_point _ _ _ Itinerary Physical)).
Qed.

Lemma visibility_cut_keeps_actual_direct_state s entered events before_end after cue :
  X.next Joined.adapter s (X.VisibilityBegin cue) = Some entered ->
  X.run Joined.adapter entered (map X.inside_command events) = Some before_end ->
  X.next Joined.adapter before_end X.VisibilityEnd = Some after ->
  direct after = direct s.
Proof.
  intros Enter Inside Leave.
  assert (BaseStart : X.base entered = X.base s)
    by exact (chronological_step_keeps_physical_state _ _ _ Enter).
  assert (BaseEnd : X.base after = X.base before_end)
    by exact (chronological_step_keeps_physical_state _ _ _ Leave).
  assert (BaseInside : forall opening closing,
    X.run Joined.adapter opening (map X.inside_command events) = Some closing ->
    X.base closing = X.base opening).
  { clear Inside. induction events as [|event rest IH]; intros opening closing Accepted; cbn [map X.run] in Accepted.
    - now injection Accepted as <-.
    - destruct (X.next Joined.adapter opening (X.inside_command event)) as [middle|] eqn:Step;
        [|discriminate].
      cbn [D.then_check] in Accepted. rewrite (IH _ _ Accepted).
      destruct event; exact (chronological_step_keeps_physical_state _ _ _ Step). }
  now rewrite BaseEnd, (BaseInside _ _ Inside), BaseStart.
Qed.

Theorem completed_checked_sweep_establishes_idle_and_no_stale
    s started commands before reported entered events before_end after :
  X.next Joined.adapter s X.StartSweep = Some started ->
  X.run Joined.adapter started (map X.Lifecycle commands) = Some before ->
  X.frame before = X.Pending (X.Closed reported) ->
  X.next Joined.adapter before (X.VisibilityBegin (X.Closed reported)) = Some entered ->
  X.run Joined.adapter entered (map X.inside_command events) = Some before_end ->
  X.next Joined.adapter before_end X.VisibilityEnd = Some after ->
  X.frame after = X.Idle /\
  direct after = Sweep.settled (direct s) /\
  Sweep.no_stale (direct after).
Proof.
  intros Started Commands Pending Entered Events End.
  pose proof (accepted_closing_frames_reach_actual_scheduler_fixed_point _ _ _ _ _
    Started Commands Pending) as Direct.
  pose proof (visibility_cut_keeps_actual_direct_state _ _ _ _ _ _ Entered Events End) as Frames.
  destruct (X.completed_visibility_cut_has_every_and_only_required_announcement
    _ _ _ _ _ _ _ Entered Events End) as [_ Idle].
  rewrite Frames, Direct. repeat split; try assumption. apply Sweep.settled_has_no_stale_instances.
Qed.

Theorem empty_itinerary_means_already_swept s :
  Sweep.itinerary s = [] -> Sweep.no_stale s.
Proof.
  unfold Sweep.itinerary. intro Empty. apply map_eq_nil in Empty.
  pose proof (Sweep.generated_plan_only_marks_stale_open_roots s) as Marks.
  rewrite Empty in Marks. inversion Marks. apply Sweep.settled_has_no_stale_instances.
Qed.

Theorem accepted_actual_root_begin_has_no_stale_candidates s command after i g capture x root :
  Joined.physical_label command = Some (D.Begin i g capture) ->
  D.get (D.instances (direct s)) i = Some x ->
  D.root_scope x = Some root ->
  X.next Joined.adapter s (X.Lifecycle command) = Some after ->
  X.frame s = X.Idle /\ Sweep.no_stale (direct s).
Proof.
  intros Label Instance Root Accepted.
  destruct (X.accepted_root_begin_requires_an_idle_swept_view Joined.adapter s command after i g capture
    x root Label Instance Root Accepted) as [Idle Empty].
  split; [exact Idle|now apply empty_itinerary_means_already_swept].
Qed.

Lemma close_batch_episode_lookup rows generation members :
  D.get (map (fun '(g, episode) =>
    (g, if D.member g members then D.set_phase episode D.Draining (D.startup_pending episode) else episode)) rows)
    generation =
  option_map (fun episode =>
    if D.member generation members then D.set_phase episode D.Draining (D.startup_pending episode) else episode)
    (D.get rows generation).
Proof.
  induction rows as [|[id episode] rest IH]; [reflexivity|].
  unfold D.get at 1 2. cbn [map find fst].
  destruct (Nat.eqb_spec generation id) as [->|Different].
  - reflexivity.
  - exact IH.
Qed.

Lemma close_batch_frames_no_activation s members :
  SweptDrain.no_activation s ->
  SweptDrain.no_activation (D.close_batch s members).
Proof.
  intros NoActivation generation episode At.
  unfold D.episode_at, D.close_batch in At.
  cbn [D.with_instances D.with_episodes D.episodes] in At.
  rewrite close_batch_episode_lookup in At.
  destruct (D.get (D.episodes s) generation) as [prior|] eqn:Prior; [|discriminate].
  cbn [option_map] in At. destruct (D.member generation members); injection At as <-.
  - reflexivity.
  - exact (NoActivation generation prior Prior).
Qed.

Lemma replay_sweep_marks_frames_no_activation s marks after :
  SweptDrain.no_activation s ->
  Sweep.direct_replay s marks = Some after ->
  SweptDrain.no_activation after.
Proof.
  revert s. induction marks as [|[root closed] rest IH]; intros s NoActivation Accepted;
    cbn [Sweep.direct_replay] in Accepted.
  - now injection Accepted as <-.
  - destruct (D.next s (D.Close root closed)) as [middle|] eqn:Step; [|discriminate].
    cbn [D.then_check] in Accepted.
    apply D.atomic_close_checks_exact_tree in Step as [_ ->].
    exact (IH _ (close_batch_frames_no_activation s _ NoActivation) Accepted).
Qed.

Lemma replay_sweep_marks_frames_routing s marks after :
  Sweep.direct_replay s marks = Some after ->
  D.routing_state after = D.routing_state s.
Proof.
  revert s. induction marks as [|[root closed] rest IH]; intros s Accepted;
    cbn [Sweep.direct_replay] in Accepted.
  - now injection Accepted as <-.
  - destruct (D.next s (D.Close root closed)) as [middle|] eqn:Step; [|discriminate].
    cbn [D.then_check] in Accepted.
    rewrite (IH _ Accepted).
    now apply D.atomic_close_checks_exact_tree in Step as [_ ->].
Qed.

Lemma first_close_requires_no_route_batch s root members after :
  D.next s (D.Close root members) = Some after ->
  D.active_batch (D.routing_state s) = None.
Proof.
  cbn [D.next]. destruct (D.active_batch (D.routing_state s)); [discriminate|reflexivity].
Qed.

(** For a real nonempty sweep the accepted Close itself establishes route
    batch idleness. Absence of an in-progress activation is the only extra
    direct boundary premise. *)
Theorem completed_checked_sweep_supplies_fair_handoff
    s started commands before reported entered events before_end after :
  X.next Joined.adapter s X.StartSweep = Some started ->
  X.run Joined.adapter started (map X.Lifecycle commands) = Some before ->
  X.frame before = X.Pending (X.Closed reported) ->
  X.next Joined.adapter before (X.VisibilityBegin (X.Closed reported)) = Some entered ->
  X.run Joined.adapter entered (map X.inside_command events) = Some before_end ->
  X.next Joined.adapter before_end X.VisibilityEnd = Some after ->
  SweptDrain.no_activation (direct s) ->
  X.frame after = X.Idle /\ SweptDrain.boundary (direct after).
Proof.
  intros Started Commands Pending Entered Events End NoActivation.
  destruct (completed_checked_sweep_establishes_idle_and_no_stale _ _ _ _ _ _ _ _ _
    Started Commands Pending Entered Events End) as (Idle & _ & NoStale).
  split; [exact Idle|]. split; [exact NoStale|].
  rewrite (visibility_cut_keeps_actual_direct_state _ _ _ _ _ _ Entered Events End).
  destruct (X.accepted_sweep_consumes_exact_recomputed_roots _ _ _ _ _ _
    Started Commands Pending) as (marks & Labels & Itinerary & _).
  pose proof (closing_word_projects_actual_direct_run _ _ _ _ Labels Commands) as Physical.
  rewrite (X.sweep_origin_preserves_base _ _ _ Started) in Physical.
  split; [exact (replay_sweep_marks_frames_no_activation _ _ _ NoActivation Physical)|].
  rewrite (replay_sweep_marks_frames_routing _ _ _ Physical).
  destruct marks as [|[root closed] rest].
  - change ([] = Sweep.itinerary (direct s)) in Itinerary.
    unfold X.next in Started. destruct (X.frame s) as [|root rest seen|cue|[|event remaining] [[id draft]|]]; try discriminate.
    change ((match Sweep.itinerary (direct s) with
      | [] => None
      | root :: rest => Some (X.reopen s (X.Closing root rest []))
      end) = Some started) in Started.
    now rewrite <- Itinerary in Started.
  - cbn [Sweep.direct_replay] in Physical.
    destruct (D.next (direct s) (D.Close root closed)) as [middle|] eqn:Step;
      [|discriminate].
    exact (first_close_requires_no_route_batch _ _ _ _ Step).
Qed.

(** At a pump handoff either the next sweep is empty, or the accepted
    close word and the closed visibility cut explain the reached state.
    The empty case explicitly checks the direct route batch. *)
Definition witnessed_handoff (after : Timeline) : Prop :=
  (X.frame after = X.Idle /\
    Sweep.itinerary (direct after) = [] /\
    SweptDrain.no_activation (direct after) /\
    D.active_batch (D.routing_state (direct after)) = None) \/
  exists s started commands before reported entered events before_end,
    X.next Joined.adapter s X.StartSweep = Some started /\
    X.run Joined.adapter started (map X.Lifecycle commands) = Some before /\
    X.frame before = X.Pending (X.Closed reported) /\
    X.next Joined.adapter before (X.VisibilityBegin (X.Closed reported)) = Some entered /\
    X.run Joined.adapter entered (map X.inside_command events) = Some before_end /\
    X.next Joined.adapter before_end X.VisibilityEnd = Some after /\
    SweptDrain.no_activation (direct s).

Theorem witnessed_handoff_is_swept after :
  witnessed_handoff after -> X.frame after = X.Idle /\ SweptDrain.boundary (direct after).
Proof.
  intros [(Idle & Empty & NoActivation & NoRoute) |
    (s & started & commands & before & reported & entered & events & before_end &
     Started & Commands & Pending & Entered & Events & End & NoActivation)].
  - split; [exact Idle|]. split; [now apply empty_itinerary_means_already_swept|now split].
  - exact (completed_checked_sweep_supplies_fair_handoff _ _ _ _ _ _ _ _ _
      Started Commands Pending Entered Events End NoActivation).
Qed.

(** An empty stale itinerary and an Idle visibility frame alone allow a
    started activation. No retirement or completion can be inferred from
    those two observations. *)
Example idle_swept_prefix_can_wait_on_activation :
  option_map (fun s =>
    (X.frame s, Sweep.itinerary (direct s),
      option_map D.activating (D.episode_at (direct s) 0),
      match X.next Joined.adapter s (X.Lifecycle J.JointComplete) with
      | None => true
      | Some _ => false
      end))
    (X.run Joined.adapter Joined.initial
      [X.Lifecycle (J.Declare 0 (D.declaration 0 [] [] []) []);
       X.Lifecycle (J.Lifecycle (D.Root 0 0 0));
       X.Lifecycle (J.Lifecycle (D.Begin 0 0 []))]) =
  Some (X.Idle, [], Some true, true).
Proof. vm_compute. reflexivity. Qed.

End CheckedSweepBoundary.
Print Assumptions CheckedSweepBoundary.accepted_closing_frames_reach_actual_scheduler_fixed_point.
Print Assumptions CheckedSweepBoundary.completed_checked_sweep_establishes_idle_and_no_stale.
Print Assumptions CheckedSweepBoundary.empty_itinerary_means_already_swept.
Print Assumptions CheckedSweepBoundary.completed_checked_sweep_supplies_fair_handoff.
Print Assumptions CheckedSweepBoundary.idle_swept_prefix_can_wait_on_activation.
Print Assumptions CheckedSweepBoundary.witnessed_handoff_is_swept.
Print Assumptions CheckedSweepBoundary.accepted_actual_root_begin_has_no_stale_candidates.
