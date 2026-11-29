(** An accepted reaction suspension word has the exact direct endpoint
    reached by the computed sweep, while the actual Joined ledgers advance. *)
From Stdlib Require Import List Bool PeanoNat.
Require ChronologicalBucketCut SchedulerSweep JointLifecycle ReactionReplay ReactionStartupReplay ReactionChronology.
Import ListNotations ChronologicalBucketCut SchedulerSweep JointLifecycle JointReplay
  ReactionReplay ReactionStartupReplay ReactionChronology.

Module ReactionSweepProjection.
Local Abbreviation direct s := (ReactionCheck.direct s).
Local Abbreviation rows s := (ReactionCheck.attachments s).
Definition same_control first second :=
  direct first = direct second /\ rows first = rows second.

Lemma same_control_current s t e :
  same_control s t -> ReactionCheck.current s e = ReactionCheck.current t e.
Proof.
  intros [Direct Rows]. unfold ReactionCheck.current, ReactionCheck.attached_episode,
    ReactionCheck.attached_instance. now rewrite Direct, Rows.
Qed.

Lemma same_control_children s t g :
  same_control s t -> ReactionCheck.children_of s g = ReactionCheck.children_of t g.
Proof.
  intros [Direct Rows]. unfold ReactionCheck.children_of, ReactionCheck.closes_child,
    ReactionCheck.attached_to, ReactionCheck.attached_instance. now rewrite Direct, Rows.
Qed.

Lemma same_control_close_search s t fuel pending seen :
  same_control s t ->
  ReactionCheck.close_generations s fuel pending seen = ReactionCheck.close_generations t fuel pending seen.
Proof.
  intro Same. pose proof Same as [Direct _].
  revert pending seen. induction fuel as [|fuel IH]; intros [|g rest] seen;
    cbn [ReactionCheck.close_generations]; try reflexivity.
  destruct (D.member g seen); [apply IH|]. rewrite Direct.
  destruct (D.episode_at (direct t) g) as [e|]; [|apply IH].
  destruct (D.open_phase e); [|apply IH].
  rewrite (same_control_children _ _ _ Same). apply IH.
Qed.

Lemma same_control_tree s t g :
  same_control s t -> ReactionChron.exact_tree s g = ReactionChron.exact_tree t g.
Proof.
  intro Same. pose proof Same as [Direct _].
  unfold ReactionChron.exact_tree. rewrite Direct. now apply same_control_close_search.
Qed.

Lemma same_control_mark s t members :
  same_control s t -> same_control (ReactionChron.mark s members) (ReactionChron.mark t members).
Proof.
  intros [Direct Rows]. split; [|exact Rows].
  change (ReactionCheck.mark_batch s members = ReactionCheck.mark_batch t members).
  unfold ReactionCheck.mark_batch, ReactionCheck.attached_to, ReactionCheck.attached_instance.
  now rewrite Direct, Rows.
Qed.

Lemma same_control_stale s t instance :
  same_control s t ->
  StatefulSweep.stale ReactionCheck.direct ReactionCheck.current s instance =
    StatefulSweep.stale ReactionCheck.direct ReactionCheck.current t instance.
Proof.
  intro Same. pose proof Same as [Direct _].
  unfold StatefulSweep.stale. rewrite Direct.
  destruct (D.get (D.instances (direct t)) instance) as [row|]; cbn [D.then_check]; [|reflexivity].
  destruct (D.current_generation row) as [generation|]; cbn [D.then_check]; [|reflexivity].
  destruct (D.episode_at (direct t) generation) as [e|]; cbn [D.then_check]; [|reflexivity].
  now rewrite (same_control_current _ _ _ Same).
Qed.

Definition close_command root members :=
  ReactionCheck.Ordinary (JointReplay.Lifecycle (D.Close root members)).

Lemma accepted_custom_keeps_attachment_rows s command kind candidate after :
  ReactionCheck.checked_custom s command kind candidate = Some after -> rows after = rows s.
Proof.
  unfold ReactionCheck.checked_custom.
  destruct (outside_admission_batch (ReactionCheck.joined s)); cbn [D.then_check]; [|discriminate].
  destruct candidate as [d|]; cbn [D.then_check]; [|discriminate].
  destruct (ReactionCheck.custom_lifecycle (ReactionCheck.joined s) d kind);
    cbn [D.then_check]; [|discriminate].
  destruct (ordered_plan _ _ _), (projection_plan _ _), (observation_plan _ _), (realm_plan _ _),
    (startup_plan _ _) as [[tokens actions]|]; cbn [D.then_check]; try discriminate.
  destruct (execute_startup (startup_ledger (ReactionCheck.joined s)) actions); cbn [D.then_check];
    [now intros [= <-]|discriminate].
Qed.

Lemma actual_close_matches_mark s root reported after :
  D.nonempty (rows s) = true ->
  ReactionStartup.next s (close_command root reported) = Some after ->
  exists computed, ReactionChron.exact_tree s root = Some computed /\
    same_control after (ReactionChron.mark s computed).
Proof.
  intros Occupied Accepted.
  pose proof (ReactionChron.accepted_attachment_aware_close_has_exact_augmented_marks _ _ _ _ Occupied Accepted)
    as (computed & Calculated & _ & Direct).
  exists computed. split; [exact Calculated|]. split; [exact Direct|].
  change (rows after = rows s). eapply accepted_custom_keeps_attachment_rows.
  cbn [close_command ReactionStartup.next ReactionStartup.startup_actor ReactionCheck.next ReactionCheck.ordinary]
    in Accepted. rewrite Occupied in Accepted. exact Accepted.
Qed.

Fixpoint close_run s (moves : list Sweep.Close) :=
  match moves with
  | [] => Some s
  | (root, members) :: rest => D.then_check (ReactionStartup.next s (close_command root members))
      (fun accepted => close_run accepted rest)
  end.

Lemma accepted_root_sequence_reaches_exact_marked_projection planned moves planned_end :
  StatefulSweep.Marking ReactionCheck.direct ReactionCheck.current ReactionChron.exact_tree ReactionChron.mark
    planned moves planned_end ->
  forall s reports after,
    same_control s planned -> D.nonempty (rows s) = true ->
    map fst reports = map fst moves -> close_run s reports = Some after ->
    same_control after planned_end.
Proof.
  intro Plan.
  induction Plan as [planned|planned instance generation closed rest planned_end Stale Tree Found Tail IH].
  - intros s [|[root reported] reports] after Same Occupied Seq Run; cbn [map] in Seq; [|discriminate].
    cbn [close_run] in Run. congruence.
  - intros s [|[root reported] reports] after Same Occupied Seq Run; cbn [map fst] in Seq; [discriminate|].
    injection Seq as Root Later. subst root. cbn [close_run] in Run.
    destruct (ReactionStartup.next s (close_command generation reported)) as [middle|] eqn:Step;
      cbn [D.then_check] in Run; [|discriminate].
    destruct (actual_close_matches_mark _ _ _ _ Occupied Step) as (computed & Exact & [NextDirect NextRows]).
    assert (computed = closed).
    { rewrite (same_control_tree _ _ _ Same), Tree in Exact. congruence. }
    subst computed. destruct (same_control_mark s planned closed Same) as [SameDirect SameRows].
    eapply (IH middle reports after); try eassumption.
    + split; congruence.
    + change (rows middle = rows s) in NextRows. now rewrite NextRows.
Qed.

Lemma close_label_identifies_actual_receipt command root members :
  ReactionChron.label command = Some (D.Close root members) ->
  command = close_command root members.
Proof.
  destruct command as [raw| |]; try discriminate.
  destruct raw as [event| | | | | | | | | | | | | | | | | | | | | | | | | ]; try discriminate.
  - destruct event; try discriminate. intros [= <- <-]. reflexivity.
  - cbn [ReactionChron.label ChronologicalReplay.physical_label JointReplay.plain_command
      JointReplay.projected_owned_event]. now destruct order_key.
Qed.

Lemma accepted_chronology_close_word_projects_exact_reaction_run first commands last marks :
  ChronologicalBucket.run ReactionChron.adapter first (map ChronologicalBucket.Lifecycle commands) = Some last ->
  ChronologicalBucket.close_marks ReactionChron.adapter commands = Some marks ->
  close_run (ChronologicalBucket.base first) marks = Some (ChronologicalBucket.base last).
Proof.
  revert first marks. induction commands as [|command rest IH]; intros first marks Accepted Names;
    cbn [map ChronologicalBucket.run ChronologicalBucket.close_marks] in *.
  - injection Accepted as <-. injection Names as <-. reflexivity.
  - destruct (ChronologicalBucket.physical_label ReactionChron.adapter command) as [event|] eqn:Label;
      [destruct event|]; try discriminate.
    destruct (ChronologicalBucket.close_marks ReactionChron.adapter rest) as [remaining|] eqn:Next;
      cbn [option_map] in Names; [|discriminate]. injection Names as <-.
    destruct (ChronologicalBucket.next ReactionChron.adapter first (ChronologicalBucket.Lifecycle command)) as [middle|] eqn:Step;
      cbn [D.then_check] in Accepted; [|discriminate].
    pose proof (ChronologicalBucket.accepted_close_keeps_physical_step _ _ _ _ _ _ Label Step) as Real.
    change (ReactionChron.label command = Some (D.Close generation0 newly_closed)) in Label.
    apply close_label_identifies_actual_receipt in Label as ->.
    change (ReactionStartup.next (ChronologicalBucket.base first) (close_command generation0 newly_closed) =
      Some (ChronologicalBucket.base middle)) in Real.
    cbn [close_run]. rewrite Real. eapply IH; [exact Accepted|reflexivity].
Qed.

Theorem accepted_chronological_reaction_sweep_reaches_exact_planned_projection
    s started commands before reported planned plan :
  D.nonempty (rows (ChronologicalBucket.base s)) = true ->
  ReactionChron.schedule (ChronologicalBucket.base s) = Some (planned, plan) ->
  ReactionChron.next s ChronologicalBucket.StartSweep = Some started ->
  ChronologicalBucket.run ReactionChron.adapter started (map ChronologicalBucket.Lifecycle commands) = Some before ->
  ChronologicalBucket.frame before = ChronologicalBucket.Pending (ChronologicalBucket.Closed reported) ->
  same_control (ChronologicalBucket.base before) planned /\
  forall instance, In instance (Sweep.order (direct (ChronologicalBucket.base s))) ->
    StatefulSweep.stale ReactionCheck.direct ReactionCheck.current (ChronologicalBucket.base before) instance = None.
Proof.
  intros Occupied Schedule Started Accepted Boundary.
  pose proof (ReactionChron.accepted_reaction_sweep_consumes_its_actual_plan _ _ _ _ _ Started Accepted Boundary)
    as (roots & marks & Chosen & Parsed & Sequence & Reported).
  change ((if D.nonempty (rows (ChronologicalBucket.base s)) then
    option_map (map fst) (option_map snd (ReactionChron.schedule (ChronologicalBucket.base s)))
    else Some (Sweep.itinerary (direct (ChronologicalBucket.base s)))) = Some roots) in Chosen.
  rewrite Occupied, Schedule in Chosen. injection Chosen as <-.
  pose proof (accepted_chronology_close_word_projects_exact_reaction_run _ _ _ _ Accepted Parsed) as Physical.
  rewrite (ChronologicalBucket.sweep_origin_preserves_base _ _ _ Started) in Physical.
  pose proof (ReactionChron.accepted_augmented_plan_marks_and_stabilizes_exact_reaction_order
    _ _ _ Schedule) as (Planned & Clear).
  assert (same_control (ChronologicalBucket.base before) planned) as Same.
  { eapply accepted_root_sequence_reaches_exact_marked_projection; try eassumption.
    split; reflexivity. }
  split; [exact Same|]. intros instance Present.
  rewrite (same_control_stale _ _ _ Same). now apply Clear.
Qed.
Corollary an_accepted_reaction_sweep_constructs_its_exact_fixed_point
    s started commands before reported :
  D.nonempty (rows (ChronologicalBucket.base s)) = true ->
  ReactionChron.next s ChronologicalBucket.StartSweep = Some started ->
  ChronologicalBucket.run ReactionChron.adapter started (map ChronologicalBucket.Lifecycle commands) = Some before ->
  ChronologicalBucket.frame before = ChronologicalBucket.Pending (ChronologicalBucket.Closed reported) ->
  exists planned plan,
    ReactionChron.schedule (ChronologicalBucket.base s) = Some (planned, plan) /\
    same_control (ChronologicalBucket.base before) planned /\
    forall instance, In instance (Sweep.order (direct (ChronologicalBucket.base s))) ->
      StatefulSweep.stale ReactionCheck.direct ReactionCheck.current (ChronologicalBucket.base before) instance = None.
Proof.
  intros Occupied Started Accepted Boundary.
  pose proof (ReactionChron.accepted_reaction_sweep_consumes_its_actual_plan _ _ _ _ _ Started Accepted Boundary)
    as (roots & marks & Chosen & Parsed & Sequence & Reported).
  change ((if D.nonempty (rows (ChronologicalBucket.base s)) then
    option_map (map fst) (option_map snd (ReactionChron.schedule (ChronologicalBucket.base s)))
    else Some (Sweep.itinerary (direct (ChronologicalBucket.base s)))) = Some roots) in Chosen.
  rewrite Occupied in Chosen.
  destruct (ReactionChron.schedule (ChronologicalBucket.base s)) as [[planned plan]|] eqn:Schedule;
    [|discriminate].
  exists planned, plan. split; [reflexivity|].
  eapply accepted_chronological_reaction_sweep_reaches_exact_planned_projection; eassumption.
Qed.

End ReactionSweepProjection.

Print Assumptions ReactionSweepProjection.accepted_root_sequence_reaches_exact_marked_projection.
Print Assumptions ReactionSweepProjection.accepted_chronological_reaction_sweep_reaches_exact_planned_projection.

Print Assumptions ReactionSweepProjection.an_accepted_reaction_sweep_constructs_its_exact_fixed_point.
