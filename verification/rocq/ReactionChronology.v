(** The chronological checker uses the actual attachment capture and the
    augmented retirement graph when it plans and verifies a visibility sweep. *)
From Stdlib Require Import List Bool PeanoNat Permutation.
Require JointLifecycle ChronologicalBucketCut SchedulerSweep ReactionReplay ReactionStartupReplay.
Import ListNotations JointLifecycle ReactionReplay ReactionStartupReplay SchedulerSweep JointReplay.

Module ReactionChron.
Import ChronologicalBucketCut.
Local Abbreviation Timeline := (@ChronologicalBucket.State ReactionCheck.State).
Local Abbreviation Command := (@ChronologicalBucket.Command ReactionCheck.Command).

Definition exact_tree s generation :=
  let d := ReactionCheck.direct s in
  ReactionCheck.close_generations s (S (length (D.episodes d)) * S (length (D.instances d))) [generation] [].
Definition mark s members :=
  ReactionCheck.with_joined s
    (ReactionCheck.replace_direct (ReactionCheck.joined s) (ReactionCheck.mark_batch s members)).
Definition schedule :=
  StatefulSweep.schedule ReactionCheck.direct ReactionCheck.current exact_tree mark.
Definition augmented_roots :=
  StatefulSweep.itinerary ReactionCheck.direct ReactionCheck.current exact_tree mark.
Definition sweep_roots s :=
  if D.nonempty (ReactionCheck.attachments s)
  then augmented_roots s
  else Some (Sweep.itinerary (ReactionCheck.direct s)).

Definition label command :=
  match command with
  | ReactionCheck.Ordinary raw => ChronologicalReplay.physical_label raw
  | _ => None
  end.
Definition complete_command command :=
  match command with
  | ReactionCheck.Ordinary raw => ChronologicalReplay.physical_complete raw
  | _ => false
  end.
Definition own actor token coordinate authority :=
  ReactionCheck.Ordinary (ChronologicalReplay.physical_own actor token coordinate authority).
Definition provide actor output :=
  ReactionCheck.Ordinary (ChronologicalReplay.physical_provide actor output).
Definition can_watch s actor lane authority :=
  ChronologicalReplay.can_watch (ReactionCheck.joined s) actor lane authority.

Definition guarded_step s command :=
  match command with
  | ReactionCheck.Ordinary (JointReplay.Lifecycle (D.Begin instance _ _)) =>
      match ReactionCheck.attached_instance s instance with
      | Some _ =>
          match sweep_roots s with
          | Some [] => ReactionStartup.next s command
          | _ => None
          end
      | None => ReactionStartup.next s command
      end
  | _ => ReactionStartup.next s command
  end.

Definition adapter : @ChronologicalBucket.Adapter ReactionCheck.State ReactionCheck.Command :=
  ChronologicalBucket.policy_adapter ReactionCheck.initial ReactionCheck.direct guarded_step
    label complete_command own provide can_watch ReactionCheck.current sweep_roots.
Definition initial : Timeline := ChronologicalBucket.initial adapter.
Definition next : Timeline -> Command -> option Timeline := ChronologicalBucket.next adapter.
Definition replay_one := ChronologicalBucket.replay_one adapter.

Theorem chronology_resumes_attachment_only_after_complete_sweep
    s after instance generation view a :
  ReactionCheck.attached_instance (ChronologicalBucket.base s) instance = Some a ->
  next s (ChronologicalBucket.Lifecycle
    (ReactionCheck.Ordinary (JointReplay.Lifecycle (D.Begin instance generation view)))) = Some after ->
  ChronologicalBucket.frame s = ChronologicalBucket.Idle /\
  sweep_roots (ChronologicalBucket.base s) = Some [].
Proof.
  intros Attached Accepted. unfold next, ChronologicalBucket.next in Accepted.
  destruct (ChronologicalBucket.frame s) as [|root rest seen|cut|events retiring] eqn:Frame;
    cbn [adapter ChronologicalBucket.physical_label
      label ChronologicalReplay.physical_label] in Accepted; try discriminate.
  - destruct (ChronologicalBucket.physical_guard _ _ _ _); [|discriminate].
    cbn [adapter ChronologicalBucket.physical_step guarded_step] in Accepted.
    rewrite Attached in Accepted.
    destruct (sweep_roots (ChronologicalBucket.base s)) as [[|head tail]|] eqn:Sweep;
      cbn [D.then_check] in Accepted; try discriminate.
    split; reflexivity.
  - destruct events, retiring as [[id draft]|]; discriminate.
Qed.

Theorem accepted_augmented_plan_marks_and_stabilizes_exact_reaction_order s after moves :
  schedule s = Some (after, moves) ->
  StatefulSweep.Marking ReactionCheck.direct ReactionCheck.current exact_tree mark s moves after /\
  forall instance, In instance (Sweep.order (ReactionCheck.direct s)) ->
    StatefulSweep.stale ReactionCheck.direct ReactionCheck.current after instance = None.
Proof. apply StatefulSweep.accepted_schedule_marks_and_stabilizes_original_order. Qed.

Theorem chronology_attachment_begin_excludes_stale_instances s after instance generation view a :
  ReactionCheck.attached_instance (ChronologicalBucket.base s) instance = Some a ->
  next s (ChronologicalBucket.Lifecycle
    (ReactionCheck.Ordinary (JointReplay.Lifecycle (D.Begin instance generation view)))) = Some after ->
  forall other, In other (Sweep.order (ReactionCheck.direct (ChronologicalBucket.base s))) ->
    StatefulSweep.stale ReactionCheck.direct ReactionCheck.current (ChronologicalBucket.base s) other = None.
Proof.
  intros Attached Accepted.
  destruct (chronology_resumes_attachment_only_after_complete_sweep _ _ _ _ _ _ Attached Accepted)
    as [_ Empty].
  assert (D.nonempty (ReactionCheck.attachments (ChronologicalBucket.base s)) = true) as Occupied.
  { unfold ReactionCheck.attached_instance in Attached.
    now destruct (ReactionCheck.attachments (ChronologicalBucket.base s)). }
  unfold sweep_roots in Empty. rewrite Occupied in Empty.
  unfold augmented_roots, StatefulSweep.itinerary, StatefulSweep.plan in Empty.
  fold schedule in Empty.
  destruct (schedule (ChronologicalBucket.base s)) as [[stable moves]|] eqn:Plan;
    cbn [option_map] in Empty; [|discriminate].
  injection Empty as NoMoves. apply map_eq_nil in NoMoves. subst moves.
  destruct (accepted_augmented_plan_marks_and_stabilizes_exact_reaction_order _ _ _ Plan)
    as [Marked Stable].
  assert (stable = ChronologicalBucket.base s) by now inversion Marked.
  now subst stable.
Qed.

Theorem accepted_attachment_aware_close_has_exact_augmented_marks s root reported after :
  D.nonempty (ReactionCheck.attachments s) = true ->
  ReactionStartup.next s (ReactionCheck.Ordinary (JointReplay.Lifecycle (D.Close root reported))) = Some after ->
  exists computed, exact_tree s root = Some computed /\
    Permutation reported computed /\ ReactionCheck.direct after = ReactionCheck.mark_batch s computed.
Proof.
  cbn [ReactionStartup.next ReactionStartup.startup_actor ReactionCheck.next ReactionCheck.ordinary].
  intros Occupied. rewrite Occupied. intro Accepted.
  apply ReactionCheck.checked_custom_projects_direct in Accepted.
  unfold ReactionCheck.close_generation in Accepted.
  destruct (D.episode_at (ReactionCheck.direct s) root) as [episode|]; cbn [D.then_check] in Accepted;
    [|discriminate].
  fold (exact_tree s root) in Accepted. destruct (exact_tree s root) as [computed|] eqn:Exact;
    cbn [D.then_check] in Accepted; [|discriminate].
  apply D.guarded_accept in Accepted as [Guard Marks].
  apply andb_true_iff in Guard as [_ Same]. apply D.equal_set_spec in Same as (_ & _ & Membership).
  exists computed. now repeat split.
Qed.

Theorem accepted_reaction_sweep_consumes_its_actual_plan s started commands before reported :
  next s ChronologicalBucket.StartSweep = Some started ->
  ChronologicalBucket.run adapter started (map ChronologicalBucket.Lifecycle commands) = Some before ->
  ChronologicalBucket.frame before = ChronologicalBucket.Pending (ChronologicalBucket.Closed reported) ->
  exists roots marks,
    sweep_roots (ChronologicalBucket.base s) = Some roots /\
    ChronologicalBucket.close_marks adapter commands = Some marks /\
    map fst marks = roots /\ reported = concat (map snd marks).
Proof.
  intros Origin Run Boundary.
  pose proof (ChronologicalBucket.accepted_sweep_consumes_exact_recomputed_roots _ _ _ _ _ _ Origin Run Boundary)
    as (marks & Recognized & Roots & Report).
  assert (exists roots, sweep_roots (ChronologicalBucket.base s) = Some roots) as Computed.
  { unfold next, ChronologicalBucket.next in Origin.
    destruct (ChronologicalBucket.frame s) as [|root rest seen|cue|[|event pending] [[id draft]|]];
      try discriminate.
    change (match sweep_roots (ChronologicalBucket.base s) with
       | Some (root :: rest) => Some (ChronologicalBucket.reopen s (ChronologicalBucket.Closing root rest []))
       | _ => None
       end = Some started) in Origin.
    destruct (sweep_roots (ChronologicalBucket.base s)) as [[|root rest]|] eqn:Plan;
      try discriminate. eauto. }
  destruct Computed as [roots Plan].
  change (map fst marks =
    match sweep_roots (ChronologicalBucket.base s) with Some roots => roots | None => [] end) in Roots.
  rewrite Plan in Roots. now exists roots, marks.
Qed.
End ReactionChron.

Print Assumptions ReactionChron.accepted_augmented_plan_marks_and_stabilizes_exact_reaction_order.
Print Assumptions ReactionChron.accepted_attachment_aware_close_has_exact_augmented_marks.
Print Assumptions ReactionChron.accepted_reaction_sweep_consumes_its_actual_plan.
Print Assumptions ReactionChron.chronology_resumes_attachment_only_after_complete_sweep.
Print Assumptions ReactionChron.chronology_attachment_begin_excludes_stale_instances.
