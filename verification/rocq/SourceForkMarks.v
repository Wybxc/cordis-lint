(** Attach host-authenticated authored paths to existing local-scope forks.
    The host identifies the selected call and independently observes the
    authored path. The checker verifies both marks agree before delegating to
    the actual source authority and joint transition. *)
From Stdlib Require Import List Bool PeanoNat.
Require OrderedSourceMarks OrderedWitnessAuthority SourceScopeAuthority SourceScopeRefinement.

Module MarkedFork.

Section Mark.
Context {Script Range : Type}.
Context (script_eq : forall a b : Script, {a = b} + {a <> b}).
Context (range_eq : forall a b : Range, {a = b} + {a <> b}).

Record Anchor := anchor {
  expected_parent : nat;
  expected_registration : @OrderedSourceMarks.MarkedOrdered.Site Script Range;
  expected_origin : SourceScopeRefinement.SourceFork.Origin;
  expected_path : @OrderedSourceMarks.MarkedOrdered.Path Script Range;
  authority_word : list SourceScopeAuthority.ScopeWord.Binding;
  authority_receiver : nat
}.

Record Mark := mark {
  observed_parent : nat;
  observed_work : nat;
  observed_child : nat;
  observed_registration : @OrderedSourceMarks.MarkedOrdered.Site Script Range;
  observed_origin : SourceScopeRefinement.SourceFork.Origin;
  observed_path : @OrderedSourceMarks.MarkedOrdered.Path Script Range
}.

Definition matches (source : Anchor) (event : Mark) : bool :=
  Nat.eqb (observed_parent event) (expected_parent source) &&
  InvocationReplay.Checker.matches OrderedSourceMarks.MarkedOrdered.origin_eq (observed_origin event) (expected_origin source) &&
  InvocationReplay.Checker.matches (OrderedSourceMarks.MarkedOrdered.site_eq script_eq range_eq)
    (observed_registration event) (expected_registration source) &&
  InvocationReplay.Checker.matches (OrderedSourceMarks.MarkedOrdered.path_eq script_eq range_eq) (observed_path event) (expected_path source).

Lemma exact_match source event :
  matches source event = true <->
  observed_parent event = expected_parent source /\
  observed_origin event = expected_origin source /\
  observed_registration event = expected_registration source /\
  observed_path event = expected_path source.
Proof.
  unfold matches. rewrite !andb_true_iff, Nat.eqb_eq, !InvocationReplay.Checker.matches_spec. tauto.
Qed.

Definition marked_fork before source event :=
  if matches source event then
    SourceScopeRefinement.SourceFork.source_fork before (observed_parent event) (observed_work event) (observed_child event)
      (expected_origin source) (authority_word source) (authority_receiver source)
  else None.

Theorem marked_fork_erases_to_source_fork before source event after :
  marked_fork before source event = Some after <->
  matches source event = true /\
  SourceScopeRefinement.SourceFork.source_fork before (expected_parent source) (observed_work event) (observed_child event)
    (expected_origin source) (authority_word source) (authority_receiver source) = Some after.
Proof.
  unfold marked_fork. destruct (matches source event) eqn:Matched.
  - apply exact_match in Matched as [Parent _]. now rewrite Parent.
  - intuition discriminate.
Qed.

Corollary wrong_path_refuses_marked_fork before source event :
  observed_path event <> expected_path source ->
  marked_fork before source event = None.
Proof.
  intros Different. unfold marked_fork. destruct (matches source event) eqn:Matched; [|reflexivity].
  apply exact_match in Matched as (_ & _ & _ & Same). contradiction.
Qed.

Corollary wrong_parent_refuses_marked_fork before source event :
  observed_parent event <> expected_parent source ->
  marked_fork before source event = None.
Proof.
  intros Different. unfold marked_fork. destruct (matches source event) eqn:Matched; [|reflexivity].
  apply exact_match in Matched as (Same & _). contradiction.
Qed.

Theorem marked_fork_preserves_exact_parent_work_until_outer_ack
    before source event forked word after :
  marked_fork before source event = Some forked ->
  JointLifecycle.JointReplay.AcceptedTrace forked word after ->
  ~ List.In (SourceScopeRefinement.SourceFork.outer_ack (observed_child event)) word ->
  SourceScopeRefinement.SourceFork.child_link (JointLifecycle.JointReplay.lifecycle after) (observed_child event) =
    Some (expected_parent source, observed_work event) /\
  JointLifecycle.JointReplay.next after (JointLifecycle.JointReplay.Local (expected_parent source) (InvocationLifetime.Invocation.FinishWork (observed_work event))) = None.
Proof.
  intros Accepted Trace NoAck.
  apply marked_fork_erases_to_source_fork in Accepted as [_ Fork].
  eapply SourceScopeRefinement.SourceFork.source_fork_link_and_parent_work_survive_until_outer_ack; eassumption.
Qed.

(** An actual CallEvent prefix is independently sufficient to certify that
    the still-pending parent was selected with this real registration.
    Mere equality of the call row's coordinates is weaker: local children
    can also carry token zero. *)
Theorem marked_fork_keeps_original_selected_call
    selected admitted before source event forked batch request pins word :
  DirectLifecycle.DirectReplay.active_batch (DirectLifecycle.DirectReplay.routing_state (JointLifecycle.JointReplay.direct selected)) = Some batch ->
  JointLifecycle.JointReplay.next selected (JointLifecycle.JointReplay.Lifecycle (DirectLifecycle.DirectReplay.CallEvent request (expected_parent source)
    (SourceScopeRefinement.SourceFork.source_owner (expected_origin source)) (SourceScopeRefinement.SourceFork.source_registry (expected_origin source))
    (SourceScopeRefinement.SourceFork.source_registration (expected_origin source)) pins)) = Some admitted ->
  JointLifecycle.JointReplay.AcceptedTrace admitted word before ->
  marked_fork before source event = Some forked ->
  exists call episode item lane,
    DirectLifecycle.DirectReplay.episode_at (JointLifecycle.JointReplay.direct selected) (SourceScopeRefinement.SourceFork.source_owner (expected_origin source)) = Some episode /\
    DirectLifecycle.DirectReplay.get (DirectLifecycle.DirectReplay.journal episode) (SourceScopeRefinement.SourceFork.source_registration (expected_origin source)) = Some item /\
    DirectLifecycle.DirectReplay.kind item = DirectLifecycle.DirectReplay.Registry /\ DirectLifecycle.DirectReplay.binding item = Some (lane, SourceScopeRefinement.SourceFork.source_registry (expected_origin source)) /\
    OrderedWitnessAuthority.OrderedWitness.pending (JointLifecycle.JointReplay.direct admitted) (expected_parent source) = Some call /\
    OrderedWitnessAuthority.OrderedWitness.pending (JointLifecycle.JointReplay.direct before) (expected_parent source) = Some call /\
    SourceScopeRefinement.SourceFork.child_link (JointLifecycle.JointReplay.lifecycle forked) (observed_child event) =
      Some (expected_parent source, observed_work event).
Proof.
  intros Batch Selected History Marked.
  apply marked_fork_erases_to_source_fork in Marked as [_ Fork].
  apply SourceScopeRefinement.SourceFork.accepted_source_fork_uses_exact_parent in Fork as
    ((pending & At & _ & _ & _) & _ & _ & Linked).
  destruct (OrderedWitnessAuthority.OrderedWitness.accepted_admission_has_owned_registration _ _ _ _ _ _ _ _ _ Batch Selected)
    as (_ & _ & episode & item & lane & call & _ & _ & _ & _ & _ &
      Episode & Item & Kind & Binding & Used & Original & _).
  destruct (OrderedWitnessAuthority.OrderedWitness.accepted_trace_preserves_call_history _ _ _ _ History Used) as [_ Back].
  pose proof (Back pending At) as Same. rewrite Original in Same. injection Same as <-.
  exists call, episode, item, lane. repeat split; assumption.
Qed.
End Mark.
End MarkedFork.

Print Assumptions MarkedFork.marked_fork_erases_to_source_fork.
Print Assumptions MarkedFork.wrong_path_refuses_marked_fork.
Print Assumptions MarkedFork.wrong_parent_refuses_marked_fork.
Print Assumptions MarkedFork.marked_fork_preserves_exact_parent_work_until_outer_ack.
Print Assumptions MarkedFork.marked_fork_keeps_original_selected_call.
