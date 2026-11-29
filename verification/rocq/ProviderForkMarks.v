(** Source evidence for a nested local fork inside an admitted provider
    method. Provider calls have no registry entry. The live link to a
    consumed, named provider work ticket distinguishes this source profile
    from a local child that happens to have the same synthetic call row.
    Authorship of the supplied provider occurrence and path is a host premise. *)
From Stdlib Require Import List Bool PeanoNat.
Require JointLifecycle DirectLifecycle JointDirectProjection DirectTableDomain
  OrderedSourceMarks OrderedWitnessAuthority SourceScopeRefinement SourceForkMarks.

Module ProviderFork.

Local Notation work_at := JointLifecycle.JointReplay.work_of.
Local Notation lifecycle := JointLifecycle.JointReplay.lifecycle.
Local Notation linkage := JointLifecycle.JointReplay.linkage.
Local Notation next := JointLifecycle.JointReplay.next.
Local Notation direct := JointLifecycle.JointReplay.direct.
Local Notation child_link := SourceScopeRefinement.SourceFork.child_link.

Record Origin := origin {
  caller : nat;
  caller_work : nat;
  lane : nat;
  generation : nat
}.

Definition provider_scope_origin (source : Origin) :=
  SourceScopeRefinement.SourceFork.origin (generation source) (generation source) 0.

Definition consumed_work (source : Origin) :=
  JointLifecycle.JointReplay.work (lane source) (generation source) None true.

Definition link_eq : forall a b : nat * nat, {a = b} + {a <> b}.
Proof. decide equality; apply Nat.eq_dec. Defined.

Definition work_eq : forall a b : JointLifecycle.JointReplay.Work, {a = b} + {a <> b}.
Proof. repeat first [apply Nat.eq_dec | apply Bool.bool_dec | decide equality]. Defined.

Definition live_authority s provider (source : Origin) :=
  InvocationReplay.Checker.lookup_matches link_eq (child_link (lifecycle s) provider)
    (caller source, caller_work source) &&
  InvocationReplay.Checker.lookup_matches work_eq
    (work_at (linkage (lifecycle s)) (caller source) (caller_work source)) (consumed_work source).

Lemma live_authority_exact s provider source :
  live_authority s provider source = true <->
  child_link (lifecycle s) provider = Some (caller source, caller_work source) /\
  work_at (linkage (lifecycle s)) (caller source) (caller_work source) = Some (consumed_work source).
Proof.
  unfold live_authority. now rewrite andb_true_iff, !InvocationReplay.Checker.lookup_matches_spec.
Qed.

Lemma accepted_provider_call_establishes_live_authority before admitted source provider pins :
  next before (JointLifecycle.JointReplay.Lifecycle
    (DirectLifecycle.DirectReplay.ProviderCall (caller source) (caller_work source) provider
       (lane source) (generation source) pins)) = Some admitted ->
  live_authority admitted provider source = true.
Proof.
  intro Accepted. apply JointLifecycle.JointReplay.accepted_ordered_projection in Accepted as [Life _].
  cbn [JointLifecycle.JointReplay.lifecycle_projection JointLifecycle.JointReplay.plain_command] in Life.
  apply JointLifecycle.JointReplay.joint_provider_call_links_running_caller_work in Life
    as (view & status & _ & _ & _ & _ & Linked & Work).
  now apply live_authority_exact.
Qed.

Section Authored.
Context {Script Range : Type}.
Context (script_eq : forall a b : Script, {a = b} + {a <> b}).
Context (range_eq : forall a b : Range, {a = b} + {a <> b}).

Definition marked_provider_fork before source
    (anchor : @SourceForkMarks.MarkedFork.Anchor Script Range)
    (event : @SourceForkMarks.MarkedFork.Mark Script Range) :=
  if live_authority before (SourceForkMarks.MarkedFork.expected_parent anchor) source &&
     InvocationReplay.Checker.matches OrderedSourceMarks.MarkedOrdered.origin_eq
       (SourceForkMarks.MarkedFork.expected_origin anchor) (provider_scope_origin source)
  then SourceForkMarks.MarkedFork.marked_fork script_eq range_eq before anchor event
  else None.

Theorem marked_provider_fork_erases before source anchor event after :
  marked_provider_fork before source anchor event = Some after <->
  child_link (lifecycle before) (SourceForkMarks.MarkedFork.expected_parent anchor) =
    Some (caller source, caller_work source) /\
  work_at (linkage (lifecycle before)) (caller source) (caller_work source) = Some (consumed_work source) /\
  SourceForkMarks.MarkedFork.expected_origin anchor = provider_scope_origin source /\
  SourceForkMarks.MarkedFork.marked_fork script_eq range_eq before anchor event = Some after.
Proof.
  unfold marked_provider_fork.
  remember (_ && _) as guard eqn:Guard.
  assert (Checked : guard = true <->
    child_link (lifecycle before) (SourceForkMarks.MarkedFork.expected_parent anchor) =
      Some (caller source, caller_work source) /\
    work_at (linkage (lifecycle before)) (caller source) (caller_work source) = Some (consumed_work source) /\
    SourceForkMarks.MarkedFork.expected_origin anchor = provider_scope_origin source).
  { rewrite Guard, andb_true_iff, live_authority_exact, InvocationReplay.Checker.matches_spec. tauto. }
  destruct guard; split.
  - intros Fork. pose proof (proj1 Checked eq_refl) as (Linked & Work & Origin). auto.
  - tauto.
  - discriminate.
  - intros (Linked & Work & Origin & _).
    assert (false = true) by (apply Checked; auto). discriminate.
Qed.

Corollary wrong_provider_generation_refuses before source anchor event actual :
  work_at (linkage (lifecycle before)) (caller source) (caller_work source) =
    Some (JointLifecycle.JointReplay.work (lane source) actual None true) ->
  actual <> generation source ->
  marked_provider_fork before source anchor event = None.
Proof.
  intros Live Different. destruct (marked_provider_fork before source anchor event) as [after|] eqn:Accepted;
    [|reflexivity].
  apply marked_provider_fork_erases in Accepted as (_ & Consumed & _).
  unfold consumed_work in Consumed. rewrite Live in Consumed. now inversion Consumed.
Qed.

Lemma accepted_provider_call_history before admitted source provider pins :
  next before (JointLifecycle.JointReplay.Lifecycle
    (DirectLifecycle.DirectReplay.ProviderCall (caller source) (caller_work source) provider
       (lane source) (generation source) pins)) = Some admitted ->
  exists call,
    OrderedWitnessAuthority.OrderedWitness.historically_admitted (direct admitted) provider /\
    OrderedWitnessAuthority.OrderedWitness.pending (direct admitted) provider = Some call /\
    DirectLifecycle.DirectReplay.handler_owner call = generation source /\
    DirectLifecycle.DirectReplay.registry_generation call = generation source.
Proof.
  intro Accepted.
  apply JointDirectProjection.DirectProjection.combined_step_keeps_exact_direct_state in Accepted.
  cbn [JointDirectProjection.DirectProjection.direct_label JointLifecycle.JointReplay.plain_command
    JointDirectProjection.DirectProjection.labeled_step] in Accepted.
  assert (Used : OrderedWitnessAuthority.OrderedWitness.historically_admitted (direct admitted) provider).
  { pose proof Accepted as Fresh.
    DirectTableDomain.DirectTableKeys.expose_direct_write (direct before) Fresh.
    cbn [OrderedWitnessAuthority.OrderedWitness.historically_admitted
      DirectLifecycle.DirectReplay.add_call DirectLifecycle.DirectReplay.used_calls]. now left. }
  apply DirectLifecycle.DirectReplay.provider_call_admits_exact_provider_view in Accepted
    as (outer & episode & _ & _ & _ & _ & _ & _ & _ & Call & _).
  eexists. split; [exact Used|]. split; [exact Call|]. now split.
Qed.

(** Real admitted operation + accepted travel + exact marked local fork.
    The result uses the original physical provider call row, including its
    captured view. The declaration/member and authored path provenance
    remain independent host evidence. *)
Theorem marked_provider_fork_keeps_original_provider_call
    selected admitted before source anchor event forked pins prefix :
  next selected (JointLifecycle.JointReplay.Lifecycle
    (DirectLifecycle.DirectReplay.ProviderCall (caller source) (caller_work source)
       (SourceForkMarks.MarkedFork.expected_parent anchor) (lane source) (generation source) pins)) =
    Some admitted ->
  JointLifecycle.JointReplay.AcceptedTrace admitted prefix before ->
  marked_provider_fork before source anchor event = Some forked ->
  exists call,
    OrderedWitnessAuthority.OrderedWitness.pending (direct admitted)
      (SourceForkMarks.MarkedFork.expected_parent anchor) = Some call /\
    OrderedWitnessAuthority.OrderedWitness.pending (direct before)
      (SourceForkMarks.MarkedFork.expected_parent anchor) = Some call /\
    DirectLifecycle.DirectReplay.handler_owner call = generation source /\
    DirectLifecycle.DirectReplay.registry_generation call = generation source /\
    child_link (lifecycle forked) (SourceForkMarks.MarkedFork.observed_child event) =
      Some (SourceForkMarks.MarkedFork.expected_parent anchor, SourceForkMarks.MarkedFork.observed_work event).
Proof.
  intros Admitted Prefix Marked.
  destruct (accepted_provider_call_history _ _ _ _ _ Admitted)
    as (original & Used & Recorded & Owner & Registry).
  apply marked_provider_fork_erases in Marked as (_ & _ & _ & Fork).
  apply SourceForkMarks.MarkedFork.marked_fork_erases_to_source_fork in Fork as [_ Source].
  apply SourceScopeRefinement.SourceFork.accepted_source_fork_uses_exact_parent in Source
    as ((pending & At & _ & _ & _) & _ & _ & Linked).
  destruct (OrderedWitnessAuthority.OrderedWitness.accepted_trace_preserves_call_history _ _ _ _ Prefix Used)
    as [_ Back].
  pose proof (Back pending At) as Same.
  rewrite Recorded in Same. injection Same as <-.
  exists original. repeat split; assumption.
Qed.

Corollary marked_provider_fork_preserves_nested_work_until_child_ack before source anchor event forked word after :
  marked_provider_fork before source anchor event = Some forked ->
  JointLifecycle.JointReplay.AcceptedTrace forked word after ->
  ~ In (SourceScopeRefinement.SourceFork.outer_ack (SourceForkMarks.MarkedFork.observed_child event)) word ->
  child_link (lifecycle after) (SourceForkMarks.MarkedFork.observed_child event) =
    Some (SourceForkMarks.MarkedFork.expected_parent anchor, SourceForkMarks.MarkedFork.observed_work event) /\
  next after (JointLifecycle.JointReplay.Local (SourceForkMarks.MarkedFork.expected_parent anchor)
    (InvocationLifetime.Invocation.FinishWork (SourceForkMarks.MarkedFork.observed_work event))) = None.
Proof.
  intros Accepted Trace NoAck.
  apply marked_provider_fork_erases in Accepted as (_ & _ & _ & Fork).
  eapply SourceForkMarks.MarkedFork.marked_fork_preserves_exact_parent_work_until_outer_ack; eassumption.
Qed.
End Authored.
End ProviderFork.

Print Assumptions ProviderFork.accepted_provider_call_establishes_live_authority.
Print Assumptions ProviderFork.marked_provider_fork_erases.
Print Assumptions ProviderFork.wrong_provider_generation_refuses.
Print Assumptions ProviderFork.marked_provider_fork_keeps_original_provider_call.
Print Assumptions ProviderFork.marked_provider_fork_preserves_nested_work_until_child_ack.
