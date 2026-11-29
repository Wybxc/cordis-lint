(** Connect a checked source authority path to the Joint transition it
    authorizes. The host attests the source path and its association with a
    registration. The checker joins that registration to the physical call
    and verifies the parent, ticket, and child transition. *)
From Stdlib Require Import List Bool PeanoNat.
Require Import SourceScopeAuthority JointLifecycle.
Require DirectTableDomain DirectOwnership JointDirectProjection OrderedWitnessAuthority.
Import ListNotations.

Module SourceFork.

Record Origin := origin {
  source_owner : nat;
  source_registry : nat;
  source_registration : nat
}.

Definition selected_origin before parent claim : bool :=
  match JointReplay.D.get (JointReplay.D.calls (JointReplay.direct before)) parent with
  | Some call =>
      Nat.eqb (JointReplay.D.handler_owner call) (source_owner claim) &&
      Nat.eqb (JointReplay.D.registry_generation call) (source_registry claim) &&
      Nat.eqb (JointReplay.D.registration_token call) (source_registration claim)
  | None => false
  end.

Lemma selected_origin_spec before parent claim :
  selected_origin before parent claim = true <->
  exists call,
    JointReplay.D.get (JointReplay.D.calls (JointReplay.direct before)) parent = Some call /\
    JointReplay.D.handler_owner call = source_owner claim /\
    JointReplay.D.registry_generation call = source_registry claim /\
    JointReplay.D.registration_token call = source_registration claim.
Proof.
  unfold selected_origin.
  destruct (JointReplay.D.get (JointReplay.D.calls (JointReplay.direct before)) parent) as [call|].
  - repeat rewrite andb_true_iff. repeat rewrite Nat.eqb_eq. split.
    + intros ((Owner & Registry) & Registration). now exists call.
    + intros (found & Same & Owner & Registry & Registration).
      injection Same as <-. tauto.
  - split; [discriminate|intros (call & At & _); discriminate].
Qed.

Definition source_fork before parent ticket child claim bindings receiver :=
  if selected_origin before parent claim && ScopeWord.certifies parent bindings receiver
  then JointReplay.next before (JointReplay.Lifecycle (JointReplay.D.LocalScope parent ticket child))
  else None.

Definition replay_source_fork before parent ticket child claim bindings receiver :=
  match source_fork before parent ticket child claim bindings receiver with
  | Some after => (true, after)
  | None => (false, before)
  end.

Theorem replay_source_fork_reuses_joint_replay
    before parent ticket child claim bindings receiver :
  selected_origin before parent claim = true ->
  ScopeWord.certifies parent bindings receiver = true ->
  replay_source_fork before parent ticket child claim bindings receiver =
  JointReplay.replay_one before (JointReplay.Lifecycle (JointReplay.D.LocalScope parent ticket child)).
Proof.
  intros Origin Certified.
  unfold replay_source_fork, source_fork, JointReplay.replay_one.
  now rewrite Origin, Certified.
Qed.

Theorem accepted_source_fork_uses_exact_parent before after parent ticket child claim bindings receiver :
  source_fork before parent ticket child claim bindings receiver = Some after ->
  (exists call,
    JointReplay.D.get (JointReplay.D.calls (JointReplay.direct before)) parent = Some call /\
    JointReplay.D.handler_owner call = source_owner claim /\
    JointReplay.D.registry_generation call = source_registry claim /\
    JointReplay.D.registration_token call = source_registration claim) /\
  (exists final, ScopeWord.source_path (ScopeWord.initial parent) bindings final /\
    ScopeWord.lookup final receiver = Some (ScopeWord.WithScope parent)) /\
  JointReplay.next before (JointReplay.Lifecycle (JointReplay.D.LocalScope parent ticket child)) = Some after /\
  JointReplay.D.get (JointReplay.child_parents (JointReplay.linkage (JointReplay.lifecycle after))) child = Some (parent, ticket).
Proof.
  unfold source_fork.
  destruct (selected_origin before parent claim && ScopeWord.certifies parent bindings receiver)
    eqn:Valid; [|discriminate].
  apply andb_true_iff in Valid as [Origin Certified].
  intros Accepted. split; [now apply selected_origin_spec|].
  split; [now apply ScopeWord.certifies_exact_source_path|].
  split; [exact Accepted|].
  apply JointReplay.accepted_startup_projection in Accepted as (Step & _).
  cbn [JointReplay.lifecycle_projection JointReplay.plain_command] in Step.
  now apply JointReplay.accepted_local_scope_projects_atomic_fork in Step as (_ & _ & _ & Link).
Qed.

Theorem accepted_source_fork_retains_snapshot_and_parent_work before after parent ticket child claim bindings receiver :
  source_fork before parent ticket child claim bindings receiver = Some after ->
  (exists view status started,
    JointReplay.I.invocations (JointReplay.C.model (JointReplay.invocation (JointReplay.lifecycle before))) parent = Some (view, status) /\
    JointReplay.I.invocations (JointReplay.C.model (JointReplay.invocation (JointReplay.lifecycle after))) child = Some (view, JointReplay.I.running) /\
    JointReplay.I.invocations (JointReplay.C.model (JointReplay.invocation (JointReplay.lifecycle after))) parent = Some (view, started) /\
    nth_error (JointReplay.I.running_work started) ticket = Some true /\
    (forall g, JointReplay.I.held (JointReplay.C.model (JointReplay.invocation (JointReplay.lifecycle after))) g <->
      JointReplay.I.held (JointReplay.C.model (JointReplay.invocation (JointReplay.lifecycle before))) g)) /\
  JointReplay.next after (JointReplay.Local parent (JointReplay.I.FinishWork ticket)) = None.
Proof.
  intros Certificate.
  pose proof (accepted_source_fork_uses_exact_parent _ _ _ _ _ _ _ _ Certificate)
    as (_ & _ & Accepted & _).
  apply JointReplay.accepted_startup_projection in Accepted as (Step & _).
  cbn [JointReplay.lifecycle_projection JointReplay.plain_command] in Step.
  split.
  - pose proof (JointReplay.accepted_local_scope_retains_exact_snapshot _ _ _ _ _ Step)
      as (view & status & started & Before & Child & Parent & _ & _ & Pending & Holds).
    exists view, status, started.
    split; [exact Before|]. split; [exact Child|]. split; [exact Parent|].
    split; [exact Pending|exact Holds].
  - destruct (JointReplay.next after (JointReplay.Local parent (JointReplay.I.FinishWork ticket))) as [finished|] eqn:Finish; [|reflexivity].
    apply JointReplay.accepted_startup_projection in Finish as (Work & _).
    cbn [JointReplay.lifecycle_projection JointReplay.plain_command] in Work.
    rewrite (JointReplay.admitted_local_scope_blocks_parent_work_finish _ _ _ _ _ Step) in Work.
    discriminate.
Qed.


Module J := JointLifecycle.JointReplay.
Module D := J.D.
Module I := J.I.
Module DK := DirectTableDomain.DirectTableKeys.
Module CallHistory := OrderedWitnessAuthority.OrderedWitness.

Definition child_link (s : J.State) child := D.get (J.child_parents (J.linkage s)) child.
Definition outer_ack child := J.Lifecycle (D.Ack child).

Lemma fresh_routed_child before after request child owner registry token pins :
  D.next before (D.CallEvent request child owner registry token pins) = Some after ->
  ~ In child (D.used_calls before).
Proof.
  intro Step. DK.expose_direct_write before Step.
  repeat rewrite andb_true_iff in Guard.
  apply D.member_false_spec, negb_true_iff. tauto.
Qed.

Lemma fresh_child_not_link_target (s : J.State) child placed :
  In child (D.used_calls (J.base s)) -> ~ In placed (D.used_calls (J.base s)) ->
  child <> placed.
Proof. congruence. Qed.

Ltac frame_child_link :=
  unfold child_link in *;
  cbn [J.linkage J.with_base J.with_invocation J.child_parents J.close_route];
  assumption.

Lemma local_work_preserves_child_link before after call action child :
  J.local_next before call action = Some after ->
  child_link after child = child_link before child.
Proof.
  unfold J.local_next. destruct (D.active_batch (D.routing_state (J.base before))); [discriminate|].
  destruct (D.has (D.calls (J.base before)) call), (J.local_authority before call action);
    try discriminate.
  cbn [D.then_check]. destruct (J.advance_work (J.linkage before) call action) as [linked|]
    eqn:Link; [|discriminate].
  cbn [D.then_check]. destruct (J.checked (J.base before) (J.invocation before) (I.Perform call action));
    [|discriminate].
  cbn [D.then_check]. intros [= <-].
  unfold J.advance_work in Link. destruct action; try solve [injection Link as <-; reflexivity].
  apply D.guarded_accept in Link as [_ ->]. reflexivity.
Qed.


Lemma route_binding_keeps_child_links l request caller work service provider after :
  J.bind_route l request caller work service provider = Some after ->
  J.child_parents after = J.child_parents l.
Proof.
  unfold J.bind_route. destruct caller as [call|], work as [ticket|]; try discriminate.
  - destruct (J.work_of l call ticket) as [job|]; cbn [D.then_check]; try discriminate.
    destruct (J.route job), provider; try discriminate.
    intro Accepted. apply D.guarded_accept in Accepted as [_ ->]. reflexivity.
  - intros [= <-]. reflexivity.
Qed.

Lemma provider_authority_preserves_other_child before caller ticket placed name provider l child :
  J.authorize_provider_work before caller ticket placed name provider = Some l ->
  child <> placed ->
  D.get (J.child_parents l) child = child_link before child.
Proof.
  unfold J.authorize_provider_work.
  destruct (J.ancestor_authority before caller); try discriminate.
  destruct (J.work_of (J.linkage before) caller ticket) as [job|]; cbn [D.then_check]; try discriminate.
  destruct (I.invocations (J.C.model (J.invocation before)) caller) as [[view status]|];
    cbn [D.then_check]; try discriminate.
  destruct (J.route job); try discriminate.
  intro Accepted. apply D.guarded_accept in Accepted as [_ ->].
  unfold J.start_provider_work, child_link. cbn [J.child_parents]. now apply J.B.get_put_other.
Qed.

Lemma plain_lifecycle_retains_exact_child_link before command after child parent ticket :
  J.next_lifecycle before command = Some after ->
  In child (D.used_calls (J.base before)) ->
  child_link before child = Some (parent, ticket) ->
  command <> outer_ack child ->
  child_link after child = Some (parent, ticket).
Proof.
  intros Step Used Linked NoAck. destruct command; cbn [J.next_lifecycle] in Step; try discriminate.
  2: { unfold J.declare in Step.
       destruct (D.next (J.base before) (D.Declare component row)); cbn [D.then_check] in Step; try discriminate.
       apply D.guarded_accept in Step as [_ ->]. frame_child_link. }
  2: { unfold J.start_route in Step.
       destruct (D.next (J.base before) (D.Route request caller service mode result generation));
         cbn [D.then_check] in Step; try discriminate.
       destruct (J.bind_route (J.linkage before) request caller work service generation) as [l|] eqn:Bind;
         cbn [D.then_check] in Step; try discriminate.
       injection Step as <-. apply route_binding_keeps_child_links in Bind.
       unfold child_link in *. cbn [J.linkage]. now rewrite Bind. }
  2: { erewrite local_work_preserves_child_link; [exact Linked|exact Step]. }
  2: { unfold J.complete in Step.
       destruct (D.next (J.base before) D.RoutingComplete); cbn [D.then_check] in Step; try discriminate.
       apply D.guarded_accept in Step as [_ ->]. frame_child_link. }
  destruct command; cbn [J.lifecycle_next] in Step; try discriminate.
  all: lazymatch type of Step with context [D.next ?s ?c] =>
    destruct (D.next s c) as [direct|] eqn:Base; cbn [D.then_check] in Step; try discriminate
  end.
  all: try solve [injection Step as <-; frame_child_link].
  all: try solve [
    lazymatch type of Step with
    | context [J.checked ?a ?b ?c] => destruct (J.checked a b c)
    | context [J.close_published ?a ?b ?c] => destruct (J.close_published a b c)
    | context [J.finish_published ?a ?b ?c] => destruct (J.finish_published a b c)
    end; cbn [D.then_check] in Step; try discriminate; injection Step as <-; frame_child_link].
  - unfold J.admit in Step.
    lazymatch type of Step with context [D.get ?m ?i] => destruct (D.get m i) as [row|] end;
      cbn [D.then_check] in Step; try discriminate.
    destruct (J.snapshot before row) as [view|]; cbn [D.then_check] in Step; try discriminate.
    match type of Step with context [J.C.next ?a ?b ?c ?d] => destruct (J.C.next a b c d) end;
      cbn [D.then_check] in Step; try discriminate.
    injection Step as <-. unfold child_link. cbn [J.linkage]. unfold J.link_child.
    destruct (D.get (J.route_parents (J.linkage before)) request); [|exact Linked].
    cbn [J.child_parents]. rewrite J.B.get_put_other; [exact Linked|].
    eapply fresh_child_not_link_target; [exact Used|now apply fresh_routed_child in Base].
  - unfold J.admit_provider in Step.
    lazymatch type of Step with context [J.authorize_provider_work ?a ?b ?c ?d ?e ?f] =>
      destruct (J.authorize_provider_work a b c d e f) as [links|] eqn:Authorized
    end; cbn [D.then_check] in Step; try discriminate.
    lazymatch type of Step with context [D.get ?m ?i] => destruct (D.get m i) as [row|] end;
      cbn [D.then_check] in Step; try discriminate.
    destruct (J.snapshot before row) as [view|]; cbn [D.then_check] in Step; try discriminate.
    match type of Step with context [J.C.next ?a ?b ?c ?d] => destruct (J.C.next a b c d) end;
      cbn [D.then_check] in Step; try discriminate.
    injection Step as <-.
    unfold child_link. cbn [J.linkage].
    erewrite provider_authority_preserves_other_child; [exact Linked|exact Authorized|].
    eapply fresh_child_not_link_target; [exact Used|].
    apply D.provider_call_admits_exact_provider_view in Base as (? & ? & _ & _ & _ & _ & Fresh & _).
    exact Fresh.
  - unfold J.admit_local_scope in Step. destruct (J.ancestor_authority before parent0); try discriminate.
    lazymatch type of Step with context [D.get ?m ?i] => destruct (D.get m i) as [row|] end;
      cbn [D.then_check] in Step; try discriminate.
    lazymatch type of Step with context [I.invocations ?m ?i] =>
      destruct (I.invocations m i) as [[view status]|]
    end; cbn [D.then_check] in Step; try discriminate.
    cbn [fst] in Step. destruct (J.inherited_scope_matches row view); try discriminate.
    destruct (J.fork_invocation (J.invocation before) parent0 work child0); cbn [D.then_check] in Step;
      try discriminate.
    injection Step as <-. unfold child_link, J.link_local_scope. cbn [J.linkage J.child_parents].
    rewrite J.B.get_put_other; [exact Linked|].
    eapply fresh_child_not_link_target; [exact Used|].
    apply D.local_scope_duplicates_exact_base_holder in Base as (? & _ & Fresh & _). exact Fresh.
  - apply D.guarded_accept in Step as [_ ->].
    unfold child_link. cbn [J.linkage J.drop_child J.child_parents].
    rewrite DirectOwnership.Ownership.drop_get.
    destruct (invocation =? child) eqn:Same; [|exact Linked].
    apply Nat.eqb_eq in Same as ->. exfalso. apply NoAck. reflexivity.
Qed.


(** Publications, snapshots, startup receipts and ordered bookkeeping share the
    same plain lifecycle transition. A local ScopeClosed receipt is not the
    physical Ack and therefore does not remove the link. *)
Theorem accepted_joined_step_retains_exact_child_link before command after child parent ticket :
  J.next before command = Some after ->
  In child (D.used_calls (J.direct before)) ->
  child_link (J.lifecycle before) child = Some (parent, ticket) ->
  command <> outer_ack child ->
  child_link (J.lifecycle after) child = Some (parent, ticket).
Proof.
  intros Step Used Linked NoAck. apply J.accepted_ordered_projection in Step as [Life _].
  destruct command; cbn [J.lifecycle_projection J.plain_command] in Life.
  all: try solve [unfold J.outside_admission_batch in Life;
    destruct (D.active_batch (D.routing_state (J.direct before))); [discriminate|];
    injection Life as <-; exact Linked].
  all: try solve [injection Life as <-; exact Linked].
  all: try solve [erewrite local_work_preserves_child_link; [exact Linked|exact Life]].
  all: try solve [eapply plain_lifecycle_retains_exact_child_link;
    [exact Life|exact Used|exact Linked|first [exact NoAck|discriminate]]].
  destruct order_key; cbn [J.projected_owned_event] in Life;
    (eapply plain_lifecycle_retains_exact_child_link;
     [exact Life|exact Used|exact Linked|discriminate]).
Qed.

Theorem accepted_joined_trace_retains_exact_child_link before word after child parent ticket :
  J.AcceptedTrace before word after ->
  In child (D.used_calls (J.direct before)) ->
  child_link (J.lifecycle before) child = Some (parent, ticket) ->
  ~ In (outer_ack child) word ->
  child_link (J.lifecycle after) child = Some (parent, ticket).
Proof.
  intros Trace. induction Trace; intros Used Linked NoAck; [exact Linked|].
  apply IHTrace.
  - exact (proj1 (CallHistory.joined_step_preserves_call_history _ _ _ child H Used)).
  - eapply accepted_joined_step_retains_exact_child_link; [exact H|exact Used|exact Linked|].
    intros ->. apply NoAck. now left.
  - intros Acknowledged. apply NoAck. now right.
Qed.

Lemma accepted_source_fork_records_child_call before after parent ticket child claim bindings receiver :
  source_fork before parent ticket child claim bindings receiver = Some after ->
  In child (D.used_calls (J.direct after)).
Proof.
  intros Fork. apply accepted_source_fork_uses_exact_parent in Fork as (_ & _ & Step & _).
  apply JointDirectProjection.DirectProjection.combined_step_keeps_exact_direct_state in Step.
  cbn [JointDirectProjection.DirectProjection.direct_label J.plain_command
    JointDirectProjection.DirectProjection.labeled_step] in Step.
  DK.expose_direct_write (J.direct before) Step.
  cbn [D.add_call D.used_calls]. now left.
Qed.

Corollary source_fork_link_and_parent_work_survive_until_outer_ack
    before forked word after parent ticket child claim bindings receiver :
  source_fork before parent ticket child claim bindings receiver = Some forked ->
  J.AcceptedTrace forked word after ->
  ~ In (outer_ack child) word ->
  child_link (J.lifecycle after) child = Some (parent, ticket) /\
  J.next after (J.Local parent (I.FinishWork ticket)) = None.
Proof.
  intros Fork Trace NoAck.
  pose proof (accepted_source_fork_records_child_call _ _ _ _ _ _ _ _ Fork) as Used.
  apply accepted_source_fork_uses_exact_parent in Fork as (_ & _ & _ & Linked).
  assert (StillLinked : child_link (J.lifecycle after) child = Some (parent, ticket)).
  { eapply accepted_joined_trace_retains_exact_child_link; eassumption. }
  split; [exact StillLinked|].
  destruct (J.next after (J.Local parent (I.FinishWork ticket))) as [finished|] eqn:Finish;
    [|reflexivity].
  apply J.accepted_ordered_projection in Finish as [Life _].
  cbn [J.lifecycle_projection J.plain_command] in Life.
  exfalso. eapply J.provider_work_finish_requires_no_linked_child; eassumption.
Qed.

End SourceFork.

Print Assumptions SourceFork.accepted_source_fork_uses_exact_parent.
Print Assumptions SourceFork.accepted_source_fork_retains_snapshot_and_parent_work.

Print Assumptions SourceFork.replay_source_fork_reuses_joint_replay.
Print Assumptions SourceFork.accepted_joined_step_retains_exact_child_link.
Print Assumptions SourceFork.accepted_joined_trace_retains_exact_child_link.
Print Assumptions SourceFork.source_fork_link_and_parent_work_survive_until_outer_ack.
