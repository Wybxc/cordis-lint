(** Connect a checked source authority path to the Joint transition it
    authorizes. The host attests the source path and its association with a
    registration. The checker joins that registration to the physical call
    and verifies the parent, ticket, and child transition. *)
From Stdlib Require Import List Bool PeanoNat.
Require Import SourceScopeAuthority JointLifecycle.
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

End SourceFork.

Print Assumptions SourceFork.accepted_source_fork_uses_exact_parent.
Print Assumptions SourceFork.accepted_source_fork_retains_snapshot_and_parent_work.

Print Assumptions SourceFork.replay_source_fork_reuses_joint_replay.
