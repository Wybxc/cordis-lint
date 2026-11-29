(** Relate a restricted zero-major chronological suffix to fair joined
    acknowledgment and retirement. The observed accepted chronology
    discharges its managed Clean guards. *)
From Stdlib Require Import List Bool PeanoNat Lia.
Require JointDirectProjection FairAcknowledgedRetirement FairDrainCompletion
  SweptRetirementDrain SweptAcknowledgment.
Import ListNotations.
Import JointDirectProjection.DirectProjection FairAcknowledgedRetirement FairDrainCompletion
  SweptRetirementDrain.

Module MixedDrain.
Local Abbreviation Timeline := (@X.State J.CombinedState).
Local Abbreviation Event := (@X.Command J.Command).

Lemma admitted_idle_drain_step_projects s command after :
  X.frame s = X.Idle ->
  DrainCompletion.in_drain_profile command ->
  X.next Joined.adapter s (X.Lifecycle command) = Some after ->
  J.next (X.base s) command = Some (X.base after) /\
  after = X.with_base s (X.base after) X.Idle /\
  DrainCompletion.clean_gate s command = true.
Proof.
  intros Idle Profile Accepted.
  destruct (J.next (X.base s) command) as [joint|] eqn:Step.
  - rewrite (DrainCompletion.idle_drain_step_obeys_exact_clean_gate _ _ _ Idle Profile Step) in Accepted.
    destruct (DrainCompletion.clean_gate s command); [|discriminate].
    inversion Accepted. subst after. now split.
  - destruct Profile as [_ Allowed]. unfold X.next in Accepted. rewrite Idle in Accepted.
    change (X.physical_label Joined.adapter command) with (Joined.physical_label command) in Accepted.
    destruct (Joined.physical_label command) as [physical|].
    + destruct physical; try discriminate.
      all: destruct (X.physical_guard Joined.adapter s command _) in Accepted; [|discriminate].
      all: change (X.physical_step Joined.adapter (X.base s) command) with
          (J.next (X.base s) command) in Accepted;
        rewrite Step in Accepted; discriminate.
    + destruct (X.physical_guard Joined.adapter s command _) in Accepted; [|discriminate].
      change (X.physical_step Joined.adapter (X.base s) command) with
        (J.next (X.base s) command) in Accepted.
      rewrite Step in Accepted. discriminate.
Qed.

Theorem admitted_idle_drain_word_projects s commands after :
  X.frame s = X.Idle ->
  Forall DrainCompletion.in_drain_profile commands ->
  X.run Joined.adapter s (map X.Lifecycle commands) = Some after ->
  FairAckDrain.run_joint (X.base s) commands = Some (X.base after) /\
  after = X.with_base s (X.base after) X.Idle /\
  DrainCompletion.clean_gates s commands = true.
Proof.
  intros Idle Profile. revert s Idle.
  induction Profile as [|command rest Allowed Tail IH]; intros s Idle Accepted.
  - cbn [map X.run] in Accepted. injection Accepted as <-.
    cbn [FairAckDrain.run_joint DrainCompletion.clean_gates forallb].
    split; [reflexivity|]. split; [|reflexivity].
    destruct s. cbn [X.frame] in Idle. now subst.
  - cbn [map X.run] in Accepted.
    destruct (X.next Joined.adapter s (X.Lifecycle command)) as [middle|] eqn:Step; [|discriminate].
    cbn [D.then_check] in Accepted.
    destruct (admitted_idle_drain_step_projects _ _ _ Idle Allowed Step) as (Joint & Frame & Guard).
    assert (StillIdle : X.frame middle = X.Idle) by now rewrite Frame.
    destruct (IH _ StillIdle Accepted) as (Suffix & End & Guards).
    cbn [FairAckDrain.run_joint DrainCompletion.clean_gates forallb].
    rewrite Joint, Guard. cbn [D.then_check andb].
    split; [exact Suffix|]. split.
    + rewrite End at 1. now rewrite Frame.
    + change (DrainCompletion.clean_gates s rest = true).
      now rewrite Frame, DrainCompletion.clean_gates_keep_managed_ledger in Guards.
Qed.

Lemma accepted_joined_job_splits s before command after :
  FairAckDrain.run_joint s (before ++ [command]) = Some after ->
  exists middle, FairAckDrain.run_joint s before = Some middle /\ J.next middle command = Some after.
Proof.
  revert s. induction before as [|current rest IH]; intros s Accepted;
    cbn [app FairAckDrain.run_joint] in *.
  - destruct (J.next s command) as [next|] eqn:Step; [|discriminate].
    cbn [D.then_check] in Accepted. injection Accepted as <-. now exists s.
  - destruct (J.next s current) as [next|] eqn:Step; [|discriminate].
    cbn [D.then_check] in *. exact (IH _ Accepted).
Qed.

Definition job_commands event :=
  match event with None => [] | Some job => FairAckDrain.commands_of_job job end.

Definition physical_job_profile {Outcome}
    startup (cleanup : nat -> D.State -> nat -> nat -> option Outcome) receipts tick
    (s : Timeline) event :=
  match event with
  | None => True
  | Some job =>
      Forall FairAckDrain.direct_stutter (FairAckDrain.receipts job) /\
      DrainCompletion.in_drain_profile (J.Lifecycle (FairAckDrain.physical_command job)) /\
      receipts tick (X.base s) (FairAckDrain.receipts job) /\
      (forall middle, FairAckDrain.run_joint (X.base s) (FairAckDrain.receipts job) = Some middle ->
        FairAckDrain.justified startup cleanup tick middle (FairAckDrain.physical_command job))
  end.

Theorem accepted_idle_batch_yields_joined_retirement_transition {Outcome} startup
    (cleanup : nat -> D.State -> nat -> nat -> option Outcome) receipts tick
    (s after : Timeline) event :
  X.frame s = X.Idle ->
  physical_job_profile startup cleanup receipts tick s event ->
  X.run Joined.adapter s (map X.Lifecycle (job_commands event)) = Some after ->
  FairAckDrain.transition startup cleanup receipts (tick, X.base s) event (S tick, X.base after) /\
  X.frame after = X.Idle.
Proof.
  intros Idle Profile Accepted.
  destruct event as [job|].
  - destruct Profile as (Stutter & Final & Present & Justified).
    change (X.run Joined.adapter s (map X.Lifecycle (FairAckDrain.commands_of_job job)) = Some after) in Accepted.
    assert (Forall DrainCompletion.in_drain_profile (FairAckDrain.commands_of_job job)) as Word.
    { unfold FairAckDrain.commands_of_job. apply Forall_app. split.
      - eapply Forall_impl; [exact DrainCompletion.label_free_is_in_drain_profile|exact Stutter].
      - constructor; [exact Final|constructor]. }
    destruct (admitted_idle_drain_word_projects _ _ _ Idle Word Accepted) as (Joint & Frame & _).
    split; [|now rewrite Frame]. split; [reflexivity|].
    destruct (accepted_joined_job_splits _ _ _ _ Joint) as (middle & Before & Physical).
    exists middle. repeat split; try assumption. now apply Justified.
  - cbn [job_commands map X.run] in Accepted. injection Accepted as <-.
    split; [now split|exact Idle].
Qed.

(** An actual successful drain job cannot run once the direct state
    contains neither an admitted call nor any retirement frontier. *)
Theorem a_finished_joined_tick_is_a_poll {Outcome} startup
    (cleanup : nat -> D.State -> nat -> nat -> option Outcome) receipts tick
    (before after : J.CombinedState) event :
  FairAckDrain.finished (tick, before) ->
  FairAckDrain.transition startup cleanup receipts (tick, before) event (S tick, after) ->
  event = None /\ after = before.
Proof.
  intros [Calls Drained] [_ Accepted]. destruct event as [work|].
  - exfalso. destruct Accepted as (middle & _ & Stutter & Host & Shape & Physical).
    pose proof (FairAckDrain.joined_host_word_frames_direct _ _ _ Stutter Host) as Direct.
    change (J.direct middle = J.direct before) in Direct.
    change (D.calls (J.direct before) = []) in Calls.
    change (SweptRetirementDrain.SweptDrain.no_retiring_episode (J.direct before)) in Drained.
    destruct Shape as [(id & Ack)|Retire].
    + rewrite Ack in Physical. apply combined_step_keeps_exact_direct_state in Physical.
      change (D.next (J.direct middle) (D.Ack id) = Some (J.direct after)) in Physical.
      destruct (SweptAcknowledgment.SweepAck.ack_rewrites_only_its_call_table _ _ _ Physical)
        as (call & At & _).
      change (D.get (D.calls (J.direct middle)) id = Some call) in At.
      rewrite Direct, Calls in At. discriminate.
    + destruct Retire as (generation & episode & (At & Retirement & _) & _).
      rewrite Direct in At. pose proof (Drained generation episode At) as Contradiction.
      congruence.
  - now split.
Qed.

End MixedDrain.

Print Assumptions MixedDrain.admitted_idle_drain_word_projects.
Print Assumptions MixedDrain.accepted_idle_batch_yields_joined_retirement_transition.
Print Assumptions MixedDrain.a_finished_joined_tick_is_a_poll.
