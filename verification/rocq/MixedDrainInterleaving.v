(** Admitted managed cleanup events may change the chronological ledger
    while leaving the exact joined physical drain projection unchanged. *)
From Stdlib Require Import List.
Require JointDirectProjection FairAcknowledgedRetirement FairDrainCompletion MixedDrainProgress.
Import ListNotations.
Import JointDirectProjection.DirectProjection FairAcknowledgedRetirement FairDrainCompletion MixedDrainProgress.

Module InterleavedDrain.
Local Abbreviation Event := (@X.Command J.Command).

Inductive Receipt :=
| physical (command : J.Command)
| managed (action : X.M.Command).

Definition chronological receipt : Event :=
  match receipt with physical command => X.Lifecycle command | managed action => X.Reactive action end.

Definition physical_word (word : list Receipt) :=
  flat_map (fun receipt => match receipt with physical command => [command] | managed _ => [] end) word.

Definition in_scope receipt :=
  match receipt with physical command => DrainCompletion.in_drain_profile command | managed _ => True end.

Lemma admitted_idle_reactive_receipt_keeps_joined_and_frame s action after :
  X.frame s = X.Idle ->
  X.next Joined.adapter s (X.Reactive action) = Some after ->
  X.base after = X.base s /\ X.frame after = X.Idle /\
    X.positions after = X.positions s /\ X.payloads after = X.payloads s /\ X.intents after = X.intents s.
Proof.
  intro Idle. unfold X.next. rewrite Idle.
  destruct action; try discriminate.
  all: destruct (X.reactive_guard Joined.adapter s _) eqn:Guard; [|discriminate].
  all: destruct (X.M.next (X.managed s) _) as [next|]; [|discriminate].
  all: cbn [D.then_check]; intros [= <-]; repeat split; reflexivity.
Qed.

(** The full replay checks the managed receipts at their original
    positions. The theorem projects the physical subsequence of the accepted trace. *)
Theorem accepted_idle_mixed_drain_projects s word after :
  X.frame s = X.Idle ->
  Forall in_scope word ->
  X.run Joined.adapter s (map chronological word) = Some after ->
  FairAckDrain.run_joint (X.base s) (physical_word word) = Some (X.base after) /\
  X.frame after = X.Idle.
Proof.
  intros Idle Allowed. revert s Idle.
  induction Allowed as [|receipt rest Profile Tail IH]; intros s Idle Accepted.
  - cbn [map X.run] in Accepted. injection Accepted as <-. now split.
  - cbn [map X.run] in Accepted.
    destruct (X.next Joined.adapter s (chronological receipt)) as [middle|] eqn:Step; [|discriminate].
    cbn [D.then_check] in Accepted.
    destruct receipt as [command|action]; cbn [chronological in_scope] in *.
    + destruct (MixedDrain.admitted_idle_drain_step_projects _ _ _ Idle Profile Step)
        as (Joint & Shape & _).
      assert (MiddleIdle : X.frame middle = X.Idle) by now rewrite Shape.
      destruct (IH _ MiddleIdle Accepted) as [JointTail EndIdle].
      unfold physical_word at 1. cbn [flat_map app FairAckDrain.run_joint]. rewrite Joint.
      now split.
    + destruct (admitted_idle_reactive_receipt_keeps_joined_and_frame _ _ _ Idle Step)
        as (Joint & MiddleIdle & _).
      destruct (IH _ MiddleIdle Accepted) as [JointTail EndIdle].
      unfold physical_word at 1. cbn [flat_map app].
      change (FairAckDrain.run_joint (X.base s) (physical_word rest) = Some (X.base after) /\ X.frame after = X.Idle).
      now rewrite <- Joint.
Qed.
End InterleavedDrain.
Print Assumptions InterleavedDrain.admitted_idle_reactive_receipt_keeps_joined_and_frame.
Print Assumptions InterleavedDrain.accepted_idle_mixed_drain_projects.
