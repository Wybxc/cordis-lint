(** Handoff examples use the same invocation reducer as the receipt checker. *)
From Stdlib Require Import List.
Require ManagedTimerReplay.
Import ListNotations.

Module TimerExamples.
Module T := ManagedTimerReplay.TimerReplay.
Module I := T.I.
Module C := T.C.

Definition captured := I.capture 2 2 [(7, 4)] [] [].
Definition perform id event := T.Invocation (C.InvocationEvent id event).
Definition publish id := T.Invocation (C.Publish id).
Definition close id := T.Invocation (C.Close id).
Definition dispose id := T.Invocation (C.Dispose id true).
Definition after source word := T.and_then source (fun state => T.run state word).

Definition unpublished := T.run T.initial [T.Register 10 2 T.TimerOnce].
Definition timeout_started := after unpublished [publish 2; publish 4; T.Deliver 10 1 captured].
Definition timeout_work := after timeout_started [perform 1 (I.StartTracked 0)].
Definition timeout_closing := after timeout_work [close 2; close 4; T.Cancel 10; perform 1 I.Signal].
Definition timeout_body_done := after timeout_closing [perform 1 I.BodyFinished].
Definition timeout_acked := after timeout_body_done [perform 1 (I.FinishWork 0); perform 1 I.Acknowledge].
Definition timeout_done := after timeout_acked [T.Release 10 false; dispose 2; dispose 4].

Example timeout_holds_its_provider_while_the_canceled_body_drains :
  after unpublished [T.Deliver 10 1 captured] = None /\
  after timeout_started [T.Deliver 10 2 captured] = None /\
  after timeout_closing [T.Deliver 10 2 captured] = None /\
  after timeout_closing [T.Release 10 false] = None /\
  after timeout_closing [dispose 4] = None /\
  after timeout_body_done [perform 1 I.Acknowledge] = None /\
  after timeout_done [T.Release 10 false] = None /\
  match timeout_done with Some state => T.outcome_at state 10 = Some false | None => False end.
Proof. vm_compute. repeat split; reflexivity. Qed.

Definition interval_started :=
  T.run T.initial [T.Register 10 2 T.TimerPeriodic; publish 2; publish 4; T.Deliver 10 1 captured].
Definition interval_next := after interval_started
  [perform 1 I.BodyFinished; perform 1 I.Acknowledge; T.Deliver 10 2 captured].

Example interval_is_serial_and_can_admit_after_previous_ack :
  after interval_started [T.Deliver 10 2 captured] = None /\
  match interval_next with Some state =>
    I.invocations (C.model (T.invocation state)) 2 = Some (captured, I.running)
    | None => False end.
Proof. vm_compute. repeat split; reflexivity. Qed.

Definition never_published := after unpublished [T.Cancel 10; T.Release 10 true].
Example failed_activation_releases_without_minting_a_published_generation :
  after never_published [T.Register 10 2 T.TimerOnce] = None /\
  after never_published [T.Release 10 true] = None /\
  match never_published with Some state =>
    I.generation_phase (C.model (T.invocation state)) 2 = I.Unpublished /\
    T.outcome_at state 10 = Some true
  | None => False end.
Proof. vm_compute. repeat split; reflexivity. Qed.

Print Assumptions timeout_holds_its_provider_while_the_canceled_body_drains.
Print Assumptions interval_is_serial_and_can_admit_after_previous_ack.
Print Assumptions failed_activation_releases_without_minting_a_published_generation.
End TimerExamples.
