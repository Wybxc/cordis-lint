(** The semantic interface for two-sided obligation analysis. Complete source
    semantics and feasible witnesses are externally justified. A shared
    midpoint carries both provenance and completion facts. *)
From Stdlib Require Import List.
Import ListNotations.

Section Bounds.
Context {State Event : Type}.
Definition Transition := State -> list Event -> State -> Prop.
(* A finalizer runs after any finite protected completion. Saved return or
   throw values survive a normal finalizer. An abrupt finalizer overrides. *)
Inductive Completion (Value : Type) :=
| Normal
| Returned (value : Value)
| Thrown (value : Value).
Arguments Normal {Value}.
Arguments Returned {Value} _.
Arguments Thrown {Value} _.

Definition finish_finally {Value} (pending finalizer : Completion Value) :=
  match finalizer with
  | Normal => pending
  | _ => finalizer
  end.

Lemma finally_normal {Value} (pending : Completion Value) :
  finish_finally pending Normal = pending.
Proof. reflexivity. Qed.

Lemma finally_abrupt {Value} (pending finalizer : Completion Value) :
  finalizer <> Normal -> finish_finally pending finalizer = finalizer.
Proof. destruct finalizer; cbn; congruence. Qed.

Definition entails (low high : Transition) :=
  forall start events finish, low start events finish -> high start events finish.
Definition covers_guard (low high : State -> Prop) := forall point, low point -> high point.

Record brackets (lower exact upper : Transition) := {
  feasible : entails lower exact;
  complete : entails exact upper
}.

Definition serial (resume : State -> Prop) (first second : Transition) : Transition :=
  fun start events finish =>
    exists middle prefix remainder,
      events = prefix ++ remainder /\ first start prefix middle /\
      resume middle /\ second middle remainder finish.

Definition alternative (left right : Transition) : Transition :=
  fun start events finish => left start events finish \/ right start events finish.

Lemma serial_monotone lowerGuard upperGuard first first' second second' :
  covers_guard lowerGuard upperGuard ->
  entails first first' -> entails second second' ->
  entails (serial lowerGuard first second) (serial upperGuard first' second').
Proof.
  intros G F S start word finish (mid & pre & rest & -> & Left & Resume & Right).
  exists mid, pre, rest. repeat split; auto.
Qed.

Lemma alternative_monotone left left' right right' :
  entails left left' -> entails right right' ->
  entails (alternative left right) (alternative left' right').
Proof.
  intros L R start word finish [Left | Right]; unfold alternative; auto.
Qed.

Theorem serial_brackets lowerGuard exactGuard upperGuard aL aM aU bL bM bU :
  covers_guard lowerGuard exactGuard -> covers_guard exactGuard upperGuard ->
  brackets aL aM aU -> brackets bL bM bU ->
  brackets (serial lowerGuard aL bL) (serial exactGuard aM bM) (serial upperGuard aU bU).
Proof.
  intros GL GU [FA CA] [FB CB]. constructor; now apply serial_monotone.
Qed.

Theorem alternative_brackets aL aM aU bL bM bU :
  brackets aL aM aU -> brackets bL bM bU ->
  brackets (alternative aL bL) (alternative aM bM) (alternative aU bU).
Proof.
  intros [FA CA] [FB CB]. constructor; now apply alternative_monotone.
Qed.

Definition safe (bad steps : Transition) :=
  forall start events finish, steps start events finish -> ~ bad start events finish.
Definition has_witness (bad steps : Transition) :=
  exists start events finish, steps start events finish /\ bad start events finish.

Theorem verdicts_are_sound_and_exclusive bad lower exact upper :
  brackets lower exact upper ->
  (safe bad upper -> safe bad exact) /\
  (has_witness bad lower -> has_witness bad exact) /\
  ~ (safe bad upper /\ has_witness bad lower).
Proof.
  intros [Feasible Complete].
  assert (Positive : safe bad upper -> safe bad exact).
  { intros All start word finish Run. apply All, Complete, Run. }
  assert (Negative : has_witness bad lower -> has_witness bad exact).
  { intros (start & word & finish & Run & Bad).
    exists start, word, finish. auto. }
  repeat split; try assumption.
  intros [Verified Refuted]. apply Negative in Refuted as (start & word & finish & Run & Bad).
  exact (Positive Verified start word finish Run Bad).
Qed.
End Bounds.

Print Assumptions finally_normal.
Print Assumptions finally_abrupt.
Print Assumptions serial_brackets.
Print Assumptions alternative_brackets.
Print Assumptions verdicts_are_sound_and_exclusive.
