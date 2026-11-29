(** Local deadlines and work-conserving dispatch in the exact mapped
    suffix supply the readiness assumptions of the ranked chronology. *)
From Stdlib Require Import List.
Require JointDirectProjection RankedComputationProgress MixedScheduleProgress
  GuardedDrainProgress GuardedLocalDischarge RankedGuardedChronology.
Import ListNotations.
Import JointDirectProjection.DirectProjection RankedComputationProgress MixedScheduleProgress
  GuardedDrainProgress GuardedLocalDischarge RankedGuardedChronology.

Module RankedLocal.
Local Abbreviation Timeline := (@X.State J.CombinedState).
Local Abbreviation Event := (@X.Command J.Command).

Section LocalTail.
Context {Outcome : Type}.
Variable started : nat -> D.State -> nat -> Prop.
Variable cleanup : nat -> D.State -> nat -> nat -> option Outcome.
Variable receipts : nat -> J.CombinedState -> list J.Command -> Prop.
Variable managed : nat -> Timeline -> X.M.Command -> Prop.
Variable catalog : D.Map D.Declaration.
Variable timeline : nat -> Timeline.
Variable blocks : nat -> list Event.
Hypothesis Actual : forall tick,
  RankedComputation.continuations catalog (timeline tick) (blocks tick) (timeline (S tick)).

Local Abbreviation states handoff := (RankedGuarded.drain_states timeline handoff).
Local Abbreviation mapped handoff jobs :=
  (RankedGuarded.mapped_tail started cleanup receipts timeline blocks handoff jobs).

Lemma checked_local_handoff_supplies_guarded_readiness handoff jobs :
  RankedGuarded.handoff_seen timeline blocks handoff ->
  mapped handoff jobs ->
  (forall tick state, receipts tick state []) ->
  LocalDischarge.local_discharge_deadlines
    started cleanup receipts (states handoff) jobs managed ->
  LocalDischarge.work_conserving started cleanup receipts (states handoff) jobs ->
  GuardedDrain.host_eventually_ready started cleanup receipts (states handoff) jobs /\
  GuardedDrain.weakly_fair started cleanup receipts (states handoff) jobs.
Proof.
  intros Witness Mapping Empty Due Dispatch.
  destruct (RankedGuarded.observed_handoff_is_idle_and_swept
    catalog timeline blocks Actual handoff Witness) as [Idle _].
  pose proof (RankedGuarded.actual_mapped_tail_is_a_guarded_schedule
    started cleanup receipts catalog timeline blocks Actual handoff jobs Idle Mapping) as Drain.
  split.
  - exact (LocalDischarge.local_discharge_deadlines_supply_host_readiness
      started cleanup receipts (states handoff) jobs managed Empty Due).
  - exact (LocalDischarge.local_dispatch_implies_guarded_weak_fairness
      started cleanup receipts (states handoff) jobs Drain Dispatch).
Qed.

Definition local_ready_tail watches :=
  forall zero, MixedProgress.quiet_suffix watches blocks zero ->
  exists handoff jobs,
    zero <= handoff /\
    RankedGuarded.handoff_seen timeline blocks handoff /\
    mapped handoff jobs /\
    LocalDischarge.local_discharge_deadlines
      started cleanup receipts (states handoff) jobs managed /\
    LocalDischarge.work_conserving started cleanup receipts (states handoff) jobs.

Theorem local_ready_tail_implies_ranked_guarded_readiness watches :
  (forall tick state, receipts tick state []) ->
  local_ready_tail watches ->
  RankedGuarded.ready_tail started cleanup receipts watches timeline blocks.
Proof.
  intros Empty Local zero Quiet.
  destruct (Local zero Quiet) as (handoff & jobs & After & Witness & Mapping & Due & Dispatch).
  destruct (checked_local_handoff_supplies_guarded_readiness handoff jobs
    Witness Mapping Empty Due Dispatch) as [Ready Fair].
  exists handoff, jobs. exact (conj After (conj Witness (conj Mapping (conj Ready Fair)))).
Qed.

End LocalTail.
End RankedLocal.

Print Assumptions RankedLocal.checked_local_handoff_supplies_guarded_readiness.
Print Assumptions RankedLocal.local_ready_tail_implies_ranked_guarded_readiness.
