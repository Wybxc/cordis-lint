(** Direct invocation acknowledgments and their effect on a swept boundary. *)
From Stdlib Require Import List Bool PeanoNat Lia.
Require DirectLifecycle DirectTableDomain SchedulerSweep SweptRetirementDrain
  SweptRetirementProgress DirectRetirementPotential JointDirectProjection.
Import ListNotations.

Module SweepAck.
Import DirectLifecycle SweptRetirementDrain SweptRetirementProgress DirectRetirementPotential.
Module D := DirectReplay.

Lemma nearest_private_ignores_calls s calls n parent service :
  D.nearest_private (D.with_calls s calls) n parent service = D.nearest_private s n parent service.
Proof.
  revert parent. induction n as [|n IH]; intro parent; [reflexivity|].
  destruct parent as [generation|]; [|reflexivity].
  cbn [D.nearest_private].
  change (D.episode_at (D.with_calls s calls) generation) with (D.episode_at s generation).
  destruct (D.episode_at s generation) as [episode|]; [|reflexivity].
  cbn [D.then_check].
  change (D.private_here (D.with_calls s calls) episode service) with (D.private_here s episode service).
  destruct (D.private_here s episode service); [reflexivity|].
  change (D.episode_parent (D.with_calls s calls) episode) with (D.episode_parent s episode).
  apply IH.
Qed.

Lemma dependencies_ignore_calls s calls parent dependencies :
  D.resolve_requirements (D.with_calls s calls) parent dependencies =
  D.resolve_requirements s parent dependencies.
Proof.
  assert (Same : forall dependency, D.find_requirement (D.with_calls s calls) parent dependency =
      D.find_requirement s parent dependency).
  { intro dependency. unfold D.find_requirement. destruct (D.local dependency).
    - change (length (D.instances (D.with_calls s calls))) with (length (D.instances s)).
      now rewrite nearest_private_ignores_calls.
    - now destruct parent. }
  induction dependencies as [|dependency rest IH]; [reflexivity|].
  cbn [D.resolve_requirements]. now rewrite Same, IH.
Qed.

Lemma compute_view_ignores_calls s calls row :
  D.compute_view (D.with_calls s calls) row = D.compute_view s row.
Proof.
  unfold D.compute_view.
  change (D.definition_of (D.with_calls s calls) row) with (D.definition_of s row).
  destruct (D.definition_of s row) as [decl|]; [|reflexivity].
  cbn [D.then_check].
  destruct (D.parent_generation row) as [generation|];
    try (change (D.active_id (D.with_calls s calls) generation) with (D.active_id s generation);
      destruct (D.active_id s generation); [|reflexivity]);
    apply dependencies_ignore_calls.
Qed.

Lemma stale_analysis_ignores_calls s calls id :
  SchedulerSweep.Sweep.stale_here (D.with_calls s calls) id = SchedulerSweep.Sweep.stale_here s id.
Proof.
  assert (Same : forall episode, D.current (D.with_calls s calls) episode = D.current s episode).
  { intro episode. unfold D.current.
    change (D.instance_of (D.with_calls s calls) episode) with (D.instance_of s episode).
    destruct (D.instance_of s episode) as [row|]; [|reflexivity].
    unfold D.same_target. now rewrite compute_view_ignores_calls. }
  unfold SchedulerSweep.Sweep.stale_here, SchedulerSweep.Sweep.D.then_check.
  change (D.instances (D.with_calls s calls)) with (D.instances s).
  destruct (SchedulerSweep.Sweep.D.get (D.instances s) id) as [row|]; [|reflexivity].
  destruct (SchedulerSweep.Sweep.D.current_generation row) as [generation|]; [|reflexivity].
  change (SchedulerSweep.Sweep.D.episode_at (D.with_calls s calls) generation)
    with (SchedulerSweep.Sweep.D.episode_at s generation).
  destruct (SchedulerSweep.Sweep.D.episode_at s generation) as [episode|]; [|reflexivity].
  change (SchedulerSweep.Sweep.D.current (D.with_calls s calls) episode)
    with (D.current (D.with_calls s calls) episode).
  now rewrite Same.
Qed.

Lemma ack_rewrites_only_its_call_table before id after :
  D.next before (D.Ack id) = Some after ->
  exists call, D.get (D.calls before) id = Some call /\
    after = D.with_calls before (D.drop (D.calls before) id).
Proof.
  cbn [D.next]. destruct (D.active_batch (D.routing_state before)); [discriminate|].
  cbn [D.ordinary_next]. intro Ack. apply D.guarded_accept in Ack as [Known ->].
  unfold D.has in Known. destruct (D.get (D.calls before) id) as [call|]; [now exists call|discriminate].
Qed.

Theorem ack_keeps_swept_boundary before id after :
  D.next before (D.Ack id) = Some after ->
  SweptDrain.boundary before -> SweptDrain.boundary after.
Proof.
  intros Ack [Swept [NoActivate Idle]].
  destruct (ack_rewrites_only_its_call_table _ _ _ Ack) as (call & _ & ->).
  split; [|now split].
  intros i InOrder. rewrite stale_analysis_ignores_calls. now apply Swept.
Qed.

Theorem ack_erases_the_requested_call_and_spends_one_row before id after :
  D.next before (D.Ack id) = Some after ->
  D.get (D.calls after) id = None /\ S (length (D.calls after)) <= length (D.calls before) /\
  RetirementPotential.potential after = RetirementPotential.potential before.
Proof.
  intro Ack. destruct (ack_rewrites_only_its_call_table _ _ _ Ack) as (call & Found & ->).
  split; [apply D.get_drop_same|]. split; [|reflexivity].
  pose proof (RetirementPotential.dropping_known_row_debits_credit (fun _ => 1) _ _ _ Found) as Drops.
  now rewrite !RetirementPotential.table_credit_of_units in Drops.
Qed.

Definition is_call_admission command :=
  match command with D.CallEvent _ _ _ _ _ _ | D.ProviderCall _ _ _ _ _ _ | D.LocalScope _ _ _ => true
  | _ => false end.

Lemma ordinary_noncall_step_keeps_calls before command after :
  is_call_admission command = false ->
  (forall id, command <> D.Ack id) ->
  D.next before command = Some after -> D.calls after = D.calls before.
Proof.
  intros NoAdmission NoAck Step. destruct command; try discriminate.
  all: try solve [apply D.atomic_close_checks_exact_tree in Step as [_ ->]; reflexivity].
  all: try solve [exfalso; eapply NoAck; reflexivity].
  all: DirectTableDomain.DirectTableKeys.expose_direct_write before Step; reflexivity.
Qed.

Definition ack_cost command := match command with D.Ack _ => 1 | _ => 0 end.
Fixpoint ack_count commands :=
  match commands with [] => 0 | command :: rest => ack_cost command + ack_count rest end.

Theorem acknowledgments_are_bounded_by_existing_call_rows before word after :
  Forall (fun command => is_call_admission command = false) word ->
  D.run_checked before word = Some after ->
  ack_count word + length (D.calls after) <= length (D.calls before).
Proof.
  intros Closed. revert before. induction Closed as [|cmd rest NoAdmission Rest IH]; intros before Run.
  - cbn [D.run_checked ack_count] in *. now injection Run as <-.
  - cbn [D.run_checked] in Run. destruct (D.next before cmd) as [middle|] eqn:Step; [|discriminate].
    specialize (IH middle Run). cbn [ack_count].
    destruct cmd; try solve [pose proof (ordinary_noncall_step_keeps_calls _ _ _ NoAdmission ltac:(congruence) Step) as Calls;
      rewrite Calls in IH; exact IH].
    destruct (ack_erases_the_requested_call_and_spends_one_row _ _ _ Step) as [_ [Spent _]].
    cbn [ack_cost]. lia.
Qed.

Section Mixed.
Context {Outcome : Type}.
Variable startup_settled : D.State -> nat -> Prop.
Variable cleanup_report : D.State -> nat -> nat -> option Outcome.

Definition mixed_potential s := RetirementPotential.potential s + length (D.calls s).

Inductive retirement_or_ack s : D.Command -> Prop :=
| retire_step generation episode action :
    RetirementProgress.retirement_action startup_settled cleanup_report s generation episode action ->
    retirement_or_ack s action
| clear_call id : retirement_or_ack s (D.Ack id).

Theorem retirement_or_ack_spends_combined_potential before command after :
  retirement_or_ack before command -> D.next before command = Some after ->
  mixed_potential after < mixed_potential before.
Proof.
  intros Move Step. unfold mixed_potential. destruct Move as [generation episode action Move|id].
  - pose proof (RetirementPotential.accepted_retirement_action_strictly_decreases _ _ _ _ _ _ _ Move Step) as Drops.
    assert (Calls : D.calls after = D.calls before).
    { apply (ordinary_noncall_step_keeps_calls before action after); [now destruct Move|destruct Move; congruence|exact Step]. }
    rewrite Calls. lia.
  - destruct (ack_erases_the_requested_call_and_spends_one_row _ _ _ Step) as [_ [Spent Same]]. lia.
Qed.

Theorem retirement_or_ack_preserves_swept_boundary history before command after :
  D.run_checked D.initial history = Some before ->
  SweptDrain.boundary before ->
  retirement_or_ack before command -> D.next before command = Some after ->
  SweptDrain.boundary after.
Proof.
  intros History Boundary [generation episode action Move|id] Step.
  - exact (SweptDrain.accepted_retirement_preserves_swept_boundary _ _ _ _ _ _ _ _ History Boundary Move Step).
  - exact (ack_keeps_swept_boundary _ _ _ Step Boundary).
Qed.
End Mixed.

(** The joined checker supplies the actual local drain prerequisite
    before it admits the outer receipt that spends the direct call row. *)
Theorem checked_joint_ack_spends_actual_physical_hold before id after :
  JointLifecycle.JointReplay.next before (JointLifecycle.JointReplay.Lifecycle (D.Ack id)) = Some after ->
  SweptDrain.boundary (JointLifecycle.JointReplay.direct before) ->
  SweptDrain.boundary (JointLifecycle.JointReplay.direct after) /\
  D.get (D.calls (JointLifecycle.JointReplay.direct after)) id = None /\
  S (length (D.calls (JointLifecycle.JointReplay.direct after))) <=
    length (D.calls (JointLifecycle.JointReplay.direct before)).
Proof.
  intros Accepted Boundary.
  pose proof (JointDirectProjection.DirectProjection.combined_step_keeps_exact_direct_state _ _ _ Accepted) as Step.
  change (D.next (JointLifecycle.JointReplay.direct before) (D.Ack id) =
    Some (JointLifecycle.JointReplay.direct after)) in Step.
  split; [exact (ack_keeps_swept_boundary _ _ _ Step Boundary)|].
  exact (let '(conj Removed (conj Debit _)) := ack_erases_the_requested_call_and_spends_one_row _ _ _ Step
    in conj Removed Debit).
Qed.

End SweepAck.

Print Assumptions SweepAck.ack_keeps_swept_boundary.
Print Assumptions SweepAck.acknowledgments_are_bounded_by_existing_call_rows.
Print Assumptions SweepAck.retirement_or_ack_spends_combined_potential.
Print Assumptions SweepAck.retirement_or_ack_preserves_swept_boundary.
Print Assumptions SweepAck.checked_joint_ack_spends_actual_physical_hold.
