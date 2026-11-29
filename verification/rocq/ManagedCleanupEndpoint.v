(** Strict managed completion excludes further work on admitted drafts.
    Retained open publications are compatible with that endpoint. *)
From Stdlib Require Import List Bool PeanoNat.
Require ManagedUpdateReplay ManagedCleanupBudget.
Import ListNotations.
Import ManagedUpdateReplay ManagedCleanupBudget.
Import ManagedUpdate.
Module CleanupEndpoint.

Definition draft_finished_unheld a := phase a = Finished -> calls a = [].
Definition watch_finished_unheld w :=
  forall id a, D.get (drafts w) id = Some a -> draft_finished_unheld a.
Definition finished_unheld s :=
  forall id w, D.get s id = Some w -> watch_finished_unheld w.

Lemma remember_frames_finished_unheld w id a :
  watch_finished_unheld w -> draft_finished_unheld a ->
  watch_finished_unheld (remember w id a).
Proof.
  intros Previous New query row At.
  cbn [remember with_drafts drafts] in At.
  destruct (Nat.eq_dec query id) as [->|Other].
  - rewrite D.get_put_same in At. now injection At as <-.
  - rewrite B.get_put_other in At by exact Other. eapply Previous; eassumption.
Qed.

Lemma put_watch_frames_finished_unheld s id w :
  finished_unheld s -> watch_finished_unheld w ->
  finished_unheld (D.put s id w).
Proof.
  intros Previous New query row At.
  destruct (Nat.eq_dec query id) as [->|Other].
  - rewrite D.get_put_same in At. now injection At as <-.
  - rewrite B.get_put_other in At by exact Other. eapply Previous; eassumption.
Qed.

Lemma idle_has_no_calls a : idle a = true -> calls a = [].
Proof. unfold idle. now destruct (calls a). Qed.

Lemma accepted_lease_step_frames_calls_and_phase w a ordinal event next :
  lease_step w a ordinal event = Some next ->
  phase next = phase a /\ calls next = calls a.
Proof.
  unfold lease_step. destruct (lease_allowed w a event); [|discriminate].
  destruct event.
  1: { unfold start_lease. destruct (lease a) as [prior|].
    all: match goal with |- context [S.local_next ?before ?action] =>
        destruct (S.local_next before action) as [reserved|]; [|discriminate] end.
    all: cbn [D.then_check].
    all: destruct (S.local_next reserved (S.Start ordinal)) as [started|]; [|discriminate].
    all: now injection 1 as <-. }
  all: destruct (lease a) as [prior|]; cbn [D.then_check]; [|discriminate].
  all: unfold update_lease; destruct (S.local_next prior _) as [later|]; [|discriminate].
  all: now injection 1 as <-.
Qed.

Lemma accepted_draft_step_preserves_finished_unheld w id a event after :
  watch_finished_unheld w -> D.get (drafts w) id = Some a ->
  draft_step w id a event = Some after -> watch_finished_unheld after.
Proof.
  intros Prior At Accepted.
  pose proof (Prior id a At) as BeforeEdit.
  destruct event as [ordinal event|successful|rev| |call|call|]; cbn [draft_step] in Accepted.
  - destruct (lease_step w a ordinal event) as [next|] eqn:Lease; [|discriminate].
    injection Accepted as <-. apply remember_frames_finished_unheld; [exact Prior|].
    destruct (accepted_lease_step_frames_calls_and_phase _ _ _ _ _ Lease) as [Phase Calls].
    unfold draft_finished_unheld in *. rewrite Phase, Calls. exact BeforeEdit.
  - apply D.guarded_accept in Accepted as [_ ->]. apply remember_frames_finished_unheld; [exact Prior|].
    unfold draft_finished_unheld. now destruct successful.
  - destruct (phase_is a Ready && current w a && (rev =? revision w)); [|discriminate].
    destruct (when_has_lease a S.Publish) as [shown|]; [|discriminate].
    cbn [D.then_check] in Accepted. injection Accepted as <-.
    change (watch_finished_unheld (remember w id (with_phase shown Shown))).
    apply remember_frames_finished_unheld; [exact Prior|]. discriminate.
  - destruct (phase_is a Rejected || phase_is a Ready && negb (current w a) ||
      phase_is a Shown && (closed w || negb (points_to w id))); [|discriminate].
    destruct (when_has_lease a S.Close) as [retired|]; [|discriminate].
    cbn [D.then_check] in Accepted. injection Accepted as <-. destruct (points_to w id).
    all: change (watch_finished_unheld (remember w id (with_phase retired Retired))).
    all: apply remember_frames_finished_unheld; [exact Prior|discriminate].
  - apply D.guarded_accept in Accepted as [Guard ->].
    repeat rewrite andb_true_iff in Guard. destruct Guard as [[[Open Pointed] Shown] Fresh].
    apply phase_is_exact in Shown.
    change (watch_finished_unheld (remember w id (with_calls a (call :: calls a)))).
    apply remember_frames_finished_unheld; [exact Prior|].
    unfold draft_finished_unheld. cbn [with_calls phase]. congruence.
  - apply D.guarded_accept in Accepted as [_ ->]. apply remember_frames_finished_unheld; [exact Prior|].
    unfold draft_finished_unheld in *. cbn [with_calls phase calls].
    intro Final. rewrite (BeforeEdit Final). reflexivity.
  - destruct (phase_is a Retired && idle a) eqn:Guard; [|discriminate].
    destruct (when_has_lease a S.Dispose) as [done|] eqn:Dispose; [|discriminate].
    cbn [D.then_check] in Accepted. injection Accepted as <-.
    apply remember_frames_finished_unheld; [exact Prior|].
    unfold draft_finished_unheld. cbn [with_phase phase calls]. intros _.
    destruct (ManagedCleanup.accepted_phase_only_lease_action_frames_draft _ _ _ (or_intror (or_intror eq_refl)) Dispose)
      as (_ & EqualCalls & _).
    apply andb_true_iff in Guard as [_ Idle]. rewrite EqualCalls. now apply idle_has_no_calls.
Qed.

Theorem accepted_managed_step_preserves_finished_unheld s command after :
  finished_unheld s -> next s command = Some after -> finished_unheld after.
Proof.
  intros Prior Accepted.
  destruct command as [id owner providers values|id rev values|id rev slot|id slot event|id|];
    cbn [next] in Accepted.
  - apply D.guarded_accept in Accepted as [_ ->]. apply put_watch_frames_finished_unheld; [exact Prior|].
    intros slot row. discriminate.
  - apply modify_checks_watch in Accepted as (before & later & Found & Edit & ->).
    apply D.guarded_accept in Edit as [_ ->]. apply put_watch_frames_finished_unheld; [exact Prior|].
    change (watch_finished_unheld before). eapply Prior; eassumption.
  - apply modify_checks_watch in Accepted as (before & later & Found & Edit & ->).
    apply D.guarded_accept in Edit as [_ ->]. apply put_watch_frames_finished_unheld; [exact Prior|].
    apply remember_frames_finished_unheld; [eapply Prior; eassumption|discriminate].
  - apply modify_checks_watch in Accepted as (before & later & Found & Edit & ->).
    destruct (D.get (drafts before) slot) as [a|] eqn:Draft; [|discriminate].
    cbn [D.then_check] in Edit. apply put_watch_frames_finished_unheld; [exact Prior|].
    eapply accepted_draft_step_preserves_finished_unheld; [eapply Prior|exact Draft|exact Edit].
    eassumption.
  - apply modify_checks_watch in Accepted as (before & later & Found & Edit & ->).
    apply D.guarded_accept in Edit as [_ ->]. apply put_watch_frames_finished_unheld; [exact Prior|].
    change (watch_finished_unheld before). eapply Prior; eassumption.
  - apply D.guarded_accept in Accepted as [_ ->]. exact Prior.
Qed.

Theorem accepted_managed_run_has_no_finished_holds word s :
  run initial word = Some s -> finished_unheld s.
Proof.
  assert (Preserve : forall before suffix, finished_unheld before ->
    run before suffix = Some s -> finished_unheld s).
  { intros before suffix. revert before.
    induction suffix as [|event rest IH]; intros before Prior Accepted; cbn [run] in Accepted.
    - now injection Accepted as <-.
    - destruct (next before event) as [middle|] eqn:Step; [|discriminate].
      cbn [D.then_check] in Accepted. eapply IH; [|exact Accepted].
      eapply accepted_managed_step_preserves_finished_unheld; eassumption. }
  apply Preserve. intros id row. discriminate.
Qed.

Definition ready_idle_cleanup command : Prop :=
  match command with DraftEventAt _ _ event => ManagedCleanup.cleanup_event event = true | _ => False end.

Lemma ready_idle_cleanup_is_positive command :
  ready_idle_cleanup command -> ManagedCleanup.positive_cleanup command.
Proof.
  destruct command as [| | |id slot event| |]; try contradiction.
  intro Cleanup. split; [exact Cleanup|].
  change ((if ManagedCleanup.cleanup_event event then 1 else 0) = 1).
  now rewrite Cleanup.
Qed.

Lemma inert_finished_draft_refuses_cleanup w id a event :
  phase a = Finished -> calls a = [] ->
  ManagedCleanup.cleanup_event event = true -> draft_step w id a event = None.
Proof.
  intros FinishedPhase Unheld Allowed.
  destruct event as [ordinal event|success|rev| |call|call|];
    cbn [ManagedCleanup.cleanup_event draft_step] in *; try discriminate.
  - unfold lease_step. destruct event; cbn [lease_allowed]; unfold phase_is;
      now rewrite FinishedPhase.
  - unfold phase_is. now rewrite FinishedPhase.
  - unfold phase_is. now rewrite FinishedPhase.
  - unfold phase_is. now rewrite FinishedPhase.
  - now rewrite Unheld.
  - unfold phase_is. now rewrite FinishedPhase.
Qed.

Lemma retained_shown_draft_refuses_cleanup w id a event :
  closed w = false -> points_to w id = true -> phase a = Shown -> idle a = true ->
  ManagedCleanup.cleanup_event event = true -> draft_step w id a event = None.
Proof.
  intros Open Current ShownPhase Idle Allowed.
  destruct event as [ordinal event|success|rev| |call|call|];
    cbn [ManagedCleanup.cleanup_event draft_step] in *; try discriminate.
  - unfold lease_step. destruct event; cbn [lease_allowed]; unfold phase_is;
      now rewrite ShownPhase.
  - unfold phase_is. now rewrite ShownPhase.
  - unfold phase_is. now rewrite ShownPhase.
  - unfold phase_is. now rewrite ShownPhase, Open, Current.
  - now rewrite (idle_has_no_calls _ Idle).
  - unfold phase_is. now rewrite ShownPhase.
Qed.

Theorem reachable_managed_complete_excludes_ready_idle_cleanup word s command :
  run initial word = Some s ->
  complete s = true ->
  ready_idle_cleanup command ->
  next s command = None.
Proof.
  intros Run Complete Ready.
  pose proof (accepted_managed_run_has_no_finished_holds _ _ Run) as NoFinishedHolds.
  destruct command as [| | |id slot event| |]; try contradiction.
  cbn [next]. unfold modify.
  destruct (D.get s id) as [w|] eqn:Found; [|reflexivity].
  cbn [D.then_check]. destruct (D.get (drafts w) slot) as [a|] eqn:Draft; [|reflexivity].
  cbn [D.then_check].
  unfold complete in Complete. apply andb_true_iff in Complete as [Settled _].
  unfold settled in Settled. rewrite forallb_forall in Settled.
  pose proof (Settled _ (D.get_recorded _ _ _ Found)) as Watch.
  unfold watch_settled in Watch. rewrite forallb_forall in Watch.
  specialize (Watch _ (D.get_recorded _ _ _ Draft)). cbn [fst snd] in Watch.
  apply orb_true_iff in Watch as [FinishedTest|ShownTest].
  - apply phase_is_exact in FinishedTest.
    pose proof (NoFinishedHolds _ _ Found _ _ Draft FinishedTest) as Unheld.
    now rewrite (inert_finished_draft_refuses_cleanup _ _ _ _ FinishedTest Unheld Ready).
  - repeat rewrite andb_true_iff in ShownTest. destruct ShownTest as [[[Open Pointed] ShownTest] Idle].
    apply negb_true_iff in Open. apply phase_is_exact in ShownTest.
    now rewrite (retained_shown_draft_refuses_cleanup _ _ _ _ Open Pointed ShownTest Idle Ready).
Qed.
End CleanupEndpoint.
Print Assumptions CleanupEndpoint.accepted_managed_run_has_no_finished_holds.
Print Assumptions CleanupEndpoint.reachable_managed_complete_excludes_ready_idle_cleanup.
