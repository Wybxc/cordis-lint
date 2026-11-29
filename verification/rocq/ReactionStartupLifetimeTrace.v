(** Async startup receipts use the reaction lifetime trace with two extra
    map-preserving paths through the real joined checker. *)
From Stdlib Require Import List Bool.
Require ReactionReplay ReactionStartupReplay ReactionLifetimeTrace JointLifecycle RetirementScheduling.
Import ListNotations ReactionReplay ReactionStartupReplay ReactionLifetimeTrace JointLifecycle JointReplay.
Import AttachmentTrace.

Module StartupLifetimeTrace.
Local Abbreviation attached s i := (ReactionCheck.attached_instance s i).
Local Abbreviation direct s := (ReactionCheck.direct s).

Lemma accepted_startup_frames_attachments s generation raw after :
  ReactionStartup.check_startup s generation raw = Some after ->
  ReactionCheck.attachments after = ReactionCheck.attachments s.
Proof.
  destruct (ReactionStartup.prepare s generation) as [frame|] eqn:Prepared.
  - intro Accepted. apply (ReactionStartup.accepted_startup_check_projects_joint_and_restores_parent
      _ _ _ _ _ Prepared) in Accepted as (_ & _ & _ & _ & _ & _ & _ & Frame). exact Frame.
  - unfold ReactionStartup.check_startup. rewrite Prepared. discriminate.
Qed.

Theorem accepted_async_nonremove_keeps_attachment s command after instance saved :
  ReactionStartup.next s command = Some after -> command <> removal instance ->
  attached s instance = Some saved -> attached after instance = Some saved.
Proof.
  intros Accepted Other At. destruct command as [raw| |]; cbn [ReactionStartup.next] in Accepted;
    try solve [eapply accepted_nonremove_keeps_attachment; eassumption].
  destruct (ReactionStartup.startup_actor raw) as [[generation current]|] in Accepted;
    [|eapply accepted_nonremove_keeps_attachment; eassumption].
  destruct (ReactionCheck.is_attachment_generation s generation) in Accepted;
    [|eapply accepted_nonremove_keeps_attachment; eassumption].
  destruct current in Accepted.
  - apply accepted_startup_frames_attachments in Accepted.
    unfold ReactionCheck.attached_instance. now rewrite Accepted.
  - apply accepted_plain_frames_rows in Accepted.
    unfold ReactionCheck.attached_instance. now rewrite Accepted.
Qed.

Theorem accepted_async_attachment_removal_is_physical s instance after :
  ReactionStartup.next s (removal instance) = Some after ->
  D.next (direct s) (D.Remove instance) = Some (direct after) /\
  (exists x, D.get (D.instances (direct s)) instance = Some x /\
    D.is_wanted x = false /\ D.current_generation x = None) /\
  D.get (D.instances (direct after)) instance = None /\ attached after instance = None.
Proof. apply accepted_attachment_removal_is_physical. Qed.

Lemma async_cleanup_falls_through_baseline s saved command :
  endpoint_cleanup saved command -> ReactionStartup.next s command = ReactionCheck.next s command.
Proof. now destruct 1. Qed.

Lemma recorded_attachment_blocks_async_endpoint_cleanup s instance saved command :
  attached s instance = Some saved -> endpoint_cleanup saved command -> ReactionStartup.next s command = None.
Proof.
  intros At Cleanup. rewrite (async_cleanup_falls_through_baseline s saved command Cleanup).
  eapply recorded_attachment_blocks_endpoint_cleanup; eassumption.
Qed.

Definition observed_step s (receipt : Receipt) :=
  let '(decision, after) := ReactionStartup.replay_one s (fst receipt) in
  D.guarded (Bool.eqb decision (snd receipt)) after.
Definition observed_run s word := RetirementScheduling.RetirementScheduling.run observed_step s word.

Lemma observed_true_is_exact_async_next s command after :
  observed_step s (command, true) = Some after <-> ReactionStartup.next s command = Some after.
Proof.
  unfold observed_step, ReactionStartup.replay_one. cbn [fst snd].
  destruct (ReactionStartup.next s command) as [continued|]; cbn [D.guarded Bool.eqb]; intuition discriminate.
Qed.

Lemma observed_false_is_exact_async_stutter s command after :
  observed_step s (command, false) = Some after <-> ReactionStartup.next s command = None /\ after = s.
Proof.
  unfold observed_step, ReactionStartup.replay_one. cbn [fst snd].
  destruct (ReactionStartup.next s command) as [continued|]; cbn [D.guarded Bool.eqb]; intuition congruence.
Qed.

Theorem checked_async_receipts_keep_hold_until_same_instance_removal s word after instance saved :
  attached s instance = Some saved ->
  observed_run s word = Some after ->
  existsb (accepted_removal instance) word = false ->
  attached after instance = Some saved /\
  Forall (fun '(command, accepted) => accepted = true -> ~ endpoint_cleanup saved command) word.
Proof.
  revert s. induction word as [|[command decision] rest IH]; intros s Saved History NoRemove;
    cbn [observed_run RetirementScheduling.RetirementScheduling.run existsb] in *.
  - injection History as <-. split; [exact Saved|constructor].
  - destruct (observed_step s (command, decision)) as [middle|] eqn:Step;
      cbn [D.then_check] in History; [|discriminate].
    apply orb_false_iff in NoRemove as [Keep Remaining].
    assert (attached middle instance = Some saved) as Still.
    { destruct decision.
      - apply observed_true_is_exact_async_next in Step.
        eapply accepted_async_nonremove_keeps_attachment; try eassumption.
        intros ->. rewrite (proj2 (accepted_removal_exact _ _) eq_refl) in Keep. discriminate.
      - apply observed_false_is_exact_async_stutter in Step as [_ ->]. exact Saved. }
    destruct (IH middle Still History Remaining) as [Last Later].
    split; [exact Last|]. constructor; [|exact Later].
    intro WasAccepted. subst decision. apply observed_true_is_exact_async_next in Step.
    intro Cleanup. rewrite (recorded_attachment_blocks_async_endpoint_cleanup _ _ _ _ Saved Cleanup) in Step.
    discriminate.
Qed.

Theorem accepted_async_endpoint_cleanup_requires_a_prior_accepted_physical_remove
    s prefix boundary command after instance saved :
  attached s instance = Some saved -> observed_run s prefix = Some boundary ->
  endpoint_cleanup saved command -> observed_step boundary (command, true) = Some after ->
  In (removal instance, true) prefix.
Proof.
  intros Saved History Cleanup Accepted.
  destruct (existsb (accepted_removal instance) prefix) eqn:Removed.
  - apply existsb_exists in Removed as (event & Here & Match).
    apply accepted_removal_exact in Match as ->. exact Here.
  - destruct (checked_async_receipts_keep_hold_until_same_instance_removal _ _ _ _ _ Saved History Removed)
      as [Still _]. apply observed_true_is_exact_async_next in Accepted.
    rewrite (recorded_attachment_blocks_async_endpoint_cleanup _ _ _ _ Still Cleanup) in Accepted. discriminate.
Qed.
End StartupLifetimeTrace.

Print Assumptions StartupLifetimeTrace.accepted_async_nonremove_keeps_attachment.
Print Assumptions StartupLifetimeTrace.accepted_async_attachment_removal_is_physical.
Print Assumptions StartupLifetimeTrace.checked_async_receipts_keep_hold_until_same_instance_removal.
Print Assumptions StartupLifetimeTrace.accepted_async_endpoint_cleanup_requires_a_prior_accepted_physical_remove.
