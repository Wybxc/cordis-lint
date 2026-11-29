(** An attachment holds both exact endpoint generations until the checked
    word physically removes its own immutable instance. *)
From Stdlib Require Import List Bool PeanoNat.
Require ReactionReplay JointLifecycle JointDirectProjection DirectGenerationBudget
  PublishedObservation RetirementScheduling.
Import ListNotations ReactionReplay JointLifecycle JointReplay DirectGenerationBudget
  PublishedObservation JointDirectProjection.DirectProjection.

Module AttachmentTrace.
Local Abbreviation direct s := (ReactionCheck.direct s).
Local Abbreviation rows s := (ReactionCheck.attachments s).
Local Abbreviation attached s i := (ReactionCheck.attached_instance s i).
Definition physical action := ReactionCheck.Ordinary (Lifecycle action).
Definition removal instance := physical (D.Remove instance).

Lemma accepted_plain_frames_rows s command after :
  ReactionCheck.plain s command = Some after -> rows after = rows s.
Proof.
  unfold ReactionCheck.plain. destruct (JointReplay.next (ReactionCheck.joined s) command);
    [now intros [= <-]|discriminate].
Qed.

Lemma accepted_custom_frames_rows s command kind candidate after :
  ReactionCheck.checked_custom s command kind candidate = Some after -> rows after = rows s.
Proof.
  unfold ReactionCheck.checked_custom.
  destruct (outside_admission_batch (ReactionCheck.joined s)); cbn [D.then_check]; [|discriminate].
  destruct candidate as [d|]; cbn [D.then_check]; [|discriminate].
  destruct (ReactionCheck.custom_lifecycle (ReactionCheck.joined s) d kind);
    cbn [D.then_check]; [|discriminate].
  destruct (ordered_plan _ _ _), (projection_plan _ _), (observation_plan _ _), (realm_plan _ _),
    (startup_plan _ _) as [[tokens actions]|]; cbn [D.then_check]; try discriminate.
  destruct (execute_startup (startup_ledger (ReactionCheck.joined s)) actions); cbn [D.then_check];
    [now intros [= <-]|discriminate].
Qed.

Local Ltac frames_rows Accepted := first
  [ exact (accepted_plain_frames_rows _ _ _ Accepted)
  | exact (accepted_custom_frames_rows _ _ _ _ _ Accepted)
  | lazymatch type of Accepted with
    | (if ?check then _ else _) = Some _ =>
        destruct check in Accepted; [frames_rows Accepted|frames_rows Accepted]
    | D.then_check ?check _ = Some _ =>
        destruct check in Accepted; cbn [D.then_check] in Accepted;
          [frames_rows Accepted|discriminate]
    | None = Some _ => discriminate
    end ].

Lemma accepted_ordinary_frames_other_rows s command after instance :
  ReactionCheck.ordinary s command = Some after ->
  ReactionCheck.Ordinary command <> removal instance ->
  attached after instance = attached s instance.
Proof.
  intros Accepted Other.
  assert (Frame : rows after = rows s -> attached after instance = attached s instance).
  { intro Same. unfold ReactionCheck.attached_instance. now rewrite Same. }
  destruct command as [event| | | | | | | | | | | | | | | | | | | | | | | | | ];
    try solve [cbn [ReactionCheck.ordinary] in Accepted; apply Frame; frames_rows Accepted].
  destruct event; cbn [ReactionCheck.ordinary] in Accepted.
  all: try solve [apply Frame; frames_rows Accepted].
  - cbn [D.then_check] in Accepted.
    match type of Accepted with context [JointReplay.next ?joint ?remove] =>
      destruct (JointReplay.next joint remove) in Accepted; cbn [D.then_check] in Accepted;
      [|discriminate]
    end.
    injection Accepted as <-. unfold ReactionCheck.attached_instance. cbn [ReactionCheck.attachments].
    apply DirectBudget.looked_up_drop_preserves_other. intro Same. apply Other. now subst.
Qed.

Lemma accepted_new_attachment_frames_old_row s owner subject lane index child fresh after instance saved :
  ReactionCheck.admit_attachment s owner subject lane index child fresh = Some after ->
  attached s instance = Some saved -> attached after instance = Some saved.
Proof.
  unfold ReactionCheck.admit_attachment.
  destruct (outside_admission_batch (ReactionCheck.joined s)); cbn [D.then_check]; [|discriminate].
  destruct (D.episode_at (direct s) owner) as [p|]; cbn [D.then_check]; [|discriminate].
  destruct (D.episode_at (direct s) subject) as [q|]; cbn [D.then_check]; [|discriminate].
  destruct (ReactionCheck.exact_edge s p child lane index) as [edge|]; cbn [D.then_check]; [|discriminate].
  destruct (ReactionCheck.compute_view (direct s) (D.new_instance child (D.AtSpawn owner fresh))
    (Some (lane, subject))); cbn [D.then_check]; [|discriminate].
  intros Accepted Saved. apply D.guarded_accept in Accepted as [Checks ->].
  rewrite !andb_true_iff, !negb_true_iff in Checks.
  assert (D.has (rows s) fresh = false) as Empty by tauto.
  assert (instance <> fresh) as Distinct.
  { intros ->. unfold D.has in Empty. unfold ReactionCheck.attached_instance in Saved.
    rewrite Saved in Empty. discriminate. }
  unfold ReactionCheck.attached_instance. cbn [ReactionCheck.attachments].
  now rewrite SealedReads.get_put_other by exact Distinct.
Qed.

Theorem accepted_nonremove_keeps_attachment s command after instance saved :
  ReactionCheck.next s command = Some after -> command <> removal instance ->
  attached s instance = Some saved -> attached after instance = Some saved.
Proof.
  destruct command as [command|command edges|owner subject lane index child fresh]; cbn [ReactionCheck.next].
  - intros Accepted Other Saved. now rewrite (accepted_ordinary_frames_other_rows _ _ _ _ Accepted Other).
  - unfold ReactionCheck.declare_reactions.
    destruct (ReactionCheck.declaration_subject command), (JointReplay.next (ReactionCheck.joined s) command);
      cbn [D.then_check]; try discriminate.
    intros Accepted _ Saved. apply D.guarded_accept in Accepted as [_ ->]. exact Saved.
  - intros Accepted _ Saved. eapply accepted_new_attachment_frames_old_row; eassumption.
Qed.

Theorem accepted_attachment_removal_is_physical s instance after :
  ReactionCheck.next s (removal instance) = Some after ->
  D.next (direct s) (D.Remove instance) = Some (direct after) /\
  (exists x, D.get (D.instances (direct s)) instance = Some x /\
    D.is_wanted x = false /\ D.current_generation x = None) /\
  D.get (D.instances (direct after)) instance = None /\ attached after instance = None.
Proof.
  cbn [removal physical ReactionCheck.next ReactionCheck.ordinary].
  destruct (JointReplay.next (ReactionCheck.joined s) (Lifecycle (D.Remove instance))) as [joined|] eqn:Accepted;
    cbn [D.then_check]; [|discriminate].
  intros [= <-]. split; [exact (combined_step_keeps_exact_direct_state _ _ _ Accepted)|].
  pose proof (combined_step_keeps_exact_direct_state _ _ _ Accepted) as Remove.
  change (D.next (direct s) (D.Remove instance) = Some (JointReplay.direct joined)) in Remove.
  cbn [D.next] in Remove. destruct (D.active_batch (D.routing_state (direct s))); [discriminate|].
  cbn [D.ordinary_next] in Remove. unfold D.remove in Remove.
  destruct (D.get (D.instances (direct s)) instance) as [x|] eqn:At;
    cbn [D.then_check] in Remove; [|discriminate].
  apply D.guarded_accept in Remove as [Guard Frame].
  rewrite andb_true_iff, negb_true_iff in Guard. destruct Guard as [Unwanted Ended].
  split.
  - exists x. repeat split; try assumption. now destruct (D.current_generation x).
  - split.
    + change (D.get (D.instances (JointReplay.direct joined)) instance = None).
      rewrite Frame. apply D.get_drop_same.
    + apply D.get_drop_same.
Qed.
Inductive endpoint_cleanup (saved : ReactionCheck.Attachment) : ReactionCheck.Command -> Prop :=
| clean_endpoint g :
    (g = ReactionCheck.owner_generation saved \/ g = ReactionCheck.subject_generation saved) ->
    endpoint_cleanup saved (physical (D.Clean g))
| finish_endpoint g :
    (g = ReactionCheck.owner_generation saved \/ g = ReactionCheck.subject_generation saved) ->
    endpoint_cleanup saved (physical (D.Finish g)).

Lemma recorded_attachment_blocks_endpoint_cleanup s instance saved command :
  attached s instance = Some saved -> endpoint_cleanup saved command -> ReactionCheck.next s command = None.
Proof.
  intros At Cleanup.
  pose proof (ReactionCheck.recorded_attachment_refuses_endpoint_cleanup_and_finish _ _ _ At) as Protected.
  destruct Cleanup as [g [-> | ->]|g [-> | ->]]; tauto.
Qed.

Definition Receipt := (ReactionCheck.Command * bool)%type.
Definition observed_step (s : ReactionCheck.State) (receipt : Receipt) : option ReactionCheck.State :=
  let '(decision, after) := ReactionCheck.replay_one s (fst receipt) in
  D.guarded (Bool.eqb decision (snd receipt)) after.
Definition observed_run s word := RetirementScheduling.RetirementScheduling.run observed_step s word.

Definition accepted_removal instance (receipt : Receipt) :=
  match fst receipt with
  | ReactionCheck.Ordinary (Lifecycle (D.Remove other)) => snd receipt && Nat.eqb other instance
  | _ => false
  end.

Lemma accepted_removal_exact instance receipt :
  accepted_removal instance receipt = true <-> receipt = (removal instance, true).
Proof.
  split.
  - destruct receipt as [event decision]. destruct event as [joined| |]; try discriminate.
    destruct joined as [event| | | | | | | | | | | | | | | | | | | | | | | | | ]; try discriminate.
    destruct event; try discriminate. unfold accepted_removal. cbn [fst snd].
    intros Check. apply andb_true_iff in Check as [-> Same].
    apply Nat.eqb_eq in Same as ->. reflexivity.
  - intros ->. unfold accepted_removal, removal, physical. cbn [fst snd andb]. apply Nat.eqb_refl.
Qed.

Lemma observed_true_is_exact_next s command after :
  observed_step s (command, true) = Some after <-> ReactionCheck.next s command = Some after.
Proof.
  unfold observed_step, ReactionCheck.replay_one. cbn [fst snd].
  destruct (ReactionCheck.next s command) as [continued|]; cbn [D.guarded Bool.eqb]; intuition discriminate.
Qed.

Lemma observed_false_is_exact_stutter s command after :
  observed_step s (command, false) = Some after <-> ReactionCheck.next s command = None /\ after = s.
Proof.
  unfold observed_step, ReactionCheck.replay_one. cbn [fst snd].
  destruct (ReactionCheck.next s command) as [continued|]; cbn [D.guarded Bool.eqb]; intuition congruence.
Qed.

Theorem checked_receipts_keep_hold_until_same_instance_removal s word after instance saved :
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
      - apply observed_true_is_exact_next in Step.
        eapply accepted_nonremove_keeps_attachment; try eassumption.
        intro Same. subst command. rewrite (proj2 (accepted_removal_exact _ _) eq_refl) in Keep. discriminate.
      - apply observed_false_is_exact_stutter in Step as [_ ->]. exact Saved. }
    destruct (IH middle Still History Remaining) as [Last Later].
    split; [exact Last|]. constructor; [|exact Later].
    intro WasAccepted. subst decision. apply observed_true_is_exact_next in Step.
    intro Cleanup. rewrite (recorded_attachment_blocks_endpoint_cleanup _ _ _ _ Saved Cleanup) in Step.
    discriminate.
Qed.

Theorem accepted_endpoint_cleanup_requires_a_prior_accepted_physical_remove
    s prefix boundary command after instance saved :
  attached s instance = Some saved -> observed_run s prefix = Some boundary ->
  endpoint_cleanup saved command -> observed_step boundary (command, true) = Some after ->
  In (removal instance, true) prefix.
Proof.
  intros Saved History Cleanup Accepted.
  destruct (existsb (accepted_removal instance) prefix) eqn:Removed.
  - apply existsb_exists in Removed as (event & Here & Match).
    apply accepted_removal_exact in Match as ->. exact Here.
  - destruct (checked_receipts_keep_hold_until_same_instance_removal _ _ _ _ _ Saved History Removed)
      as [Still _]. apply observed_true_is_exact_next in Accepted.
    rewrite (recorded_attachment_blocks_endpoint_cleanup _ _ _ _ Still Cleanup) in Accepted. discriminate.
Qed.
End AttachmentTrace.

Print Assumptions AttachmentTrace.accepted_nonremove_keeps_attachment.
Print Assumptions AttachmentTrace.accepted_attachment_removal_is_physical.
Print Assumptions AttachmentTrace.checked_receipts_keep_hold_until_same_instance_removal.
Print Assumptions AttachmentTrace.accepted_endpoint_cleanup_requires_a_prior_accepted_physical_remove.
