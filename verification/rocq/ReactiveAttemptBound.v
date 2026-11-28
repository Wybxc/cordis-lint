(** Revision credits and distinct accepted launches in the managed replay. *)
From Stdlib Require Import List Bool PeanoNat Lia.
Require ManagedUpdateReplay PublishedObservation.
Import ListNotations.

Module AttemptBound.
Module M := ManagedUpdateReplay.ManagedUpdate.
Module D := M.D.
Module B := PublishedObservation.SealedReads.

Definition credit (state : M.State) watcher :=
  match D.get state watcher with Some record => S (M.revision record) | None => 0 end.

Definition credits_at watcher command :=
  match command with
  | M.Register id _ _ _ | M.Revision id _ _ => if Nat.eqb watcher id then 1 else 0
  | _ => 0
  end.

Lemma credit_other_set s watcher target entry :
  watcher <> target -> credit (D.put s target entry) watcher = credit s watcher.
Proof. unfold credit. intros Other. now rewrite B.get_put_other by congruence. Qed.

Lemma draft_commands_preserve_watch_revision w id draft event after :
  M.draft_step w id draft event = Some after -> M.revision after = M.revision w.
Proof.
  destruct event as [ordinal event|success|revision| |call|call|]; cbn [M.draft_step].
  - destruct (M.lease_step w draft ordinal event); [|discriminate]. intros [= <-]; reflexivity.
  - intros Step. apply D.guarded_accept in Step as [_ ->]. reflexivity.
  - destruct (M.phase_is draft M.Ready && M.current w draft && (revision =? M.revision w)); [|discriminate].
    destruct (M.when_has_lease draft M.S.Publish); [|discriminate]. intros [= <-]; reflexivity.
  - destruct (M.phase_is draft M.Rejected || (M.phase_is draft M.Ready && negb (M.current w draft)) ||
      (M.phase_is draft M.Shown && (M.closed w || negb (M.points_to w id)))); [|discriminate].
    destruct (M.when_has_lease draft M.S.Close); [|discriminate].
    destruct (M.points_to w id); intros [= <-]; reflexivity.
  - intros Step. apply D.guarded_accept in Step as [_ ->]. reflexivity.
  - intros Step. apply D.guarded_accept in Step as [_ ->]. reflexivity.
  - destruct (M.phase_is draft M.Retired && M.idle draft); [|discriminate].
    destruct (M.when_has_lease draft M.S.Dispose); [|discriminate]. intros [= <-]; reflexivity.
Qed.

Theorem credit_rises_exactly_on_registration_or_revision s command after watcher :
  M.next s command = Some after ->
  credit after watcher = credit s watcher + credits_at watcher command.
Proof.
  destruct command as [target owner provider tokens|target revision tokens|target revision id|target id event|target|];
    cbn [M.next credits_at].
  - intros Step. apply D.guarded_accept in Step as [Tests ->].
    destruct (Nat.eq_dec watcher target) as [->|Other].
    + rewrite Nat.eqb_refl. unfold credit. rewrite D.get_put_same.
      apply andb_true_iff in Tests as [Fresh _]. apply negb_true_iff in Fresh.
      unfold D.has in Fresh. destruct (D.get s target); [discriminate|reflexivity].
    + apply Nat.eqb_neq in Other as Diff. rewrite Diff, credit_other_set by assumption. lia.
  - intros Step. apply M.modify_checks_watch in Step as (old & later & At & Update & ->).
    destruct (Nat.eq_dec watcher target) as [->|Other].
    + rewrite Nat.eqb_refl. unfold credit. rewrite D.get_put_same, At.
      apply D.guarded_accept in Update as [Tests ->].
      rewrite !andb_true_iff in Tests. destruct Tests as [[[_ Fresh] _] _].
      apply Nat.eqb_eq in Fresh. cbn [M.with_revision M.revision]. lia.
    + apply Nat.eqb_neq in Other as Diff. rewrite Diff, credit_other_set by assumption. lia.
  - intros Step. apply M.modify_checks_watch in Step as (old & later & At & Edit & ->).
    destruct (Nat.eq_dec watcher target) as [->|Other].
    + unfold credit. rewrite D.get_put_same, At.
      apply D.guarded_accept in Edit as [_ ->]. cbn [M.remember M.with_drafts M.revision]. lia.
    + rewrite credit_other_set by assumption. lia.
  - intros Step. apply M.modify_checks_watch in Step as (old & later & At & Edit & ->).
    destruct (Nat.eq_dec watcher target) as [->|Other].
    + unfold credit. rewrite D.get_put_same, At.
      cbn [D.then_check] in Edit. destruct (D.get (M.drafts old) id) as [draft|]; [|discriminate].
      apply draft_commands_preserve_watch_revision in Edit. lia.
    + rewrite credit_other_set by assumption. lia.
  - intros Step. apply M.modify_checks_watch in Step as (old & later & At & Edit & ->).
    destruct (Nat.eq_dec watcher target) as [->|Other].
    + unfold credit. rewrite D.get_put_same, At.
      apply D.guarded_accept in Edit as [_ ->]. cbn [M.close_watch M.revision]. lia.
    + rewrite credit_other_set by assumption. lia.
  - intros Step. apply D.guarded_accept in Step as [_ ->]. lia.
Qed.

Fixpoint credit_word watcher word :=
  match word with
  | [] => 0
  | command :: tail => credits_at watcher command + credit_word watcher tail
  end.

Theorem replay_revision_credit_is_exact s word after watcher :
  M.run s word = Some after ->
  credit after watcher = credit s watcher + credit_word watcher word.
Proof.
  revert s. induction word as [|command rest IH]; intros s Accepted; cbn [M.run credit_word] in *.
  - inversion Accepted; subst. lia.
  - destruct (M.next s command) as [middle|] eqn:Step; [|discriminate].
    cbn [D.then_check] in Accepted.
    rewrite (IH _ Accepted), (credit_rises_exactly_on_registration_or_revision _ _ _ watcher Step). lia.
Qed.

Definition same_capture before after :=
  M.captured_revision before = M.captured_revision after /\ M.captured_tokens before = M.captured_tokens after.

Lemma optional_lease_frames_capture a action after :
  M.when_has_lease a action = Some after -> same_capture a after.
Proof.
  unfold M.when_has_lease. destruct (M.lease a) as [l|]; [|intros [= <-]; split; reflexivity].
  destruct (M.S.local_next l action); [|discriminate]. intros [= <-]; split; reflexivity.
Qed.

Lemma update_lease_frames_capture a l ordinal action after :
  M.update_lease a l ordinal action = Some after -> same_capture a after.
Proof.
  unfold M.update_lease. destruct (M.S.local_next l (M.lease_action ordinal action)); [|discriminate].
  intros [= <-]; split; reflexivity.
Qed.

Lemma start_lease_frames_capture w a ordinal after :
  M.start_lease w a ordinal = Some after -> same_capture a after.
Proof.
  unfold M.start_lease. destruct (M.lease a);
    try match goal with |- context [M.S.local_next ?s ?effect] =>
      destruct (M.S.local_next s effect) eqn:? end; try discriminate.
  all: cbn [D.then_check];
    try match goal with |- context [M.S.local_next ?s ?effect] =>
      destruct (M.S.local_next s effect) eqn:? end; try discriminate.
  all: intros [= <-]; split; reflexivity.
Qed.

Lemma lease_frames_capture w a ordinal action after :
  M.lease_step w a ordinal action = Some after -> same_capture a after.
Proof.
  unfold M.lease_step. destruct (M.lease_allowed w a action); [|discriminate].
  destruct action; try solve [apply start_lease_frames_capture].
  all: destruct (M.lease a); [apply update_lease_frames_capture|discriminate].
Qed.

Lemma draft_after_frames_capture w id a event later :
  M.draft_step w id a event = Some later ->
  exists updated, M.drafts later = D.put (M.drafts w) id updated /\ same_capture a updated.
Proof.
  destruct event as [ordinal event|success|revision| |call|call|]; cbn [M.draft_step].
  - destruct (M.lease_step w a ordinal event) eqn:Ready; [|discriminate]. intros [= <-].
    eexists; split; [reflexivity|now apply lease_frames_capture in Ready].
  - intros Step. apply D.guarded_accept in Step as [_ ->]. eexists; split; [reflexivity|split; reflexivity].
  - destruct (M.phase_is a M.Ready && M.current w a && (revision =? M.revision w)); [|discriminate].
    destruct (M.when_has_lease a M.S.Publish) eqn:Ready; [|discriminate]. intros [= <-].
    eexists; split; [reflexivity|now apply optional_lease_frames_capture in Ready].
  - destruct (M.phase_is a M.Rejected || (M.phase_is a M.Ready && negb (M.current w a)) ||
      (M.phase_is a M.Shown && (M.closed w || negb (M.points_to w id)))); [|discriminate].
    destruct (M.when_has_lease a M.S.Close) eqn:Ready; [|discriminate].
    destruct (M.points_to w id); intros [= <-].
    all: eexists; split; [reflexivity|now apply optional_lease_frames_capture in Ready].
  - intros Step. apply D.guarded_accept in Step as [_ ->]. eexists; split; [reflexivity|split; reflexivity].
  - intros Step. apply D.guarded_accept in Step as [_ ->]. eexists; split; [reflexivity|split; reflexivity].
  - destruct (M.phase_is a M.Retired && M.idle a); [|discriminate].
    destruct (M.when_has_lease a M.S.Dispose) eqn:Ready; [|discriminate]. intros [= <-].
    eexists; split; [reflexivity|now apply optional_lease_frames_capture in Ready].
Qed.

Definition attempted s watcher rev :=
  exists w id draft, D.get s watcher = Some w /\ D.get (M.drafts w) id = Some draft /\
    M.captured_revision draft = rev.

Theorem attempted_revision_persists s command after watcher revision :
  attempted s watcher revision -> M.next s command = Some after ->
  attempted after watcher revision.
Proof.
  intros (w & id & before & At & Draft & Stamp).
  destruct command as [target owner provider tokens|target rev tokens|target rev slot|target slot event|target|]; cbn [M.next].
  - intros Accepted. apply D.guarded_accept in Accepted as [Guard ->].
    destruct (Nat.eq_dec watcher target) as [->|Other].
    + apply andb_true_iff in Guard as [Fresh _]. apply negb_true_iff in Fresh.
      unfold D.has in Fresh. now rewrite At in Fresh.
    + exists w, id, before. rewrite B.get_put_other by congruence. auto.
  - intros Accepted. apply M.modify_checks_watch in Accepted as (old & later & Found & Update & ->).
    destruct (Nat.eq_dec watcher target) as [->|Other].
    + rewrite At in Found. injection Found as <-. apply D.guarded_accept in Update as [_ ->].
      exists (M.with_revision w rev tokens), id, before. now rewrite D.get_put_same.
    + exists w, id, before. rewrite B.get_put_other by congruence. auto.
  - intros Accepted. apply M.modify_checks_watch in Accepted as (old & later & Found & Begin & ->).
    destruct (Nat.eq_dec watcher target) as [->|Other].
    + rewrite At in Found. injection Found as <-.
      apply D.guarded_accept in Begin as [Checks ->]. rewrite !andb_true_iff in Checks.
      destruct Checks as [[[_ _] Fresh] _]. apply negb_true_iff in Fresh.
      assert (slot <> id) as Different.
      { intros ->. unfold D.has in Fresh. now rewrite Draft in Fresh. }
      exists (M.remember w slot (M.draft rev (M.tokens w) M.Running None [])), id, before.
      rewrite D.get_put_same. cbn [M.remember M.with_drafts M.drafts].
      rewrite B.get_put_other by congruence. auto.
    + exists w, id, before. rewrite B.get_put_other by congruence. auto.
  - intros Accepted. apply M.modify_checks_watch in Accepted as (old & later & Found & Step & ->).
    destruct (Nat.eq_dec watcher target) as [->|Other].
    + rewrite At in Found. injection Found as <-.
      destruct (D.get (M.drafts w) slot) as [entry|] eqn:Entry; [|discriminate].
      cbn [D.then_check] in Step. apply draft_after_frames_capture in Step as (updated & Frame & Exact).
      destruct (Nat.eq_dec slot id) as [->|Distinct].
      * rewrite Draft in Entry. injection Entry as <-.
        exists later, id, updated. rewrite D.get_put_same, Frame, D.get_put_same.
        destruct Exact as [Rev _]. repeat split; congruence.
      * exists later, id, before. rewrite D.get_put_same, Frame, B.get_put_other by congruence.
        auto.
    + exists w, id, before. rewrite B.get_put_other by congruence. auto.
  - intros Accepted. apply M.modify_checks_watch in Accepted as (old & later & Found & Close & ->).
    destruct (Nat.eq_dec watcher target) as [->|Other].
    + rewrite At in Found. injection Found as <-. apply D.guarded_accept in Close as [_ ->].
      exists (M.close_watch w), id, before. now rewrite D.get_put_same.
    + exists w, id, before. rewrite B.get_put_other by congruence. auto.
  - intros Accepted. apply D.guarded_accept in Accepted as [_ ->]. exists w, id, before. auto.
Qed.

Theorem accepted_attempt_marks_current_revision s watcher revision id after :
  M.next s (M.Attempt watcher revision id) = Some after ->
  attempted after watcher revision /\ revision < credit s watcher.
Proof.
  cbn [M.next]. intros Accepted.
  apply M.modify_checks_watch in Accepted as (w & later & At & Begin & ->).
  apply D.guarded_accept in Begin as [Guard ->]. rewrite !andb_true_iff in Guard.
  destruct Guard as [[[_ Current] _] _]. apply Nat.eqb_eq in Current.
  split.
  - exists (M.remember w id (M.draft revision (M.tokens w) M.Running None [])), id,
      (M.draft revision (M.tokens w) M.Running None []). rewrite D.get_put_same. cbn [M.remember M.with_drafts M.drafts].
    rewrite D.get_put_same. repeat split; reflexivity.
  - unfold credit. rewrite At. lia.
Qed.

Theorem attempted_revision_refuses_another_launch s watcher rev slot :
  attempted s watcher rev -> M.next s (M.Attempt watcher rev slot) = None.
Proof.
  intros (watch & previous & draft & At & Found & Rev). cbn [M.next].
  unfold M.modify. rewrite At. cbn [D.then_check].
  assert (existsb (fun '(_, attempt) => M.captured_revision attempt =? rev) (M.drafts watch) = true) as Prior.
  { apply existsb_exists. exists (previous, draft). split.
    - now apply D.get_recorded.
    - cbn [fst snd]. now apply Nat.eqb_eq. }
  unfold D.guarded. now rewrite Prior, andb_false_r.
Qed.

Definition attempt_at watcher cmd :=
  match cmd with
  | M.Attempt owner revision _ => if Nat.eqb watcher owner then Some revision else None
  | _ => None
  end.
Fixpoint attempts_at watcher word :=
  match word with
  | [] => []
  | command :: rest =>
      match attempt_at watcher command with Some r => r :: attempts_at watcher rest | None => attempts_at watcher rest end
  end.

Lemma command_attempt_at_spec watcher command revision :
  attempt_at watcher command = Some revision ->
  exists id, command = M.Attempt watcher revision id.
Proof.
  destruct command; try discriminate. cbn [attempt_at].
  destruct (watcher =? id) eqn:Same; [|discriminate].
  apply Nat.eqb_eq in Same as ->. intros [= <-]. eauto.
Qed.

Lemma already_attempted_never_reappears state word final watcher revision :
  attempted state watcher revision -> M.run state word = Some final ->
  ~ In revision (attempts_at watcher word).
Proof.
  revert state. induction word as [|command rest IH]; intros state Prior Run; cbn [M.run attempts_at] in *.
  - tauto.
  - destruct (M.next state command) as [next|] eqn:Accepted; [|discriminate].
    cbn [D.then_check] in Run.
    pose proof (attempted_revision_persists _ _ _ _ _ Prior Accepted) as Preserved.
    destruct (attempt_at watcher command) as [reported|] eqn:Head.
    + intros [<-|Later].
      * apply command_attempt_at_spec in Head as [id ->].
        rewrite (attempted_revision_refuses_another_launch _ _ _ id Prior) in Accepted. discriminate.
      * exact (IH _ Preserved Run Later).
    + exact (IH _ Preserved Run).
Qed.

Theorem actual_accepted_launches_have_distinct_revisions state word final watcher :
  M.run state word = Some final -> NoDup (attempts_at watcher word).
Proof.
  revert state. induction word as [|command rest IH]; intros state Run; cbn [M.run attempts_at] in *.
  - constructor.
  - destruct (M.next state command) as [next|] eqn:Accepted; [|discriminate].
    cbn [D.then_check] in Run.
    destruct (attempt_at watcher command) as [reported|] eqn:Head; [|eauto].
    constructor; [|eauto].
    apply command_attempt_at_spec in Head as [id ->].
    apply accepted_attempt_marks_current_revision in Accepted as [Handled _].
    exact (already_attempted_never_reappears _ _ _ _ _ Handled Run).
Qed.

Lemma actual_accepted_launch_revision_is_below_final_credit state word final watcher :
  M.run state word = Some final ->
  Forall (fun revision => revision < credit final watcher) (attempts_at watcher word).
Proof.
  revert state. induction word as [|command rest IH]; intros state Run; cbn [M.run attempts_at] in *.
  - constructor.
  - destruct (M.next state command) as [next|] eqn:Accepted; [|discriminate].
    cbn [D.then_check] in Run.
    destruct (attempt_at watcher command) as [reported|] eqn:Head; [|eauto].
    constructor; [|eauto].
    pose proof (replay_revision_credit_is_exact _ _ _ watcher Run) as Tail.
    pose proof (credit_rises_exactly_on_registration_or_revision _ _ _ watcher Accepted) as Current.
    apply command_attempt_at_spec in Head as [id ->].
    apply accepted_attempt_marks_current_revision in Accepted as [_ Bound]. lia.
Qed.

Theorem finite_watch_updates_bound_all_new_attempts word final watcher :
  M.run M.initial word = Some final ->
  length (attempts_at watcher word) <= credit_word watcher word.
Proof.
  intro Run.
  pose proof (actual_accepted_launches_have_distinct_revisions _ _ _ watcher Run) as Distinct.
  pose proof (actual_accepted_launch_revision_is_below_final_credit _ _ _ watcher Run) as Below.
  pose proof (replay_revision_credit_is_exact _ _ _ watcher Run) as Credits.
  change (credit final watcher = 0 + credit_word watcher word) in Credits.
  rewrite Forall_forall in Below.
  assert (incl (attempts_at watcher word) (seq 0 (credit final watcher))) as Finite.
  { intros revision Attempted. apply in_seq. specialize (Below _ Attempted). lia. }
  pose proof (NoDup_incl_length Distinct Finite). rewrite length_seq, Credits in H. lia.
Qed.

End AttemptBound.

Print Assumptions AttemptBound.replay_revision_credit_is_exact.
Print Assumptions AttemptBound.actual_accepted_launches_have_distinct_revisions.
Print Assumptions AttemptBound.finite_watch_updates_bound_all_new_attempts.
