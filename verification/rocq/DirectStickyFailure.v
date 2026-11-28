(** A recorded failure blocks the same capture until the instance is
    explicitly restarted. Intervening operations may finish or remove it. *)
From Stdlib Require Import List Bool PeanoNat.
Require DirectLifecycle DirectTableDomain DirectGenerationBudget.
Import ListNotations.

Module StickyFailure.
Module D := DirectLifecycle.DirectReplay.
Module T := DirectTableDomain.DirectTableKeys.
Module G := DirectGenerationBudget.DirectBudget.

Definition saved_view_at s i := option_map D.failed_view (D.get (D.instances s) i).

Definition failed_or_absent s i captured :=
  saved_view_at s i = None \/ saved_view_at s i = Some (Some captured).

Definition retains_failure i command :=
  command <> D.Request i D.Restart /\ forall g v, command <> D.Begin i g v.

Lemma close_batch_keeps_saved_view s tree i :
  saved_view_at (D.close_batch s tree) i = saved_view_at s i.
Proof.
  unfold saved_view_at, D.close_batch, D.get. cbn [D.with_instances D.with_episodes D.instances].
  induction (D.instances s) as [|[id x] rows IH]; [reflexivity|].
  cbn [map find fst]. destruct (i =? id); [|exact IH].
  cbn [option_map snd]. destruct (D.parent_generation x); [|reflexivity].
  destruct (D.member n tree); reflexivity.
Qed.

Lemma saved_failure_if_current_record s i captured x :
  failed_or_absent s i captured -> D.get (D.instances s) i = Some x ->
  D.failed_view x = Some captured.
Proof.
  unfold failed_or_absent, saved_view_at. intros Status Found.
  rewrite Found in Status. cbn [option_map] in Status. destruct Status as [Impossible|Exact]; congruence.
Qed.

Lemma accepted_step_retains_saved_failure s command after i captured :
  D.next s command = Some after -> retains_failure i command ->
  In i (D.used_instances s) -> failed_or_absent s i captured ->
  In i (D.used_instances after) /\ failed_or_absent after i captured.
Proof.
  intros Step [NoRestart NoBegin] Allocated Sticky.
  destruct command; try solve [
    apply D.atomic_close_checks_exact_tree in Step as [_ ->]; split; [exact Allocated|];
    unfold failed_or_absent; now rewrite close_batch_keeps_saved_view ].
  all: T.expose_direct_write s Step.
  all: split; [cbn [D.used_instances D.with_instances D.with_episodes D.with_calls D.with_routing
    D.set_instance D.set_episode D.add_episode D.add_instance D.add_token D.add_call]; auto using in_cons|].
  all: unfold failed_or_absent, saved_view_at;
    cbn [D.instances D.with_instances D.with_episodes D.with_calls D.with_routing
      D.set_instance D.set_episode D.add_episode D.add_instance D.add_token D.add_call].
  all: try exact Sticky.
  all: try match goal with
  | |- context [D.get (D.drop ?table ?target) ?query] =>
      destruct (Nat.eq_dec target query) as [->|Different];
      [rewrite D.get_drop_same; now left|rewrite G.looked_up_drop_preserves_other by exact Different; exact Sticky]
  end.
  all: rewrite G.looked_up_put;
    match goal with |- context [Nat.eqb ?target ?query] =>
      destruct (target =? query) eqn:Same; [apply Nat.eqb_eq in Same; try subst target|exact Sticky]
    end.
  all: try solve [exfalso; eapply NoBegin; reflexivity].
  all: try solve [exfalso; apply NoRestart; reflexivity].
  all: try solve [
    right; f_equal;
    cbn [D.failed_view D.mark_unwanted D.instance_update];
    eapply saved_failure_if_current_record; [exact Sticky|eassumption] ].
  all: try solve [
    exfalso; apply D.member_spec in Allocated;
    rewrite !andb_true_iff in Guard; rewrite Allocated in Guard; intuition discriminate ].
  all: unfold D.instance_of in *; rewrite Same in *.
  all: try solve [
    right; f_equal; cbn [D.failed_view D.instance_update];
    eapply saved_failure_if_current_record; [exact Sticky|eassumption] ].
  match goal with
  | Found : D.get (D.instances ?state) ?id = Some ?x |- _ =>
      pose proof (saved_failure_if_current_record _ _ _ _ Sticky Found) as Failed
  end.
  unfold D.no_fault in Guard. rewrite Failed in Guard.
  rewrite !andb_true_iff in Guard. intuition discriminate.
Qed.

Lemma accepted_suffix_retains_saved_failure before word after i captured :
  D.run_checked before word = Some after ->
  Forall (retains_failure i) word ->
  In i (D.used_instances before) -> failed_or_absent before i captured ->
  In i (D.used_instances after) /\ failed_or_absent after i captured.
Proof.
  revert before.
  induction word as [|command rest IH]; intros before Run Allowed Allocated Sticky; cbn [D.run_checked] in Run.
  - inversion Run; subst; auto.
  - destruct (D.next before command) as [middle|] eqn:Step; [|discriminate].
    cbn [D.then_check] in Run. inversion Allowed as [|? ? Head Tail]; subst.
    destruct (accepted_step_retains_saved_failure _ _ _ _ _ Step Head Allocated Sticky).
    now apply (IH _ Run Tail).
Qed.

Lemma accepted_fault_saves_capture s after generation episode :
  D.next s (D.Fault generation) = Some after ->
  D.episode_at s generation = Some episode ->
  saved_view_at after (D.owner_instance episode) = Some (Some (D.view episode)).
Proof.
  cbn [D.next]. destruct (D.active_batch (D.routing_state s)); [discriminate|].
  cbn [D.ordinary_next]. intros Accepted Found. rewrite Found in Accepted.
  cbn [D.then_check] in Accepted. unfold D.note_fault in Accepted.
  destruct (D.instance_of s episode); cbn [D.then_check] in Accepted; [|discriminate].
  apply D.guarded_accept in Accepted as [_ ->].
  unfold saved_view_at. cbn [D.set_instance D.with_instances D.instances].
  now rewrite D.get_put_same.
Qed.

Lemma accepted_begin_cannot_reuse_saved_failure s after i generation captured :
  D.next s (D.Begin i generation captured) = Some after ->
  ~ failed_or_absent s i captured.
Proof.
  cbn [D.next]. destruct (D.active_batch (D.routing_state s)); [discriminate|].
  cbn [D.ordinary_next]. unfold D.begin_generation.
  destruct (D.get (D.instances s) i) as [x|] eqn:Found; cbn [D.then_check]; [|discriminate].
  destruct (D.definition_of s x) as [row|]; cbn [D.then_check]; [|discriminate].
  destruct (D.compute_view s x) as [expected|]; cbn [D.then_check]; [|discriminate].
  intros Accepted Sticky. apply D.guarded_accept in Accepted as [Guard _].
  rewrite !andb_true_iff, D.eq_view_spec in Guard. destruct Guard as [[[_ CanBegin] ->] _].
  pose proof (saved_failure_if_current_record _ _ _ _ Sticky Found) as Failed.
  unfold D.new_attempt in CanBegin. rewrite Failed in CanBegin.
  assert (Same : D.eq_view expected expected = true) by (apply D.eq_view_spec; reflexivity).
  rewrite Same in CanBegin. destruct (D.is_wanted x), (D.current_generation x); discriminate.
Qed.

Lemma restart_command_dec i command : {D.Request i D.Restart = command} + {D.Request i D.Restart <> command}.
Proof.
  destruct command; try (right; discriminate).
  destruct request.
  - destruct (Nat.eq_dec i instance) as [->|Different]; [now left|right; congruence].
  - right. discriminate.
Qed.

Lemma member_restart_dec i word : {In (D.Request i D.Restart) word} + {~ In (D.Request i D.Restart) word}.
Proof.
  induction word as [|command rest [Present|Absent]].
  - right. cbn [In]. auto.
  - left. now right.
  - destruct (restart_command_dec i command) as [Same|Different].
    + left. now left.
    + right. intros [Equal|Tail]; congruence.
Qed.

Theorem retry_after_saved_failure_requires_changed_capture_or_restart
    before word after resumed i generation original captured :
  In i (D.used_instances before) -> failed_or_absent before i original ->
  D.run_checked before word = Some after ->
  Forall (fun command => forall g v, command <> D.Begin i g v) word ->
  D.next after (D.Begin i generation captured) = Some resumed ->
  captured <> original \/ In (D.Request i D.Restart) word.
Proof.
  intros Allocated Sticky Run NoBegin Resume.
  destruct (member_restart_dec i word) as [Restart|NoRestart].
  - now right.
  - left. intro Same. subst captured.
    apply (accepted_begin_cannot_reuse_saved_failure _ _ _ _ _ Resume).
    assert (Allowed : Forall (retains_failure i) word).
    { apply Forall_forall. intros command Present. split.
      - intro Starts. subst command. contradiction.
      - now apply Forall_forall with (x := command) in NoBegin. }
    exact (proj2 (accepted_suffix_retains_saved_failure _ _ _ _ _ Run Allowed Allocated Sticky)).
Qed.

End StickyFailure.

Print Assumptions StickyFailure.retry_after_saved_failure_requires_changed_capture_or_restart.
