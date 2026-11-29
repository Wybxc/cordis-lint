(** Failed activation rolls back the inverses its episode actually enrolled.
    The host interpretation uses the same exact-token removal as the upstream
    EventBus. Correspondence with a host's shared rows requires fresh row
    identities, successful exact row inverses, and a matching enrollment
    journal. This slice uses an uninterrupted cleanup word for one episode. *)
From Stdlib Require Import List Bool PeanoNat.
From Cordis Require EventBus.
Require DirectLifecycle.
Import ListNotations.

Module EnrollmentRollback.

Module D := DirectLifecycle.DirectReplay.

(** The shape singles out this episode's cleanup. Token identity, order, and
    exhaustion still have to be derived from the accepted DirectReplay word. *)
Inductive CleanupWord (generation : nat) : list D.Command -> Prop :=
| finished : CleanupWord generation [D.Finish generation]
| undo_then token rest :
    CleanupWord generation rest ->
    CleanupWord generation (D.Claim generation token :: D.Undo generation token :: rest).

Definition undo_tokens (word : list D.Command) : list nat :=
  flat_map (fun event =>
    match event with D.Undo _ token => [token] | _ => [] end) word.

Lemma accepted_finish_has_empty_journal s g after e :
  D.episode_at s g = Some e ->
  D.next s (D.Finish g) = Some after ->
  D.journal e = [].
Proof.
  intros Located Step. cbn [D.next] in Step.
  destruct (D.active_batch (D.routing_state s)); [discriminate|].
  cbn [D.ordinary_next] in Step. rewrite Located in Step.
  cbn [D.then_check] in Step. unfold D.finish in Step.
  destruct (D.instance_of s e); cbn [D.then_check] in Step; [|discriminate].
  apply D.guarded_accept in Step as [Guard _].
  unfold D.both_empty, D.journal_empty in Guard.
  rewrite !andb_true_iff in Guard.
  destruct Guard as [[[[_ [[Empty _] _]] _] _] _].
  now destruct (D.journal e).
Qed.

Theorem accepted_cleanup_has_exact_lifo_undos g word s after e :
  CleanupWord g word ->
  D.episode_at s g = Some e ->
  D.run_checked s word = Some after ->
  undo_tokens word = map fst (D.journal e).
Proof.
  intros Shape. revert s after e.
  induction Shape as [|token rest Shape IH]; intros s after e Located Run.
  - cbn [D.run_checked D.then_check] in Run.
    destruct (D.next s (D.Finish g)) as [done|] eqn:Finish; [|discriminate].
    rewrite (accepted_finish_has_empty_journal _ _ _ _ Located Finish). reflexivity.
  - cbn [D.run_checked D.then_check] in Run.
    destruct (D.next s (D.Claim g token)) as [in_flight|] eqn:Claim; [|discriminate].
    cbn [D.run_checked D.then_check] in Run.
    destruct (D.next in_flight (D.Undo g token)) as [undone|] eqn:Undo; [|discriminate].
    apply D.cleanup_claims_exact_journal_head in Claim
      as (before & item & tail & Before & _ & _ & Head & Claimed).
    apply D.undo_completes_exact_claim in Undo
      as (claimed & Pending & _ & _ & Undone).
    assert (before = e) by congruence. subst before.
    assert (claimed = D.set_journal e tail (Some token)) by congruence. subst claimed.
    cbn [undo_tokens flat_map app]. rewrite Head. cbn [map fst].
    f_equal. exact (IH undone after _ Undone Run).
Qed.

Lemma accepted_fault_preserves_episode s g after e :
  D.episode_at s g = Some e ->
  D.next s (D.Fault g) = Some after ->
  D.episode_at after g = Some e.
Proof.
  intros Located Step. cbn [D.next] in Step.
  destruct (D.active_batch (D.routing_state s)); [discriminate|].
  cbn [D.ordinary_next] in Step. rewrite Located in Step.
  cbn [D.then_check] in Step. unfold D.note_fault in Step.
  destruct (D.instance_of s e); cbn [D.then_check] in Step; [|discriminate].
  apply D.guarded_accept in Step as [_ ->]. exact Located.
Qed.

Lemma get_map_rows {A B} (rows : D.Map A) key (f : nat -> A -> B) :
  D.get (map (fun '(id, value) => (id, f id value)) rows) key =
  option_map (f key) (D.get rows key).
Proof.
  induction rows as [|[id value] rest IH]; [reflexivity|].
  unfold D.get at 1 2. cbn [map find fst].
  destruct (key =? id) eqn:Match; [now apply Nat.eqb_eq in Match as ->|exact IH].
Qed.

Lemma accepted_close_preserves_journal s g reported after e :
  D.episode_at s g = Some e ->
  D.next s (D.Close g reported) = Some after ->
  exists closed, D.episode_at after g = Some closed /\ D.journal closed = D.journal e.
Proof.
  intros Located Step. cbn [D.next] in Step.
  destruct (D.active_batch (D.routing_state s)); [discriminate|].
  cbn [D.ordinary_next] in Step. rewrite Located in Step.
  cbn [D.then_check] in Step. unfold D.close_generation in Step.
  apply D.guarded_accept in Step as [_ ->].
  unfold D.episode_at, D.close_batch, D.with_instances, D.with_episodes. cbn [D.episodes].
  rewrite get_map_rows. change (D.get (D.episodes s) g) with (D.episode_at s g).
  rewrite Located. cbn [option_map].
  destruct (D.member g (D.closing_tree s (S (length (D.instances s))) g));
    eexists; split; reflexivity.
Qed.

Lemma accepted_clean_preserves_journal s g after e :
  D.episode_at s g = Some e ->
  D.next s (D.Clean g) = Some after ->
  exists cleaning, D.episode_at after g = Some cleaning /\ D.journal cleaning = D.journal e.
Proof.
  intros Located Step. cbn [D.next] in Step.
  destruct (D.active_batch (D.routing_state s)); [discriminate|].
  cbn [D.ordinary_next] in Step. rewrite Located in Step.
  cbn [D.then_check] in Step. unfold D.cleanup in Step.
  apply D.guarded_accept in Step as [_ ->].
  exists (D.set_phase e D.Cleaning false); split; [|reflexivity].
  unfold D.episode_at, D.set_episode; cbn [D.with_episodes D.episodes].
  apply D.get_put_same.
Qed.

Theorem failed_activation_replays_exact_enrollment g s e reported word after :
  CleanupWord g word ->
  D.episode_at s g = Some e ->
  D.run_checked s (D.Fault g :: D.Close g reported :: D.Clean g :: word) = Some after ->
  undo_tokens word = map fst (D.journal e).
Proof.
  intros Shape Located Run. cbn [D.run_checked D.then_check] in Run.
  destruct (D.next s (D.Fault g)) as [faulted|] eqn:Fault; [|discriminate].
  cbn [D.run_checked D.then_check] in Run.
  destruct (D.next faulted (D.Close g reported)) as [draining|] eqn:Close; [|discriminate].
  cbn [D.run_checked D.then_check] in Run.
  destruct (D.next draining (D.Clean g)) as [cleaning|] eqn:Clean; [|discriminate].
  destruct (accepted_close_preserves_journal _ _ _ _ _
    (accepted_fault_preserves_episode _ _ _ _ Located Fault) Close)
    as (closed & Closed & ClosedJournal).
  destruct (accepted_clean_preserves_journal _ _ _ _ Closed Clean)
    as (cleaned & Cleaned & CleanedJournal).
  rewrite <- ClosedJournal, <- CleanedJournal.
  eapply accepted_cleanup_has_exact_lifo_undos; eassumption.
Qed.

Definition rollback_rows {Row} (word : list D.Command) (rows : list (nat * Row)) :=
  fold_left (fun rows token => EventBus.remove_tok Row token rows) (undo_tokens word) rows.

Lemma fold_withdraw_is_exact_filter {Row} tokens (rows : list (nat * Row)) :
  fold_left (fun rows token => EventBus.remove_tok Row token rows) tokens rows =
  filter (fun row => negb (D.member (fst row) tokens)) rows.
Proof.
  revert rows. induction tokens as [|token tail IH]; intros rows.
  - change (rows = filter (fun _ => true) rows).
    induction rows; cbn; congruence.
  - cbn [fold_left]. rewrite IH. unfold EventBus.remove_tok, D.member.
    induction rows as [|[id row] rows IHrows]; [reflexivity|].
    cbn [filter fst D.member existsb].
    destruct (id =? token) eqn:Equal, (existsb (Nat.eqb id) tail) eqn:Member;
      cbn; rewrite ?Equal, ?Member, ?IHrows; reflexivity.
Qed.

Theorem failed_cleanup_removes_exactly_enrolled_rows
    {Row} g s e reported word after (rows : list (nat * Row)) :
  CleanupWord g word ->
  D.episode_at s g = Some e ->
  D.run_checked s (D.Fault g :: D.Close g reported :: D.Clean g :: word) = Some after ->
  rollback_rows word rows =
    filter (fun row => negb (D.member (fst row) (map fst (D.journal e)))) rows.
Proof.
  intros Shape Located Accepted. unfold rollback_rows.
  rewrite fold_withdraw_is_exact_filter.
  now rewrite (failed_activation_replays_exact_enrollment _ _ _ _ _ _ Shape Located Accepted).
Qed.

(** [foreign] consists of rows whose distinct physical identities are outside
    this episode's journal. The exact inverse does not inspect host values or
    compare callback bodies, so equal payloads do not affect the frame. *)
Corollary early_or_late_enrollment_preserves_foreign_rows
    {Row} g s e reported word after token (row : Row) foreign :
  CleanupWord g word ->
  D.episode_at s g = Some e ->
  D.run_checked s (D.Fault g :: D.Close g reported :: D.Clean g :: word) = Some after ->
  Forall (fun other : nat * Row => ~ In (fst other) (map fst (D.journal e))) foreign ->
  (In token (map fst (D.journal e)) ->
    rollback_rows word ((token, row) :: foreign) = foreign) /\
  (~ In token (map fst (D.journal e)) ->
    rollback_rows word ((token, row) :: foreign) = (token, row) :: foreign).
Proof.
  intros Shape Located Accepted Foreign.
  rewrite (failed_cleanup_removes_exactly_enrolled_rows _ _ _ _ _ _ _ Shape Located Accepted).
  assert (Frame : filter (fun other : nat * Row =>
      negb (D.member (fst other) (map fst (D.journal e)))) foreign = foreign).
  { induction Foreign as [|other rest Absent All IH]; [reflexivity|].
    apply D.member_false_spec in Absent. cbn [filter].
    now rewrite Absent, IH. }
  cbn [filter fst]. rewrite Frame. split.
  - intros Enrolled. apply D.member_spec in Enrolled. now rewrite Enrolled.
  - intros Omitted. apply D.member_false_spec in Omitted. now rewrite Omitted.
Qed.


Lemma accepted_effect_start_preserves_journal s g after e :
  D.episode_at s g = Some e ->
  D.next s (D.Effect g) = Some after ->
  exists entered, D.episode_at after g = Some entered /\ D.journal entered = D.journal e.
Proof.
  intros Located Step. cbn [D.next] in Step.
  destruct (D.active_batch (D.routing_state s)); [discriminate|].
  cbn [D.ordinary_next] in Step. rewrite Located in Step.
  cbn [D.then_check] in Step. unfold D.charge_effect in Step.
  apply D.guarded_accept in Step as [_ ->].
  exists (D.debit e). split; [|reflexivity].
  unfold D.episode_at, D.set_episode; cbn [D.with_episodes D.episodes].
  apply D.get_put_same.
Qed.

Lemma accepted_effect_end_preserves_journal s g successful after e :
  D.episode_at s g = Some e ->
  D.next s (D.EffectEnd g successful) = Some after ->
  exists exited, D.episode_at after g = Some exited /\ D.journal exited = D.journal e.
Proof.
  intros Located Step. cbn [D.next] in Step.
  destruct (D.active_batch (D.routing_state s)); [discriminate|].
  cbn [D.ordinary_next] in Step. rewrite Located in Step.
  cbn [D.then_check] in Step. unfold D.end_effect in Step.
  destruct (D.effect_frames e) as [|frame rest]; [discriminate|].
  apply D.guarded_accept in Step as [_ ->].
  exists (D.finish_frame e rest successful). split; [|reflexivity].
  unfold D.episode_at, D.set_episode; cbn [D.with_episodes D.episodes].
  apply D.get_put_same.
Qed.

Lemma accepted_own_pushes_exact_entry s g t item after e :
  D.episode_at s g = Some e ->
  D.next s (D.Own g t item) = Some after ->
  exists enrolled, D.episode_at after g = Some enrolled /\
    D.journal enrolled = (t, item) :: D.journal e.
Proof.
  intros Located Step. cbn [D.next] in Step.
  destruct (D.active_batch (D.routing_state s)); [discriminate|].
  cbn [D.ordinary_next] in Step. rewrite Located in Step.
  cbn [D.then_check] in Step. unfold D.own_entry in Step.
  apply D.guarded_accept in Step as [_ ->].
  exists (D.push_owned e t item). split; [|reflexivity].
  unfold D.episode_at, D.add_token; cbn [D.episodes].
  apply D.get_put_same.
Qed.

Definition enroll g token item :=
  [D.Effect g; D.Own g token item; D.EffectEnd g true].
Definition throw_before_own g := [D.Effect g; D.EffectEnd g false].

Lemma accepted_enrollment_pushes_exact_row g token item s after e :
  D.episode_at s g = Some e ->
  D.run_checked s (enroll g token item) = Some after ->
  exists enrolled, D.episode_at after g = Some enrolled /\
    D.journal enrolled = (token, item) :: D.journal e.
Proof.
  intros Located Run.
  cbn [enroll D.run_checked D.then_check] in Run.
  destruct (D.next s (D.Effect g)) as [entered|] eqn:Enter; [|discriminate].
  cbn [D.run_checked D.then_check] in Run.
  destruct (D.next entered (D.Own g token item)) as [recorded|] eqn:Own; [|discriminate].
  cbn [D.run_checked D.then_check] in Run.
  destruct (D.next recorded (D.EffectEnd g true)) as [exited|] eqn:Exit; [|discriminate].
  cbn [D.run_checked D.then_check] in Run. injection Run as <-.
  destruct (accepted_effect_start_preserves_journal _ _ _ _ Located Enter)
    as (open_frame & Open & OpenJournal).
  destruct (accepted_own_pushes_exact_entry _ _ _ _ _ _ Open Own)
    as (owned & Owned & OwnedJournal).
  destruct (accepted_effect_end_preserves_journal _ _ _ _ _ Owned Exit)
    as (committed & Committed & CommittedJournal).
  exists committed. split; [exact Committed|].
  now rewrite CommittedJournal, OwnedJournal, OpenJournal.
Qed.

Lemma accepted_throw_cannot_enroll_a_row g s after e :
  D.episode_at s g = Some e ->
  D.run_checked s (throw_before_own g) = Some after ->
  exists failed, D.episode_at after g = Some failed /\ D.journal failed = D.journal e.
Proof.
  intros Located Run.
  cbn [throw_before_own D.run_checked D.then_check] in Run.
  destruct (D.next s (D.Effect g)) as [entered|] eqn:Enter; [|discriminate].
  cbn [D.run_checked D.then_check] in Run.
  destruct (D.next entered (D.EffectEnd g false)) as [exited|] eqn:Throw; [|discriminate].
  cbn [D.run_checked D.then_check] in Run. injection Run as <-.
  destruct (accepted_effect_start_preserves_journal _ _ _ _ Located Enter)
    as (open_frame & Open & OpenJournal).
  destruct (accepted_effect_end_preserves_journal _ _ _ _ _ Open Throw)
    as (failed & Failed & FailedJournal).
  exists failed. split; [exact Failed|congruence].
Qed.

Lemma run_checked_app s prefix suffix after :
  D.run_checked s (prefix ++ suffix) = Some after ->
  exists middle, D.run_checked s prefix = Some middle /\
    D.run_checked middle suffix = Some after.
Proof.
  revert s. induction prefix as [|event rest IH]; intros s Run.
  - exists s. auto.
  - cbn [app D.run_checked D.then_check] in *.
    destruct (D.next s event) as [stepped|]; [apply IH, Run|discriminate].
Qed.

(** The row is already visible to the host before either word. The accepted
    early word records its inverse before the throwing effect. The late word
    throws before reaching an enrollment instruction. Other host owners,
    including an existing colliding owner, keep their own physical identities. *)
Theorem enrolled_before_throw_is_the_exact_rollback_difference
    {Row} g s e token item (row : Row) foreign early late
    early_report late_report early_final late_final :
  D.episode_at s g = Some e ->
  ~ In token (map fst (D.journal e)) ->
  Forall (fun other : nat * Row =>
    fst other <> token /\ ~ In (fst other) (map fst (D.journal e))) foreign ->
  CleanupWord g early ->
  CleanupWord g late ->
  D.run_checked s
    (enroll g token item ++ throw_before_own g ++
      D.Fault g :: D.Close g early_report :: D.Clean g :: early) = Some early_final ->
  D.run_checked s
    (throw_before_own g ++ D.Fault g :: D.Close g late_report :: D.Clean g :: late)
      = Some late_final ->
  rollback_rows early ((token, row) :: foreign) = foreign /\
  rollback_rows late ((token, row) :: foreign) = (token, row) :: foreign.
Proof.
  intros Located Fresh Foreign EarlyShape LateShape EarlyRun LateRun.
  apply run_checked_app in EarlyRun as (enrolled & Enroll & EarlyThrow).
  apply run_checked_app in EarlyThrow as (early_failed & EarlyThrow & EarlyCleanup).
  apply run_checked_app in LateRun as (late_failed & LateThrow & LateCleanup).
  destruct (accepted_enrollment_pushes_exact_row _ _ _ _ _ _ Located Enroll)
    as (early_owned & EarlyOwned & EarlyOwnedJournal).
  destruct (accepted_throw_cannot_enroll_a_row _ _ _ _ EarlyOwned EarlyThrow)
    as (early_episode & EarlyEpisode & EarlyJournal).
  destruct (accepted_throw_cannot_enroll_a_row _ _ _ _ Located LateThrow)
    as (late_episode & LateEpisode & LateJournal).
  rewrite EarlyOwnedJournal in EarlyJournal.
  split.
  - assert (Frame : Forall (fun other : nat * Row =>
        ~ In (fst other) (map fst (D.journal early_episode))) foreign).
    { rewrite EarlyJournal.
      rewrite Forall_forall in Foreign |- *. intros other Present.
      specialize (Foreign other Present) as [Different Unenrolled].
      cbn [map fst]. intros [Same|Included]; congruence. }
    apply (proj1 (early_or_late_enrollment_preserves_foreign_rows
      _ _ _ _ _ _ _ _ _ EarlyShape EarlyEpisode EarlyCleanup Frame)).
    now rewrite EarlyJournal; left.
  - assert (Frame : Forall (fun other : nat * Row =>
        ~ In (fst other) (map fst (D.journal late_episode))) foreign).
    { rewrite LateJournal, Forall_forall. intros other Present.
      rewrite Forall_forall in Foreign. exact (proj2 (Foreign other Present)). }
    apply (proj2 (early_or_late_enrollment_preserves_foreign_rows
      _ _ _ _ _ _ _ _ _ LateShape LateEpisode LateCleanup Frame)).
    now rewrite LateJournal.
Qed.


(** Both prefixes are executable from the actual empty replay state. The two
    host rows have equal payloads and distinct identities. *)
Example accepted_rollback_pair_with_equal_payloads :
  let prefix := [D.Declare 0 (D.declaration 2 [] [] []); D.Root 0 0 0; D.Begin 0 0 []] in
  let failed := throw_before_own 0 ++ [D.Fault 0; D.Close 0 [0]; D.Clean 0] in
  let early := [D.Claim 0 10; D.Undo 0 10; D.Finish 0] in
  let late := [D.Finish 0] in
  exists early_after late_after,
    D.run_checked D.initial
      (prefix ++ enroll 0 10 (D.owned D.Synchronous None None None) ++ failed ++ early)
      = Some early_after /\
    D.run_checked D.initial (prefix ++ failed ++ late) = Some late_after /\
    rollback_rows early [(10, true); (11, true)] = [(11, true)] /\
    rollback_rows late [(10, true); (11, true)] = [(10, true); (11, true)].
Proof. vm_compute. eexists _, _. repeat split; reflexivity. Qed.

End EnrollmentRollback.

Print Assumptions EnrollmentRollback.accepted_cleanup_has_exact_lifo_undos.
Print Assumptions EnrollmentRollback.failed_activation_replays_exact_enrollment.
Print Assumptions EnrollmentRollback.failed_cleanup_removes_exactly_enrolled_rows.
Print Assumptions EnrollmentRollback.early_or_late_enrollment_preserves_foreign_rows.
Print Assumptions EnrollmentRollback.enrolled_before_throw_is_the_exact_rollback_difference.
Print Assumptions EnrollmentRollback.accepted_rollback_pair_with_equal_payloads.
