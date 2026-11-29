(** Direct retirement steps cannot recreate the obligations already absent
    from a different generation's enabled cleanup. Managed edits preserve
    a closed watch whose own drafts have all finished. *)
From Stdlib Require Import List Bool PeanoNat.
Require JointDirectProjection ChronologicalPhysicalClean DirectTableDomain
  DirectGenerationBudget PublishedObservation ManagedCleanupEndpoint.
Import ListNotations.
Import JointDirectProjection.DirectProjection ChronologicalPhysicalClean.

Module ForeignRetirement.
Module K := DirectTableDomain.DirectTableKeys.
Module B := PublishedObservation.SealedReads.
Module G := DirectGenerationBudget.DirectBudget.
Module M := X.M.

Inductive command (target : nat) : D.Command -> Prop :=
| ack id : command target (D.Ack id)
| remove id : command target (D.Remove id)
| worker generation : generation <> target -> command target (D.StartupDone generation)
| clean generation : generation <> target -> command target (D.Clean generation)
| claim generation token : generation <> target -> command target (D.Claim generation token)
| undo generation token : generation <> target -> command target (D.Undo generation token)
| finish generation : generation <> target -> command target (D.Finish generation).

Lemma no_mark_exact {A} (test : A -> bool) rows :
  existsb test rows = false <-> forall row, In row rows -> test row = false.
Proof.
  split.
  - intros No row Present. destruct (test row) eqn:Mark; [|reflexivity].
    assert (existsb test rows = true) by (apply existsb_exists; now exists row). congruence.
  - intros All. destruct (existsb test rows) eqn:Marks; [|reflexivity].
    apply existsb_exists in Marks as [row [Present True]].
    specialize (All row Present). congruence.
Qed.

Lemma empty_filter_exact {A} (test : A -> bool) rows :
  filter test rows = [] <-> forall row, In row rows -> test row = false.
Proof.
  split.
  - intros Empty row Present. destruct (test row) eqn:True; [|reflexivity].
    assert (In row (filter test rows)) by (apply filter_In; now split).
    now rewrite Empty in H.
  - intro None. destruct (filter test rows) as [|row rest] eqn:Filtered; [reflexivity|].
    assert (In row (filter test rows)) as Marked by (rewrite Filtered; now left).
    apply filter_In in Marked as [Present Yes].
    specialize (None row Present). congruence.
Qed.

Lemma drop_no_mark {A} (test : nat * A -> bool) rows id :
  (forall row, In row rows -> test row = false) ->
  forall row, In row (D.drop rows id) -> test row = false.
Proof.
  intros All row At. unfold D.drop in At. apply filter_In in At as [Here _]. now apply All.
Qed.

Lemma put_no_new_mark {A} (test : nat * A -> bool) rows id old new :
  D.get rows id = Some old ->
  test (id, new) = test (id, old) ->
  (forall row, In row rows -> test row = false) ->
  forall row, In row (D.put rows id new) -> test row = false.
Proof.
  intros At Same All row Present. destruct Present as [<-|Drop].
  - rewrite Same. apply All. now apply D.get_recorded.
  - exact (drop_no_mark _ _ _ All row Drop).
Qed.

Definition dependent_mark g (row : nat * D.Episode) :=
  D.member g (map snd (D.view (snd row))).
Definition invocation_mark g (row : nat * D.Call) :=
  D.member g (D.pins (snd row)).
Definition child_mark g (row : nat * D.Instance) :=
  match D.parent_generation (snd row) with
  | Some parent => Nat.eqb g parent
  | None => false
  end.

Record support (s after : D.State) g := frame {
  same_routing :
    D.active_batch (D.routing_state after) = D.active_batch (D.routing_state s);
  same_episode : D.episode_at after g = D.episode_at s g;
  no_new_dependent : D.dependent_held s g = false -> D.dependent_held after g = false;
  no_new_invocation : D.invocation_held s g = false -> D.invocation_held after g = false;
  no_new_child : D.child_instances s g = [] -> D.child_instances after g = []
}.

Lemma drop_call_frames_support s g id :
  support s (D.with_calls s (D.drop (D.calls s) id)) g.
Proof.
  constructor; try (intros; assumption); try reflexivity.
  change (existsb (invocation_mark g) (D.calls s) = false ->
    existsb (invocation_mark g) (D.drop (D.calls s) id) = false).
  rewrite !no_mark_exact. now apply drop_no_mark.
Qed.

Lemma remove_instance_frames_support s g id :
  support s (D.with_instances s (D.drop (D.instances s) id)) g.
Proof.
  constructor; try (intros; assumption); try reflexivity.
  change (filter (child_mark g) (D.instances s) = [] ->
    filter (child_mark g) (D.drop (D.instances s) id) = []).
  rewrite !empty_filter_exact. now apply drop_no_mark.
Qed.

Lemma episode_edit_frames_support s g actor old update :
  actor <> g -> D.episode_at s actor = Some old -> D.view update = D.view old ->
  support s (D.set_episode s actor update) g.
Proof.
  intros Foreign At Captures. constructor; try (intros; assumption); try reflexivity.
  - change (D.get (D.put (D.episodes s) actor update) g = D.get (D.episodes s) g).
    apply B.get_put_other; congruence.
  - change (existsb (dependent_mark g) (D.episodes s) = false ->
      existsb (dependent_mark g) (D.put (D.episodes s) actor update) = false).
    rewrite !no_mark_exact. eapply put_no_new_mark; [exact At|].
    unfold dependent_mark. simpl snd. now rewrite Captures.
Qed.

Lemma finish_other_frames_support s g actor id old latest :
  actor <> g -> D.get (D.instances s) id = Some old ->
  D.parent_generation latest = D.parent_generation old ->
  support s (D.set_instance (D.with_episodes s (D.drop (D.episodes s) actor)) id latest) g.
Proof.
  intros Foreign At Parent. constructor; try (intros; assumption); try reflexivity.
  - exact (G.looked_up_drop_preserves_other (D.episodes s) actor g Foreign).
  - change (existsb (dependent_mark g) (D.episodes s) = false ->
      existsb (dependent_mark g) (D.drop (D.episodes s) actor) = false).
    rewrite !no_mark_exact. now apply drop_no_mark.
  - change (filter (child_mark g) (D.instances s) = [] ->
      filter (child_mark g) (D.put (D.instances s) id latest) = []).
    rewrite !empty_filter_exact. eapply put_no_new_mark; [exact At|].
    unfold child_mark. simpl snd. now rewrite Parent.
Qed.

Theorem accepted_foreign_retirement_frames_clean_guard s g event after :
  command g event -> D.next s event = Some after -> support s after g.
Proof.
  intros Profile Accepted. destruct Profile; K.expose_direct_write s Accepted.
  all: try solve [apply drop_call_frames_support|apply remove_instance_frames_support].
  all: try solve [eapply episode_edit_frames_support; [eassumption|eassumption|reflexivity]].
  eapply finish_other_frames_support; [eassumption| |].
  - unfold D.instance_of in *. eassumption.
  - reflexivity.
Qed.

Theorem preserved_support_keeps_actual_direct_clean s g after :
  support s after g ->
  (exists before, D.next s (D.Clean g) = Some before) ->
  exists target, D.next after (D.Clean g) = Some target.
Proof.
  intros [Route Row Dep Inv Children] [before Ready].
  apply PhysicalClean.direct_clean_iff_ready in Ready as (Idle & episode & At & Guard & _).
  assert (Still : D.clean_ready after g episode = true).
  { unfold D.clean_ready in *. rewrite !andb_true_iff, !negb_true_iff in Guard.
    destruct Guard as (((((Drain & Pending) & Claim) & DepFree) & CallsFree) & NoChildren).
    assert (D.child_instances s g = []) as Empty.
    { destruct (D.child_instances s g); [reflexivity|discriminate]. }
    now rewrite Drain, Pending, Claim, (Dep DepFree), (Inv CallsFree), (Children Empty). }
  exists (D.set_episode after g (D.set_phase episode D.Cleaning false)).
  apply PhysicalClean.direct_clean_iff_ready. split; [now rewrite Route|].
  exists episode. split; [now rewrite Row|now split].
Qed.

Theorem accepted_foreign_retirement_preserves_direct_clean s g event after :
  command g event -> D.next s event = Some after ->
  (exists before, D.next s (D.Clean g) = Some before) ->
  exists target, D.next after (D.Clean g) = Some target.
Proof.
  intros Profile Step.
  apply preserved_support_keeps_actual_direct_clean.
  eapply accepted_foreign_retirement_frames_clean_guard; eassumption.
Qed.

Definition finished_marks (watch : M.Watch) :=
  forall row, In row (M.drafts watch) -> M.phase (snd row) = M.Finished.
Definition closed_finished watch := M.closed watch = true /\ finished_marks watch.

Lemma remember_finished_draft_preserves_closed_finished w slot replacement :
  closed_finished w -> M.phase replacement = M.Finished ->
  closed_finished (M.remember w slot replacement).
Proof.
  intros [Closed Finished] New. split; [exact Closed|].
  intros [id a] Present. cbn [M.remember M.with_drafts M.drafts] in Present.
  destruct Present as [Same|Drop].
  - inversion Same; subst. exact New.
  - unfold D.drop in Drop. apply filter_In in Drop as [Found _]. exact (Finished (id,a) Found).
Qed.

Lemma editing_finished_draft_preserves_closed_finished w slot a event later :
  closed_finished w ->
  D.get (M.drafts w) slot = Some a ->
  M.draft_step w slot a event = Some later ->
  closed_finished later.
Proof.
  intros Done At Step.
  assert (M.phase a = M.Finished) as Phase.
  { exact (proj2 Done (slot,a) (D.get_recorded _ _ _ At)). }
  assert (forall phase, phase <> M.Finished -> M.phase_is a phase = false) as Other.
  { intros phase Distinct. unfold M.phase_is. destruct (M.phase_eq _ _); congruence. }
  destruct event as [ticket action|success|revision| |id|id|]; cbn [M.draft_step] in Step.
  - unfold M.lease_step, M.lease_allowed in Step.
    destruct action; rewrite Other in Step by discriminate; discriminate.
  - rewrite Other in Step by discriminate. discriminate.
  - rewrite Other in Step by discriminate. discriminate.
  - rewrite !Other in Step by discriminate. discriminate.
  - rewrite Other in Step by discriminate.
    repeat rewrite andb_false_r in Step. discriminate.
  - apply D.guarded_accept in Step as [_ ->].
    apply remember_finished_draft_preserves_closed_finished; [exact Done|exact Phase].
  - rewrite Other in Step by discriminate. discriminate.
Qed.

Theorem accepted_draft_local_edit_preserves_any_closed_finished_watch managed id slot event after watch row :
  D.get managed watch = Some row -> closed_finished row ->
  M.next managed (M.DraftEventAt id slot event) = Some after ->
  exists same_watch, D.get after watch = Some same_watch /\ closed_finished same_watch.
Proof.
  intros At Done Step.
  cbn [M.next] in Step. apply M.modify_checks_watch in Step as (found & later & Located & Edit & ->).
  destruct (Nat.eq_dec watch id) as [->|Foreign].
  - rewrite At in Located. injection Located as <-.
    cbn [D.then_check] in Edit.
    destruct (D.get (M.drafts row) slot) as [a|] eqn:Current; cbn [D.then_check] in Edit; [|discriminate].
    exists later. split; [apply D.get_put_same|].
    eapply editing_finished_draft_preserves_closed_finished; eassumption.
  - exists row. split; [rewrite B.get_put_other by exact Foreign; exact At|exact Done].
Qed.

Lemma draft_local_edit_cannot_create_a_watch managed id slot event after watch :
  D.get managed watch = None ->
  M.next managed (M.DraftEventAt id slot event) = Some after ->
  D.get after watch = None.
Proof.
  intros At Step. cbn [M.next] in Step.
  apply M.modify_checks_watch in Step as (found & later & Located & Edit & ->).
  destruct (Nat.eq_dec watch id) as [->|Foreign]; [congruence|].
  now rewrite B.get_put_other.
Qed.

Theorem accepted_draft_local_edit_preserves_managed_clean_gate
    (s : @X.State J.CombinedState) g id slot event after :
  X.active_watch_drained s g = true ->
  M.next (X.managed s) (M.DraftEventAt id slot event) = Some after ->
  X.active_watch_drained (X.with_managed s after X.Idle) g = true.
Proof.
  intros Guard Step.
  pose proof (proj1 (PhysicalClean.managed_clean_guard_exact s g) Guard) as Every.
  apply (proj2 (PhysicalClean.managed_clean_guard_exact (X.with_managed s after X.Idle) g)).
  intros watch intent At Owner changed After.
  cbn [X.intents X.with_managed] in At.
  cbn [X.managed X.with_managed] in After.
  destruct (D.get (X.managed s) watch) as [row|] eqn:Prior.
  2:{ pose proof (draft_local_edit_cannot_create_a_watch _ _ _ _ _ _ Prior Step). congruence. }
  assert (closed_finished row) as Done.
  { destruct (Every watch intent At Owner row Prior) as [Closed Finished].
    split; [exact Closed|]. intros [key draft] Listed. exact (Finished key draft Listed). }
  destruct (accepted_draft_local_edit_preserves_any_closed_finished_watch _ _ _ _ _ _ _ Prior Done Step)
    as (preserved & Now & [Closed Finished]).
  rewrite After in Now. injection Now as <-.
  split; [exact Closed|]. intros key draft Listed. exact (Finished (key,draft) Listed).
Qed.
End ForeignRetirement.

Print Assumptions ForeignRetirement.accepted_foreign_retirement_frames_clean_guard.
Print Assumptions ForeignRetirement.accepted_foreign_retirement_preserves_direct_clean.
Print Assumptions ForeignRetirement.accepted_draft_local_edit_preserves_any_closed_finished_watch.
Print Assumptions ForeignRetirement.accepted_draft_local_edit_preserves_managed_clean_gate.
