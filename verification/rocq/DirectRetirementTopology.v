(** Teardown prerequisites are ordered by genuine accepted Begin receipts.
    The order is allocation time and needs no component/catalog rank. *)
From Stdlib Require Import List Bool PeanoNat Lia.
Require DirectLifecycle DirectGenerationBudget DirectOwnership DirectAttemptFrames
  DirectTableDomain OrderedLexicalAncestry FixedChildViews FixedChildClose.
Import ListNotations.

Module RetirementTopology.
Module D := DirectLifecycle.DirectReplay.
Module G := DirectGenerationBudget.DirectBudget.
Module O := DirectOwnership.Ownership.
Module K := DirectTableDomain.DirectTableKeys.

Definition begin_ordinal s generation :=
  OrderedLexicalAncestry.LexicalAncestry.birth_rank (D.used_generations s) generation.

Definition generation_earlier s older newer :=
  In older (D.used_generations s) /\ In newer (D.used_generations s) /\
  begin_ordinal s older < begin_ordinal s newer.

Lemma exact_birth_at_reverse_history_index history generation :
  In generation history ->
  nth_error (rev history) (OrderedLexicalAncestry.LexicalAncestry.birth_rank history generation) = Some generation.
Proof.
  induction history as [|head rest IH]; intro Seen; [contradiction|].
  cbn [OrderedLexicalAncestry.LexicalAncestry.birth_rank rev].
  destruct (head =? generation) eqn:Matches.
  - apply Nat.eqb_eq in Matches as ->.
    rewrite nth_error_app2 by (rewrite length_rev; lia).
    now rewrite length_rev, Nat.sub_diag.
  - destruct Seen as [Same|Earlier].
    + subst head. now rewrite Nat.eqb_refl in Matches.
    + rewrite nth_error_app1.
      * exact (IH Earlier).
      * rewrite length_rev. now apply OrderedLexicalAncestry.LexicalAncestry.prior_birth_has_smaller_rank.
Qed.

Theorem recorded_generation_ordinal_indexes_actual_begin word s generation :
  D.run_checked D.initial word = Some s ->
  In generation (D.used_generations s) ->
  nth_error (G.births word) (begin_ordinal s generation) = Some generation.
Proof.
  intros Run Seen. unfold begin_ordinal.
  pose proof (G.accepted_run_records_each_begin_exactly_once _ _ _ Run) as [History _].
  pose proof (exact_birth_at_reverse_history_index _ _ Seen) as Index.
  cbn [D.initial D.used_generations] in History. rewrite app_nil_r in History.
  rewrite History, rev_involutive in Index. now rewrite History.
Qed.

Lemma accepted_step_keeps_existing_generation_ordinal s command after generation :
  D.next s command = Some after ->
  In generation (D.used_generations s) ->
  In generation (D.used_generations after) /\ begin_ordinal after generation = begin_ordinal s generation.
Proof.
  intros Step Known. pose proof (G.accepted_direct_step_projects_generation_observation _ _ _ Step)
    as [History [Guard _]].
  unfold begin_ordinal. rewrite History. split; [apply in_or_app; now right|].
  apply OrderedLexicalAncestry.LexicalAncestry.new_history_prefix_does_not_retime_old_birth.
  destruct command; cbn [G.birth G.admitted_phase In] in *; try tauto.
  intros [->|[]]. contradiction.
Qed.

Lemma existing_order_survives_accepted_step s command after earlier later :
  D.next s command = Some after ->
  generation_earlier s earlier later -> generation_earlier after earlier later.
Proof.
  intros Step (First & Second & Order).
  destruct (accepted_step_keeps_existing_generation_ordinal _ _ _ _ Step First) as [Old FirstIndex].
  destruct (accepted_step_keeps_existing_generation_ordinal _ _ _ _ Step Second) as [Known SecondIndex].
  unfold generation_earlier. repeat split; try assumption. now rewrite FirstIndex, SecondIndex.
Qed.

Theorem accepted_begin_uses_next_generation_ordinal s after id generation captured :
  D.next s (D.Begin id generation captured) = Some after ->
  In generation (D.used_generations after) /\
  begin_ordinal after generation = length (D.used_generations s).
Proof.
  intro Step. pose proof (G.accepted_direct_step_projects_generation_observation _ _ _ Step) as [History _].
  unfold begin_ordinal. rewrite History.
  cbn [G.birth app In OrderedLexicalAncestry.LexicalAncestry.birth_rank].
  split; [now left|now rewrite Nat.eqb_refl].
Qed.

Lemma active_generation_precedes_accepted_begin s after id generation captured older :
  O.invariant s -> D.next s (D.Begin id generation captured) = Some after ->
  D.active_id s older = true -> generation_earlier after older generation.
Proof.
  intros Inv Step Active.
  assert (Known : In older (D.used_generations s)).
  { unfold D.active_id in Active. destruct (D.episode_at s older) as [e|] eqn:At; [|discriminate].
    eapply O.generation_history; eassumption. }
  destruct (accepted_step_keeps_existing_generation_ordinal _ _ _ _ Step Known) as [Old Index].
  destruct (accepted_begin_uses_next_generation_ordinal _ _ _ _ _ Step) as [New NextIndex].
  unfold generation_earlier. repeat split; try assumption. rewrite Index, NextIndex.
  now apply OrderedLexicalAncestry.LexicalAncestry.prior_birth_has_smaller_rank.
Qed.

Theorem actual_next_begin_requires_earlier_capture_and_parent s after id generation captured :
  O.invariant s -> D.next s (D.Begin id generation captured) = Some after ->
  (forall key provider, In (key, provider) captured -> generation_earlier after provider generation) /\
  (forall row parent, D.get (D.instances s) id = Some row ->
    D.parent_generation row = Some parent -> generation_earlier after parent generation).
Proof.
  intros Inv Step. split.
  - intros key provider Binding.
    apply D.accepted_begin in Step as Accepted.
    destruct Accepted as (row & _ & _ & _ & Resolved & _).
    eapply active_generation_precedes_accepted_begin; try eassumption.
    exact (FixedChildViews.ChildView.computed_view_uses_active_generations _ _ _ _ _ Resolved Binding).
  - intros row parent Located Parent. eapply active_generation_precedes_accepted_begin; try eassumption.
    exact (FixedChildClose.ChildCloseFrame.accepted_child_begin_requires_active_parent s after id generation captured row parent Located Parent Step).
Qed.

Theorem retained_generation_keeps_immutable_capture_and_parent s word after generation earlier later :
  O.invariant s -> D.run_checked s word = Some after ->
  D.episode_at s generation = Some earlier -> D.episode_at after generation = Some later ->
  D.view earlier = D.view later /\ D.episode_parent s earlier = D.episode_parent after later.
Proof.
  intros Inv Run Old New.
  assert (Known : In generation (D.used_generations s)) by (eapply O.generation_history; eassumption).
  pose proof (OrderedLexicalAncestry.LexicalAncestry.accepted_run_cannot_retarget_capture
    _ _ _ _ Inv Known Run) as [Frame|Gone];
    [|unfold OrderedLexicalAncestry.LexicalAncestry.captured_at in Gone; now rewrite New in Gone].
  unfold OrderedLexicalAncestry.LexicalAncestry.captured_at in Frame.
  rewrite Old, New in Frame. cbn [option_map] in Frame.
  split; [congruence|].
  assert (SameOwner : D.owner_instance earlier = D.owner_instance later) by congruence.
  destruct (O.episode_has_exact_pointer _ _ _ Inv Old) as (old_owner & Prior & _).
  pose proof (O.accepted_run_preserves_exact_ownership _ _ _ Run Inv) as AfterInv.
  destruct (O.episode_has_exact_pointer _ _ _ AfterInv New) as (new_owner & Current & _).
  unfold D.episode_parent. rewrite Prior, Current. cbn [D.then_check].
  unfold D.instance_of in Prior, Current. rewrite <- SameOwner in Current.
  pose proof (DirectAttemptFrames.DemandFrame.extant_instance_keeps_component_and_placement
    _ _ _ _ _ _ Inv Run Prior Current) as [_ Placement].
  unfold D.parent_generation. now rewrite Placement.
Qed.

Lemma accepted_begin_records_exact_capture_and_parent
    s after id generation captured row :
  O.invariant s -> D.next s (D.Begin id generation captured) = Some after ->
  D.get (D.instances s) id = Some row ->
  exists e, D.episode_at after generation = Some e /\ D.view e = captured /\
            D.episode_parent after e = D.parent_generation row.
Proof.
  intros Inv Step Before.
  destruct (D.accepted_begin _ _ _ _ _ Step) as (old_row & declaration & At & _ & _ & _ & _ & Post).
  assert (old_row = row) by congruence. subst old_row.
  change (D.episode_at after generation = Some (D.new_episode id captured (D.max_effects declaration))) in Post.
  exists (D.new_episode id captured (D.max_effects declaration)). repeat split; try assumption.
  pose proof (O.accepted_step_preserves_exact_ownership _ _ _ Step Inv) as AfterInv.
  destruct (O.episode_has_exact_pointer _ _ _ AfterInv Post) as (latest & New & _).
  unfold D.episode_parent. rewrite New. cbn [D.then_check].
  unfold D.instance_of in New. cbn [D.new_episode D.owner_instance] in New.
  assert (Run : D.run_checked s [D.Begin id generation captured] = Some after)
    by (cbn [D.run_checked]; now rewrite Step).
  pose proof (DirectAttemptFrames.DemandFrame.extant_instance_keeps_component_and_placement
    _ _ _ _ _ _ Inv Run Before New) as [_ Same].
  unfold D.parent_generation. now rewrite Same.
Qed.

Definition prerequisites_are_earlier s :=
  forall generation e, D.episode_at s generation = Some e ->
    (forall key provider, In (key, provider) (D.view e) -> generation_earlier s provider generation) /\
    (forall parent, D.episode_parent s e = Some parent -> generation_earlier s parent generation).

Theorem accepted_step_preserves_earlier_prerequisites s command after :
  O.invariant s -> prerequisites_are_earlier s ->
  D.next s command = Some after -> prerequisites_are_earlier after.
Proof.
  intros Inv Before Step generation e Found.
  destruct (in_dec Nat.eq_dec generation (G.birth command)) as [New|Old].
  - destruct command; cbn [G.birth In] in New; try contradiction.
    destruct New as [<-|[]].
    destruct (D.accepted_begin _ _ _ _ _ Step) as (row & declaration & Owner & _).
    destruct (accepted_begin_records_exact_capture_and_parent _ _ _ _ _ _ Inv Step Owner)
      as (recorded & Actual & Capture & Parent).
    assert (e = recorded) by congruence. subst e.
    destruct (actual_next_begin_requires_earlier_capture_and_parent _ _ _ _ _ Inv Step)
      as [Captured ParentOlder].
    split; [now rewrite Capture|rewrite Parent; intros parent; now apply ParentOlder with (row := row)].
  - destruct (OrderedLexicalAncestry.LexicalAncestry.existing_episode_after_nonbirth_was_present
      _ _ _ _ _ Step Old Found) as (previous & At).
    assert (Run : D.run_checked s [command] = Some after) by (cbn [D.run_checked]; now rewrite Step).
    destruct (retained_generation_keeps_immutable_capture_and_parent _ _ _ _ _ _ Inv Run At Found)
      as [Capture Parent].
    destruct (Before _ _ At) as [Captured ParentOlder]. split.
    + intros key provider Member. eapply existing_order_survives_accepted_step; [exact Step|].
      apply (Captured key). now rewrite Capture.
    + intros parent Current. eapply existing_order_survives_accepted_step; [exact Step|].
      apply ParentOlder. now rewrite Parent.
Qed.

Theorem reachable_generation_prerequisites_are_strictly_earlier word last :
  D.run_checked D.initial word = Some last -> prerequisites_are_earlier last.
Proof.
  assert (Transport : forall s, O.invariant s -> prerequisites_are_earlier s ->
    D.run_checked s word = Some last -> prerequisites_are_earlier last).
  { induction word as [|command tail IH]; intros s Inv Have Run; cbn [D.run_checked] in Run.
    - now injection Run as <-.
    - destruct (D.next s command) as [after|] eqn:Next; [|discriminate]. cbn [D.then_check] in Run.
      apply (IH after); [eapply O.accepted_step_preserves_exact_ownership
        |eapply accepted_step_preserves_earlier_prerequisites|]; eassumption. }
  intro Run. eapply Transport; [exact (O.accepted_run_has_exact_ownership [] D.initial eq_refl)| |exact Run].
  unfold prerequisites_are_earlier. intros generation e Impossible; discriminate.
Qed.

Theorem earlier_generation_edge_implies_order_of_actual_begin_receipts word s older newer :
  D.run_checked D.initial word = Some s -> generation_earlier s older newer ->
  exists first second,
    nth_error (G.births word) first = Some older /\
    nth_error (G.births word) second = Some newer /\ first < second.
Proof.
  intros Run (Old & New & Earlier). exists (begin_ordinal s older), (begin_ordinal s newer).
  repeat split; try assumption; now apply recorded_generation_ordinal_indexes_actual_begin.
Qed.

Theorem held_capture_has_a_later_live_owner word s prerequisite :
  D.run_checked D.initial word = Some s -> D.dependent_held s prerequisite = true ->
  exists generation e,
    D.episode_at s generation = Some e /\ generation_earlier s prerequisite generation.
Proof.
  intros Run Held. apply D.dependent_spec in Held as (generation & e & Listed & Member).
  apply in_map_iff in Member as ([key actual] & Same & Binding).
  cbn [snd] in Same. subst actual.
  pose proof (K.accepted_run_has_unique_keys _ _ Run) as [_ Episodes].
  assert (At : D.episode_at s generation = Some e)
    by (apply O.unique_entry_in_table_is_exact_lookup; assumption).
  exists generation, e. split; [exact At|].
  pose proof (reachable_generation_prerequisites_are_strictly_earlier _ _ Run _ _ At) as [Captures _].
  exact (Captures _ _ Binding).
Qed.

Theorem begun_child_holder_has_a_later_live_generation word s parent id row generation :
  D.run_checked D.initial word = Some s ->
  In (id, row) (D.child_instances s parent) ->
  D.current_generation row = Some generation ->
  exists e, D.episode_at s generation = Some e /\ generation_earlier s parent generation.
Proof.
  intros Run Child Current. unfold D.child_instances in Child.
  apply filter_In in Child as [Listed Matches]. cbn [snd] in Matches.
  destruct (D.parent_generation row) as [actual|] eqn:Parent; [|discriminate].
  apply Nat.eqb_eq in Matches as <-.
  pose proof (K.accepted_run_has_unique_keys _ _ Run) as [Instances _].
  assert (Owner : D.get (D.instances s) id = Some row)
    by (apply O.unique_entry_in_table_is_exact_lookup; assumption).
  pose proof (O.accepted_run_has_exact_ownership _ _ Run) as Inv.
  destruct (O.pointer_has_exact_episode _ _ _ _ Inv Owner Current) as (e & At & OwnerId).
  assert (FixedParent : D.episode_parent s e = Some parent).
  { unfold D.episode_parent, D.instance_of. rewrite OwnerId, Owner. exact Parent. }
  exists e. split; [exact At|].
  pose proof (reachable_generation_prerequisites_are_strictly_earlier _ _ Run _ _ At) as [_ Parents].
  exact (Parents _ FixedParent).
Qed.

(** Without invocation/startup blockers, choosing a latest generation from
    the intended drain set leaves only unbegun child rows to remove. *)
Corollary newest_live_generation_has_no_begun_holders word s generation :
  D.run_checked D.initial word = Some s ->
  (forall other e, D.episode_at s other = Some e -> begin_ordinal s other <= begin_ordinal s generation) ->
  D.dependent_held s generation = false /\
    forall id row, In (id, row) (D.child_instances s generation) -> D.current_generation row = None.
Proof.
  intros Run Latest. split.
  - destruct (D.dependent_held s generation) eqn:Held; [|reflexivity].
    destruct (held_capture_has_a_later_live_owner _ _ _ Run Held) as (other & e & At & _ & _ & Later).
    pose proof (Latest _ _ At). lia.
  - intros id row InChildren. destruct (D.current_generation row) as [other|] eqn:Current; [|reflexivity].
    destruct (begun_child_holder_has_a_later_live_generation _ _ _ _ _ _ Run InChildren Current)
      as (e & At & _ & _ & Later).
    pose proof (Latest _ _ At). lia.
Qed.


Lemma finite_nonempty_list_has_maximizer {A} (measure : A -> nat) first rest :
  exists latest, In latest (first :: rest) /\
    forall item, In item (first :: rest) -> measure item <= measure latest.
Proof.
  revert first. induction rest as [|head tail IH]; intro first.
  - exists first. cbn [In]. split; [now left|intros item [<-|[]]; reflexivity].
  - destruct (IH head) as (previous & There & Dominates).
    destruct (measure first <=? measure previous) eqn:Ordering.
    + apply Nat.leb_le in Ordering as Older. exists previous. split; [now right|].
      intros item [<-|Later]; [exact Older|now apply Dominates].
    + apply Nat.leb_gt in Ordering as Newest. exists first. split; [now left|].
      intros item [<-|Later]; [reflexivity|]. specialize (Dominates _ Later). lia.
Qed.

Theorem some_live_generation_has_no_begun_holders word s :
  D.run_checked D.initial word = Some s -> D.episodes s <> [] ->
  exists generation e,
    D.episode_at s generation = Some e /\
    D.dependent_held s generation = false /\
    forall id row, In (id, row) (D.child_instances s generation) -> D.current_generation row = None.
Proof.
  intros Run Nonempty.
  destruct (D.episodes s) as [|first rest] eqn:Rows; [contradiction|].
  destruct (finite_nonempty_list_has_maximizer
    (fun row : nat * D.Episode => begin_ordinal s (fst row)) first rest) as ([generation e] & Recorded & Max).
  pose proof (K.accepted_run_has_unique_keys _ _ Run) as [_ Episodes].
  assert (Located : D.episode_at s generation = Some e).
  { apply O.unique_entry_in_table_is_exact_lookup; [exact Episodes|now rewrite Rows]. }
  exists generation, e. split; [exact Located|].
  apply (newest_live_generation_has_no_begun_holders word s generation Run).
  intros other episode At. unfold D.episode_at in At.
  apply D.get_recorded in At. rewrite Rows in At. exact (Max (other, episode) At).
Qed.

End RetirementTopology.
Print Assumptions RetirementTopology.actual_next_begin_requires_earlier_capture_and_parent.
Print Assumptions RetirementTopology.retained_generation_keeps_immutable_capture_and_parent.
Print Assumptions RetirementTopology.reachable_generation_prerequisites_are_strictly_earlier.
Print Assumptions RetirementTopology.earlier_generation_edge_implies_order_of_actual_begin_receipts.
Print Assumptions RetirementTopology.newest_live_generation_has_no_begun_holders.
Print Assumptions RetirementTopology.some_live_generation_has_no_begun_holders.
