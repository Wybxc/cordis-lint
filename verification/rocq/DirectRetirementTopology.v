(** Teardown prerequisites are ordered by genuine accepted Begin receipts.
    The order is allocation time and needs no component/catalog rank. *)
From Stdlib Require Import List Bool PeanoNat Lia Permutation.
Require DirectLifecycle DirectGenerationBudget DirectOwnership DirectAttemptFrames
  DirectTableDomain OrderedLexicalAncestry DirectChildAncestry DirectSpawnBudget
  FixedChildViews FixedChildClose FixedChildRetry DirectChildBeginBudget JointDirectProjection.
Import ListNotations.

Module RetirementTopology.
Module D := DirectLifecycle.DirectReplay.
Module G := DirectGenerationBudget.DirectBudget.
Module O := DirectOwnership.Ownership.
Module K := DirectTableDomain.DirectTableKeys.
Module L := OrderedLexicalAncestry.LexicalAncestry.
Module A := DirectChildAncestry.ChildAncestry.
Module V := FixedChildViews.ChildView.
Module B := DirectChildBeginBudget.ChildBeginBudget.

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

(** The exact current pointer gives the converse of the closing-tree lookup
    inversion for immediate children. *)
Lemma exact_pointer_lists_lexical_child s id row parent child :
  D.get (D.instances s) id = Some row ->
  D.parent_generation row = Some parent ->
  D.current_generation row = Some child ->
  In child (D.child_episodes s parent).
Proof.
  intros Located Parent Pointer. unfold D.child_episodes. apply in_flat_map.
  exists (id, row). split.
  - unfold D.child_instances. apply filter_In. split; [now apply D.get_recorded|].
    cbn [snd]. now rewrite Parent, Nat.eqb_refl.
  - cbn [snd]. rewrite Pointer. now left.
Qed.

Lemma extend_closing_tree_by_open_child s fuel actor parent child e :
  In parent (D.closing_tree s fuel actor) ->
  In child (D.child_episodes s parent) ->
  D.episode_at s child = Some e -> D.open_phase e = true ->
  In child (D.closing_tree s (S fuel) actor).
Proof.
  revert actor. induction fuel as [|remaining IH]; intros actor Marked Edge Found Open;
    [contradiction|].
  cbn [D.closing_tree] in Marked |- *.
  destruct (D.episode_at s actor) as [head|]; [|contradiction].
  destruct (D.open_phase head); [|contradiction].
  right. apply in_flat_map.
  destruct Marked as [<-|Below].
  - exists child. split; [exact Edge|]. cbn [D.closing_tree].
    rewrite Found, Open. now left.
  - apply in_flat_map in Below as (branch & Descends & Prior).
    exists branch. split; [exact Descends|].
    change (In child (D.closing_tree s (S remaining) branch)).
    exact (IH branch Prior Edge Found Open).
Qed.

(** Climb the existing physical chain until reaching the reported actor.
    The reverse inclusion lemmas identify each marked ancestor; growing fuel
    while descending again gives forward inclusion without a phase invariant. *)
Lemma marked_generation_is_covered_with_lexical_chain_fuel
    history s after actor members parent chain :
  D.run_checked D.initial history = Some s ->
  D.next s (D.Close actor members) = Some after ->
  L.lexical_chain s parent chain ->
  forall generation fuel, parent = Some generation ->
    length chain <= fuel -> In generation members ->
    In generation (D.closing_tree s fuel actor).
Proof.
  intros Run Close Chain.
  pose proof (O.accepted_run_has_exact_ownership _ _ Run) as Inv.
  destruct (G.accepted_close_projection _ _ _ _ Close) as (_ & (_ & _ & MarksOpen) & _).
  induction Chain as [|g episode row tail At Owner Tail IH];
    intros generation fuel IsHead Budget Marked; [discriminate|].
  injection IsHead as <-. cbn [length] in Budget. destruct fuel as [|remaining]; [lia|].
  assert (Open : D.open_phase episode = true).
  { specialize (MarksOpen g Marked). unfold G.open_value, G.phase_at in MarksOpen.
    rewrite At in MarksOpen. cbn [option_map] in MarksOpen.
    unfold D.open_phase. destruct (D.phase episode); intuition discriminate. }
  destruct (Nat.eq_dec g actor) as [->|Other].
  - cbn [D.closing_tree]. rewrite At, Open. now left.
  - destruct (O.episode_has_exact_pointer _ _ _ Inv At) as (actual & ExactOwner & Pointer).
    rewrite Owner in ExactOwner. injection ExactOwner as <-.
    unfold D.instance_of in Owner.
    destruct (D.parent_generation row) as [p|] eqn:Parent.
    + destruct (A.accepted_child_close_is_own_or_marks_the_same_parent
        _ _ _ _ _ _ _ _ _ Run Owner Parent Pointer Close Marked) as [Same|MarkedParent];
        [contradiction|].
      eapply extend_closing_tree_by_open_child; [apply (IH p remaining eq_refl); [lia|exact MarkedParent]| |exact At|exact Open].
      eapply exact_pointer_lists_lexical_child; eassumption.
    + destruct (D.placement row) as [slot|p slot] eqn:Place;
        [|unfold D.parent_generation in Parent; now rewrite Place in Parent].
      exfalso. apply Other.
      eapply O.reachable_root_generation_close_is_its_own_actor; eassumption.
Qed.

Theorem accepted_close_covers_open_lexical_child
    history s after actor members child e parent :
  D.run_checked D.initial history = Some s ->
  D.next s (D.Close actor members) = Some after ->
  D.episode_at s child = Some e -> D.episode_parent s e = Some parent ->
  D.open_phase e = true -> In parent members -> In child members.
Proof.
  intros Run Close At Parent Open Marked.
  pose proof (O.accepted_run_has_exact_ownership _ _ Run) as Inv.
  destruct (O.episode_has_exact_pointer _ _ _ Inv At) as (row & Owner & Pointer).
  unfold D.episode_parent in Parent. rewrite Owner in Parent. cbn [D.then_check] in Parent.
  unfold D.instance_of in Owner.
  pose proof (A.reachable_child_has_its_parent_episode _ _ Run) as Links.
  destruct (Links _ _ _ Owner Parent) as (p & ParentAt).
  destruct (L.reachable_parent_has_chain_within_actual_fuel _ _ _ _ Run ParentAt)
    as (chain & Chain & _ & Bound).
  assert (ParentInTree : In parent (D.closing_tree s (length (D.instances s)) actor)).
  { eapply marked_generation_is_covered_with_lexical_chain_fuel;
      [exact Run|exact Close|exact Chain|reflexivity|exact Bound|exact Marked]. }
  destruct (D.atomic_close_checks_exact_tree _ _ _ _ Close) as [Exact _].
  apply (Permutation_in child (Permutation_sym Exact)).
  eapply extend_closing_tree_by_open_child; [exact ParentInTree| |exact At|exact Open].
  eapply exact_pointer_lists_lexical_child; eassumption.
Qed.

Lemma active_after_was_active_or_published s command after generation :
  D.next s command = Some after -> D.active_id after generation = true ->
  D.active_id s generation = true \/ command = D.Publish generation.
Proof.
  intros Step Active.
  destruct (G.accepted_direct_step_projects_generation_observation _ _ _ Step) as (_ & _ & Phase).
  apply V.active_id_phase_index in Active. rewrite V.active_id_phase_index.
  rewrite Phase in Active. destruct command; cbn [G.advance_phase] in Active; try (now left).
  all: try solve [
    unfold G.phase_write in Active;
    match type of Active with context [Nat.eqb ?target ?query] =>
      destruct (target =? query) eqn:Same;
      [first [discriminate | apply Nat.eqb_eq in Same as ->; now right] | now left]
    end ].
  destruct (D.member generation newly_closed); [discriminate|now left].
Qed.

Lemma previously_active_survives_or_is_closed s command after generation :
  O.invariant s -> D.next s command = Some after -> D.active_id s generation = true ->
  D.active_id after generation = true \/
  exists actor members, command = D.Close actor members /\ In generation members.
Proof.
  intros Inv Step Active.
  assert (Known : In generation (D.used_generations s)).
  { unfold D.active_id in Active. destruct (D.episode_at s generation) as [ep|] eqn:At; [|discriminate].
    eapply O.generation_history; eassumption. }
  destruct (G.accepted_direct_step_projects_generation_observation _ _ _ Step) as (_ & Admitted & Phase).
  apply V.active_id_phase_index in Active. rewrite V.active_id_phase_index, Phase.
  destruct command; cbn [G.advance_phase G.admitted_phase] in *; try (now left).
  all: try solve [
    unfold G.phase_write;
    match goal with |- context [Nat.eqb ?target ?query] =>
      destruct (target =? query) eqn:Same;
      [apply Nat.eqb_eq in Same as ->; first [now left | exfalso; intuition congruence] | now left]
    end ].
  destruct (D.member generation newly_closed) eqn:Included; [right|now left].
  apply D.member_spec in Included. eauto.
Qed.

Definition active_child_has_active_lexical_parent s :=
  forall g e parent, D.episode_at s g = Some e -> D.phase e = D.Active ->
    D.episode_parent s e = Some parent -> D.active_id s parent = true.

Lemma accepted_step_preserves_active_lexical_parent
    history s command after :
  D.run_checked D.initial history = Some s ->
  active_child_has_active_lexical_parent s ->
  D.next s command = Some after -> active_child_has_active_lexical_parent after.
Proof.
  intros History Prior Step g e parent At Active Parent.
  pose proof (O.accepted_run_has_exact_ownership _ _ History) as Inv.
  assert (One : D.run_checked s [command] = Some after).
  { cbn [D.run_checked]. now rewrite Step. }
  assert (IsActive : D.active_id after g = true).
  { unfold D.active_id, D.active. now rewrite At, Active. }
  destruct (active_after_was_active_or_published _ _ _ _ Step IsActive) as [OldActive | ->].
  - unfold D.active_id in OldActive.
    destruct (D.episode_at s g) as [old|] eqn:Old; [|discriminate].
    assert (OldPhase : D.phase old = D.Active).
    { unfold D.active in OldActive. now destruct (D.phase old). }
    destruct (retained_generation_keeps_immutable_capture_and_parent
      _ _ _ _ _ _ Inv One Old At) as [_ SameParent].
    rewrite <- SameParent in Parent.
    pose proof (Prior _ _ _ Old OldPhase Parent) as ParentActive.
    destruct (previously_active_survives_or_is_closed _ _ _ _ Inv Step ParentActive)
      as [Still|(actor & members & -> & Marked)]; [exact Still|].
    assert (OldOpen : D.open_phase old = true) by (unfold D.open_phase; now rewrite OldPhase).
    pose proof (accepted_close_covers_open_lexical_child
      _ _ _ _ _ _ _ _ History Step Old Parent OldOpen Marked) as ChildMarked.
    apply D.member_spec in ChildMarked.
    destruct (G.accepted_close_projection _ _ _ _ Step) as (_ & _ & Phase).
    specialize (Phase g). cbn [G.advance_phase] in Phase. rewrite ChildMarked in Phase.
    apply V.active_id_phase_index in IsActive. congruence.
  - destruct (D.publish_requires_complete_current_view _ _ _ Step)
      as (old & row & _ & Old & Owner & _ & Current & _).
    destruct (retained_generation_keeps_immutable_capture_and_parent
      _ _ _ _ _ _ Inv One Old At) as [_ SameParent].
    rewrite <- SameParent in Parent. unfold D.episode_parent in Parent.
    rewrite Owner in Parent. cbn [D.then_check] in Parent.
    assert (ParentActive : D.active_id s parent = true).
    { unfold D.compute_view in Current. destruct (D.definition_of s row); cbn [D.then_check] in Current;
        [|discriminate].
      rewrite Parent in Current. now destruct (D.active_id s parent). }
    destruct (previously_active_survives_or_is_closed _ _ _ _ Inv Step ParentActive)
      as [Still|(actor & members & Different & _)]; [exact Still|discriminate].
Qed.

Theorem reachable_active_child_has_active_lexical_parent history s :
  D.run_checked D.initial history = Some s -> active_child_has_active_lexical_parent s.
Proof.
  revert s. induction history using rev_ind; intros s Run.
  - cbn [D.run_checked] in Run. injection Run as <-. unfold active_child_has_active_lexical_parent.
    intros g e p At. discriminate.
  - apply DirectSpawnBudget.SpawnBudget.accepted_prefix_split in Run as (before & Prior & Last).
    cbn [D.run_checked] in Last. destruct (D.next before x) as [after|] eqn:Step; [|discriminate].
    cbn [D.then_check D.run_checked] in Last. injection Last as <-.
    eapply accepted_step_preserves_active_lexical_parent; [exact Prior| |exact Step].
    now apply IHhistory.
Qed.

Theorem reachable_active_lexical_chain history s first chain :
  D.run_checked D.initial history = Some s ->
  L.lexical_chain s (Some first) chain ->
  D.active_id s first = true ->
  Forall (fun frame => D.active_id s (L.generation_id frame) = true) chain.
Proof.
  intros Run Chain Active. pose proof (reachable_active_child_has_active_lexical_parent _ _ Run) as Inv.
  assert (Every : forall root frames, L.lexical_chain s root frames ->
    (forall current, root = Some current -> D.active_id s current = true) ->
    Forall (fun frame => D.active_id s (L.generation_id frame) = true) frames).
  { intros root frames Walk. induction Walk as [|g e row tail At Owner Tail IH]; intro Head.
    - constructor.
    - pose proof (Head g eq_refl) as Alive. constructor; [exact Alive|].
      apply IH. intros parent Parent.
      assert (Phase : D.phase e = D.Active).
      { unfold D.active_id, D.active in Alive. rewrite At in Alive. now destruct (D.phase e). }
      apply (Inv g e parent At Phase). unfold D.episode_parent. now rewrite Owner. }
  apply (Every _ _ Chain). intros g [= <-]. exact Active.
Qed.

Lemma reachable_private_selection_from_active_parent_is_active history s parent key generation :
  D.run_checked D.initial history = Some s -> D.active_id s parent = true ->
  D.nearest_private s (length (D.instances s)) (Some parent) key = Some generation ->
  D.active_id s generation = true.
Proof.
  intros Run Parent Select.
  pose proof Parent as AtParent. unfold D.active_id in AtParent.
  destruct (D.episode_at s parent) as [episode|] eqn:At; [|discriminate].
  destruct (L.reachable_parent_has_chain_within_actual_fuel _ _ _ _ Run At)
    as (chain & Chain & _ & Bound).
  pose proof (reachable_active_lexical_chain _ _ _ _ Run Chain Parent) as Alive.
  rewrite (L.nearest_private_at_sufficient_fuel_matches_ordered_chain _ _ _ _ _ Chain Bound) in Select.
  unfold L.first_private_on_chain in Select.
  destruct (find _ chain) as [frame|] eqn:Found; [|discriminate].
  cbn [option_map] in Select. injection Select as <-.
  apply find_some in Found as [Member _]. rewrite Forall_forall in Alive.
  exact (Alive frame Member).
Qed.

Lemma fixed_active_parent_keeps_local_requirement
    history s word after parent dep :
  D.run_checked D.initial history = Some s -> D.run_checked s word = Some after ->
  D.active_id s parent = true -> D.active_id after parent = true -> D.local dep = true ->
  D.find_requirement after (Some parent) dep = D.find_requirement s (Some parent) dep.
Proof.
  intros History Run Active LaterActive Local.
  pose proof Active as Before. pose proof LaterActive as Later.
  unfold D.active_id in Before, Later.
  destruct (D.episode_at s parent) as [old|] eqn:Old; [|discriminate].
  destruct (D.episode_at after parent) as [current|] eqn:Current; [|discriminate].
  destruct (V.fixed_parent_nearest_private_keeps_provider_identity
    _ _ _ _ _ _ _ (D.service dep) History Run Old Current Active) as [Same _].
  unfold D.find_requirement. rewrite Local, Same.
  destruct (D.nearest_private s (length (D.instances s)) (Some parent) (D.service dep))
    as [selected|] eqn:Selected; [|reflexivity].
  assert (Reachable : D.run_checked D.initial (history ++ word) = Some after)
    by (eapply O.accepted_run_append; eassumption).
  pose proof (reachable_private_selection_from_active_parent_is_active _ _ _ _ _
      History Active Selected) as FirstSelection.
  pose proof (reachable_private_selection_from_active_parent_is_active _ _ _ _ _
      Reachable LaterActive Same) as LastSelection.
  unfold D.active_option. now rewrite FirstSelection, LastSelection.
Qed.

(** Captures are compared by declaration slot, so the proof also handles
    repeated service keys in the finite resolver. *)
Theorem accepted_fixed_parent_ordinary_begins_have_equal_capture
    history s started gap after resumed id child parent g next first final :
  D.run_checked D.initial history = Some s ->
  D.get (D.instances s) id = Some child -> D.parent_generation child = Some parent ->
  D.next s (D.Begin id g first) = Some started ->
  D.run_checked started gap = Some after ->
  D.next after (D.Begin id next final) = Some resumed -> first = final.
Proof.
  intros History At Parent Begin Gap Again.
  assert (Run : D.run_checked s (D.Begin id g first :: gap) = Some after).
  { cbn [D.run_checked]. now rewrite Begin. }
  pose proof (O.accepted_run_has_exact_ownership _ _ History) as Inv.
  apply D.accepted_begin in Begin as (x & row & AtX & Decl & First & _ & Guard & _).
  apply D.accepted_begin in Again as (y & row' & AtY & LaterDecl & Final & _ & LaterGuard & _).
  rewrite At in AtX. injection AtX as <-.
  destruct (DirectAttemptFrames.DemandFrame.extant_instance_keeps_component_and_placement
    _ _ _ _ _ _ Inv Run At AtY) as [Component Placement].
  assert (LaterParent : D.parent_generation y = Some parent)
    by (unfold D.parent_generation in *; now rewrite Placement).
  assert (SameDecl : D.definition_of after y = Some row).
  { unfold D.definition_of in *. rewrite Component.
    exact (V.accepted_run_preserves_catalog_row _ _ _ _ _ Run Decl). }
  rewrite SameDecl in LaterDecl. injection LaterDecl as <-.
  unfold D.compute_view in First, Final. rewrite Decl, Parent in First.
  rewrite SameDecl, LaterParent in Final. cbn [D.then_check] in First, Final.
  destruct (D.active_id s parent) eqn:Active; [|discriminate].
  destruct (D.active_id after parent) eqn:LaterActive; [|discriminate].
  pose proof Active as Before. pose proof LaterActive as Later.
  unfold D.active_id in Before, Later.
  destruct (D.episode_at s parent) as [old|] eqn:Old; [|discriminate].
  destruct (D.episode_at after parent) as [current|] eqn:Current; [|discriminate].
  assert (Same : D.resolve_requirements s (Some parent) (D.requirements row) =
    D.resolve_requirements after (Some parent) (D.requirements row)).
  { apply V.resolve_requirements_agrees_on_slots. intros dep Member.
    symmetry. destruct (D.local dep) eqn:Local.
    - eapply fixed_active_parent_keeps_local_requirement; eassumption.
    - exact (V.guarded_public_requirements_do_not_retarget
        s (D.Begin id g first :: gap) after child y row parent old current
        Inv Run Parent LaterParent Old Current Guard LaterGuard dep Member Local). }
  congruence.
Qed.

Theorem ordinary_physical_child_starts_at_most_once
    word last history initial_generation captured suffix start started id child parent :
  D.run_checked D.initial word = Some last ->
  word = history ++ D.Begin id initial_generation captured :: suffix ->
  B.captures_of id history = [] ->
  D.run_checked D.initial history = Some start ->
  D.next start (D.Begin id initial_generation captured) = Some started ->
  D.get (D.instances start) id = Some child -> D.parent_generation child = Some parent ->
  length (B.captures_of id word) <= 1.
Proof.
  intros Run Word First History Begin At Parent.
  assert (Head : B.captures_of id word = captured :: B.captures_of id suffix).
  { rewrite Word. unfold B.captures_of in *. rewrite flat_map_app, First.
    cbn [flat_map B.capture_of app]. now rewrite Nat.eqb_refl. }
  rewrite Head. destruct (B.captures_of id suffix) as [|later remaining] eqn:Later;
    [cbn [length]; lia|].
  exfalso.
  change (B.captures_of id suffix = [] ++ later :: remaining) in Later.
  apply B.split_at_projected_capture in Later as (gap & next & tail & Split & NoMiddle & _).
  rewrite Word in Run.
  apply DirectSpawnBudget.SpawnBudget.accepted_prefix_split in Run as (current & Trace & Rest).
  assert (current = start) by congruence. subst current.
  cbn [D.run_checked] in Rest. rewrite Begin in Rest. cbn [D.then_check] in Rest.
  rewrite Split in Rest.
  apply DirectSpawnBudget.SpawnBudget.accepted_prefix_split in Rest as (middle & Gap & Tail).
  cbn [D.run_checked] in Tail.
  destruct (D.next middle (D.Begin id next later)) as [resumed|] eqn:Again; [|discriminate].
  pose proof (accepted_fixed_parent_ordinary_begins_have_equal_capture
    _ _ _ _ _ _ _ _ _ _ _ _ _ History At Parent Begin Gap Again) as Same.
  subst later. apply B.empty_captures_have_no_matching_begins in NoMiddle.
  exact (FixedChildRetry.ChildRetry.same_fixed_child_cannot_restart_with_an_unchanged_capture
    _ _ _ _ _ _ _ _ _ _ _ _ History At Parent Begin Gap NoMiddle Again).
Qed.

Module P := JointDirectProjection.DirectProjection.
Module J := P.J.
Module X := P.X.
Module Joined := P.Joined.

(** The ordinary Joint chronology checks exactly the same Direct steps. *)
Theorem ordinary_joint_physical_child_starts_at_most_once
    word last history s started id child generation parent captured suffix :
  X.run Joined.adapter Joined.initial word = Some last ->
  word = history ++ X.Lifecycle (J.Lifecycle (D.Begin id generation captured)) :: suffix ->
  B.captures_of id (P.only_direct history) = [] ->
  X.run Joined.adapter Joined.initial history = Some s ->
  X.next Joined.adapter s (X.Lifecycle (J.Lifecycle (D.Begin id generation captured))) = Some started ->
  D.get (D.instances (J.direct (X.base s))) id = Some child ->
  D.parent_generation child = Some parent ->
  length (B.captures_of id (P.only_direct word)) <= 1.
Proof.
  intros Run Word First History Begin At Parent.
  assert (Projection : P.only_direct word =
    P.only_direct history ++ D.Begin id generation captured :: P.only_direct suffix).
  { rewrite Word. unfold P.only_direct at 1. rewrite flat_map_app. reflexivity. }
  exact (ordinary_physical_child_starts_at_most_once _ _ _ _ _ _ _ _ _ _ _
    (P.accepted_chronology_projects_exact_direct_run _ _ _ Run) Projection First
    (P.accepted_chronology_projects_exact_direct_run _ _ _ History)
    (P.chronological_step_keeps_exact_direct_state _ _ _ Begin) At Parent).
Qed.

End RetirementTopology.
Print Assumptions RetirementTopology.actual_next_begin_requires_earlier_capture_and_parent.
Print Assumptions RetirementTopology.retained_generation_keeps_immutable_capture_and_parent.
Print Assumptions RetirementTopology.reachable_generation_prerequisites_are_strictly_earlier.
Print Assumptions RetirementTopology.earlier_generation_edge_implies_order_of_actual_begin_receipts.
Print Assumptions RetirementTopology.newest_live_generation_has_no_begun_holders.
Print Assumptions RetirementTopology.some_live_generation_has_no_begun_holders.
Print Assumptions RetirementTopology.accepted_close_covers_open_lexical_child.
Print Assumptions RetirementTopology.reachable_active_lexical_chain.
Print Assumptions RetirementTopology.accepted_fixed_parent_ordinary_begins_have_equal_capture.
Print Assumptions RetirementTopology.ordinary_physical_child_starts_at_most_once.
Print Assumptions RetirementTopology.ordinary_joint_physical_child_starts_at_most_once.
