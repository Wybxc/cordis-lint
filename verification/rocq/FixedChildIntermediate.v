(** Equal actual accepted child views have no hidden failed or different
    view at an accepted replay cut between them. *)
From Stdlib Require Import List Bool PeanoNat Lia.
Require FixedChildViews DirectOwnership DirectGenerationBudget DirectPhaseRank.
Import ListNotations.

Module ChildIntermediate.
Module D := DirectLifecycle.DirectReplay.
Module O := DirectOwnership.Ownership.
Module G := DirectGenerationBudget.DirectBudget.
Module P := DirectPhaseRank.PhaseRank.

Lemma later_resolved_requirements_entail_previous_resolution earlier later parent deps final :
  (forall dep provider, In dep deps -> D.find_requirement later parent dep = Some provider ->
    D.find_requirement earlier parent dep = Some provider) ->
  D.resolve_requirements later parent deps = Some final ->
  exists first, D.resolve_requirements earlier parent deps = Some first.
Proof.
  revert final. induction deps as [|dep rest IH]; intros final Transfer View; cbn [D.resolve_requirements] in *.
  - now exists [].
  - assert (TailTransfer : forall d provider, In d rest -> D.find_requirement later parent d = Some provider ->
      D.find_requirement earlier parent d = Some provider).
    { intros. eapply Transfer; [now right|eassumption]. }
    destruct (D.find_requirement later parent dep) as [provider|] eqn:After.
    + rewrite (Transfer dep provider ltac:(now left) After).
      destruct (D.resolve_requirements later parent rest) as [tail|] eqn:Tail; [|discriminate].
      destruct (IH tail TailTransfer eq_refl) as [before Before]. rewrite Before.
      now exists ((D.service dep, provider) :: before).
    + destruct (D.optional dep); [|discriminate].
      destruct (IH final TailTransfer View) as [before Before]. rewrite Before.
      destruct (D.find_requirement earlier parent dep) as [provider|];
        [now exists ((D.service dep, provider) :: before)|now exists before].
Qed.

Lemma parent_is_active_at_every_cut left middle right earlier later parent :
  O.invariant left -> D.run_checked left earlier = Some middle -> D.run_checked middle later = Some right ->
  D.active_id left parent = true -> D.active_id right parent = true -> D.active_id middle parent = true.
Proof.
  intros Inv Prefix Suffix Before After.
  pose proof (O.accepted_run_preserves_exact_ownership _ _ _ Prefix Inv) as MiddleInv.
  pose proof (FixedChildViews.ChildView.actively_published_rank _ _ Inv Before) as Age.
  pose proof (G.direct_run_has_generation_observations _ _ _ Prefix) as Steps.
  pose proof (P.observed_run_keeps_monotone_generation_rank _ _ _ parent Steps) as DoesNotRewind.
  apply (FixedChildViews.ChildView.previously_published_binding_cannot_reappear _ _ _ _ MiddleInv Suffix);
    [unfold FixedChildViews.ChildView.published_at_least; lia|exact After].
Qed.

Lemma compute_child_view_under_live_parent s x row parent :
  D.definition_of s x = Some row -> D.parent_generation x = Some parent -> D.active_id s parent = true ->
  D.compute_view s x = D.resolve_requirements s (Some parent) (D.requirements row).
Proof. intros Decl Parent Active. unfold D.compute_view. rewrite Decl. cbn [D.then_check]. now rewrite Parent, Active. Qed.

Lemma successful_child_view_needs_active_parent s x parent capture :
  D.parent_generation x = Some parent -> D.compute_view s x = Some capture -> D.active_id s parent = true.
Proof.
  intros Parent View. unfold D.compute_view in View.
  destruct (D.definition_of s x); [|discriminate]. cbn [D.then_check] in View. rewrite Parent in View.
  now destruct (D.active_id s parent).
Qed.

Lemma immediate_parent_private_lanes_persist s word after parent row :
  O.invariant s -> D.run_checked s word = Some after -> D.active_id s parent = true -> D.active_id after parent = true ->
  FixedChildViews.ChildView.shares_immediate_private_lanes s parent row -> FixedChildViews.ChildView.shares_immediate_private_lanes after parent row.
Proof.
  intros Inv Run Prior Later Private e dep Found Member Local.
  unfold D.active_id in Prior, Later.
  destruct (D.episode_at s parent) as [old|] eqn:At; [|discriminate]. rewrite Found in Later.
  eapply FixedChildViews.ChildView.active_parent_keeps_immediate_private_bindings;
    [exact Inv|exact Run|exact At|exact Found|exact Prior|exact Later|exact (Private _ _ At Member Local)].
Qed.

Lemma full_child_requirements_transfer_backwards s word after parent row dep provider :
  O.invariant s -> FixedChildViews.ChildView.captures_have_published s -> D.run_checked s word = Some after ->
  D.active_id s parent = true -> D.active_id after parent = true -> FixedChildViews.ChildView.shares_immediate_private_lanes s parent row ->
  In dep (D.requirements row) -> D.find_requirement after (Some parent) dep = Some provider ->
  D.find_requirement s (Some parent) dep = Some provider.
Proof.
  intros Inv Captured Run WasActive IsActive Private Member Found.
  pose proof (immediate_parent_private_lanes_persist _ _ _ _ _ Inv Run WasActive IsActive Private) as LaterPrivate.
  unfold D.active_id in WasActive, IsActive.
  destruct (D.episode_at s parent) as [old|] eqn:Old; [|discriminate].
  destruct (D.episode_at after parent) as [future|] eqn:Future; [|discriminate].
  destruct (D.local dep) eqn:Local.
  - pose proof (O.accepted_run_preserves_exact_ownership _ _ _ Run Inv) as LaterInv.
    pose proof (FixedChildViews.ChildView.immediate_parent_private_lane_resolves_to_parent _ _ _ _ _ LaterInv Future IsActive
      (LaterPrivate _ _ Future Member Local) eq_refl Local) as Actual.
    rewrite Actual in Found. injection Found as <-.
    eapply FixedChildViews.ChildView.immediate_parent_private_lane_resolves_to_parent;
      [exact Inv|exact Old|exact WasActive|exact (Private _ _ Old Member Local)|reflexivity|exact Local].
  - eapply FixedChildViews.ChildView.inherited_global_resolution_can_only_lose_bindings; eassumption.
Qed.

Lemma sandwich_equal_subsequences first middle :
  FixedChildViews.ChildView.ViewSubsequence middle first -> FixedChildViews.ChildView.ViewSubsequence first middle -> middle = first.
Proof.
  intros Lower Upper. eapply FixedChildViews.ChildView.equal_length_subsequence_is_equal; [exact Lower|].
  pose proof (FixedChildViews.ChildView.subsequence_never_grows _ _ Lower). pose proof (FixedChildViews.ChildView.subsequence_never_grows _ _ Upper). lia.
Qed.

(** The supplied row identities use only immutable layout data. Neither
    the middle state nor the fact that its view resolves is supplied. *)
Theorem equal_calculated_child_views_force_exact_intermediate_view
    history left earlier middle later right x y z row parent captured :
  D.run_checked D.initial history = Some left ->
  D.run_checked left earlier = Some middle -> D.run_checked middle later = Some right ->
  D.parent_generation x = Some parent -> D.parent_generation y = Some parent -> D.parent_generation z = Some parent ->
  D.component x = D.component y -> D.component x = D.component z ->
  D.definition_of left x = Some row -> FixedChildViews.ChildView.shares_immediate_private_lanes left parent row ->
  D.compute_view left x = Some captured -> D.compute_view right z = Some captured ->
  D.compute_view middle y = Some captured.
Proof.
  intros History Prefix Suffix ParentLeft ParentMiddle ParentRight CompMiddle CompRight Decl Shared LeftView RightView.
  pose proof (O.accepted_run_has_exact_ownership _ _ History) as Inv.
  pose proof (O.accepted_run_append _ _ _ _ _ History Prefix) as MiddleHistory.
  pose proof (O.accepted_run_has_exact_ownership _ _ MiddleHistory) as MiddleInv.
  pose proof (FixedChildViews.ChildView.reachable_captures_reference_only_already_published _ _ MiddleHistory) as MiddleCaptured.
  pose proof (successful_child_view_needs_active_parent _ _ _ _ ParentLeft LeftView) as LeftActive.
  pose proof (successful_child_view_needs_active_parent _ _ _ _ ParentRight RightView) as RightActive.
  pose proof (parent_is_active_at_every_cut _ _ _ _ _ _ Inv Prefix Suffix LeftActive RightActive) as MiddleActive.
  pose proof (immediate_parent_private_lanes_persist _ _ _ _ _ Inv Prefix LeftActive MiddleActive Shared) as MiddleShared.
  assert (MiddleDecl : D.definition_of middle y = Some row).
  { unfold D.definition_of in Decl |- *. rewrite <- CompMiddle.
    exact (FixedChildViews.ChildView.accepted_run_preserves_catalog_row _ _ _ _ _ Prefix Decl). }
  assert (RightDecl : D.definition_of right z = Some row).
  { unfold D.definition_of in MiddleDecl |- *. rewrite <- CompRight, CompMiddle.
    exact (FixedChildViews.ChildView.accepted_run_preserves_catalog_row _ _ _ _ _ Suffix MiddleDecl). }
  pose proof RightView as RightResolved.
  rewrite (compute_child_view_under_live_parent _ _ _ _ RightDecl ParentRight RightActive) in RightResolved.
  destruct (later_resolved_requirements_entail_previous_resolution middle right (Some parent)
    (D.requirements row) captured) as [mid_view MidResolved].
  { intros dep provider. eapply full_child_requirements_transfer_backwards;
      [exact MiddleInv|exact MiddleCaptured|exact Suffix|exact MiddleActive|exact RightActive|exact MiddleShared]. }
  { exact RightResolved. }
  assert (MiddleView : D.compute_view middle y = Some mid_view).
  { now rewrite (compute_child_view_under_live_parent _ _ _ _ MiddleDecl ParentMiddle MiddleActive). }
  pose proof (FixedChildViews.ChildView.fixed_child_view_with_immediate_private_lanes_decreases _ _ _ _ _ _ _ _ _ _
    History Prefix ParentLeft ParentMiddle CompMiddle Decl Shared LeftView MiddleView) as [Lower _].
  assert (CompToRight : D.component y = D.component z) by congruence.
  pose proof (FixedChildViews.ChildView.fixed_child_view_with_immediate_private_lanes_decreases _ _ _ _ _ _ _ _ _ _
    MiddleHistory Suffix ParentMiddle ParentRight CompToRight MiddleDecl MiddleShared MiddleView RightView) as [Upper _].
  rewrite (sandwich_equal_subsequences _ _ Lower Upper) in MiddleView. exact MiddleView.
Qed.

Lemma used_instance_history_extends s word after id :
  D.run_checked s word = Some after -> In id (D.used_instances s) -> In id (D.used_instances after).
Proof.
  revert s. induction word as [|command tail IH]; intros s Run Known; cbn [D.run_checked] in Run.
  - now injection Run as <-.
  - destruct (D.next s command) as [middle|] eqn:Step; [|discriminate]. cbn [D.then_check] in Run.
    apply (IH _ Run).
    destruct (DirectAttemptFrames.DemandFrame.existing_metadata_may_only_disappear _ _ _ _ Known Step) as [Still _]. exact Still.
Qed.

Lemma known_instance_present_at_endpoint_was_present_at_an_earlier_cut s word after id found :
  D.run_checked s word = Some after -> In id (D.used_instances s) ->
  D.get (D.instances after) id = Some found -> exists earlier, D.get (D.instances s) id = Some earlier.
Proof.
  intros Run Known Found. destruct (D.get (D.instances s) id) as [row|] eqn:Earlier; [now exists row|].
  destruct (DirectAttemptFrames.DemandFrame.accepted_run_keeps_prior_metadata _ _ _ _ Known Run) as [Frame|Gone];
    unfold O.instance_metadata in *; rewrite ?Found, ?Earlier in *; discriminate.
Qed.

Theorem equal_accepted_fixed_parent_child_begins_fix_every_intermediate_view
    history s first_state prefix middle suffix right final_state id child row g next parent captured :
  D.run_checked D.initial history = Some s ->
  D.get (D.instances s) id = Some child -> D.parent_generation child = Some parent ->
  D.definition_of s child = Some row -> FixedChildViews.ChildView.shares_immediate_private_lanes s parent row ->
  D.next s (D.Begin id g captured) = Some first_state ->
  D.run_checked first_state prefix = Some middle ->
  D.run_checked middle suffix = Some right ->
  D.next right (D.Begin id next captured) = Some final_state ->
  exists child_middle, D.get (D.instances middle) id = Some child_middle /\
    D.component child_middle = D.component child /\ D.placement child_middle = D.placement child /\
    D.parent_generation child_middle = Some parent /\ D.definition_of middle child_middle = Some row /\
    D.compute_view middle child_middle = Some captured.
Proof.
  intros History Initial Parent Decl Private Begin Prefix Suffix BeginAgain.
  assert (ToMiddle : D.run_checked s (D.Begin id g captured :: prefix) = Some middle).
  { cbn [D.run_checked]. now rewrite Begin. }
  pose proof (O.accepted_run_append _ _ _ _ _ ToMiddle Suffix) as ToRight.
  pose proof (O.accepted_run_has_exact_ownership _ _ History) as Inv.
  pose proof (O.instance_history _ Inv _ _ Initial) as Known.
  pose proof (used_instance_history_extends _ _ _ _ ToMiddle Known) as StillKnown.
  apply D.accepted_begin in Begin as (x & _ & Located & _ & LeftView & _).
  rewrite Initial in Located. injection Located as <-.
  apply D.accepted_begin in BeginAgain as (last_child & _ & RightLookup & _ & RightView & _).
  destruct (known_instance_present_at_endpoint_was_present_at_an_earlier_cut _ _ _ _ _ Suffix StillKnown RightLookup)
    as [child_middle MiddleLookup].
  destruct (DirectAttemptFrames.DemandFrame.extant_instance_keeps_component_and_placement _ _ _ _ _ _ Inv ToMiddle Initial MiddleLookup)
    as [MiddleComp MiddlePlacement].
  destruct (DirectAttemptFrames.DemandFrame.extant_instance_keeps_component_and_placement _ _ _ _ _ _ Inv ToRight Initial RightLookup)
    as [RightComp RightPlacement].
  assert (MiddleParent : D.parent_generation child_middle = Some parent) by (unfold D.parent_generation in *; now rewrite MiddlePlacement).
  assert (RightParent : D.parent_generation last_child = Some parent) by (unfold D.parent_generation in *; now rewrite RightPlacement).
  assert (MiddleDeclared : D.definition_of middle child_middle = Some row).
  { unfold D.definition_of in Decl |- *. rewrite MiddleComp.
    exact (FixedChildViews.ChildView.accepted_run_preserves_catalog_row _ _ _ _ _ ToMiddle Decl). }
  exists child_middle. repeat split; try assumption.
  exact (equal_calculated_child_views_force_exact_intermediate_view history s _ middle suffix right
    child child_middle last_child row parent captured History ToMiddle Suffix Parent MiddleParent RightParent
    (eq_sym MiddleComp) (eq_sym RightComp) Decl Private LeftView RightView).
Qed.

End ChildIntermediate.
Print Assumptions ChildIntermediate.later_resolved_requirements_entail_previous_resolution.
Print Assumptions ChildIntermediate.equal_calculated_child_views_force_exact_intermediate_view.
Print Assumptions ChildIntermediate.equal_accepted_fixed_parent_child_begins_fix_every_intermediate_view.
