(** Lexical parent paths follow older instance allocations. The same
    existing allocation history that forbids identifier reuse also bounds
    the lookup depth; the runtime carries no extra path certificate. *)
From Stdlib Require Import List PeanoNat Bool Lia Arith.Wf_nat.
Require DirectLifecycle DirectOwnership DirectChildAncestry DirectAttemptFrames DirectSpawnBudget DirectGenerationBudget.
Import ListNotations.

Module LexicalAncestry.
Module D := DirectLifecycle.DirectReplay.
Module O := DirectOwnership.Ownership.
Module E := DirectAttemptFrames.EpisodeFrame.
Module G := DirectGenerationBudget.DirectBudget.

Definition captured_at s g := option_map (fun e => (D.owner_instance e, D.view e)) (D.episode_at s g).
Lemma existing_episode_after_nonbirth_was_present s command after g episode :
  D.next s command = Some after -> ~ In g (G.birth command) ->
  D.episode_at after g = Some episode -> exists old, D.episode_at s g = Some old.
Proof.
  intros Step NoBirth After.
  destruct (D.episode_at s g) as [old|] eqn:Before; [now exists old|].
  pose proof (G.accepted_direct_step_projects_generation_observation _ _ _ Step) as [_ [Allowed Update]].
  assert (Absent : G.phase_at s g = None) by (unfold G.phase_at; now rewrite Before).
  pose proof (Update g) as Delta. unfold G.phase_at at 1 in Delta. rewrite After in Delta.
  destruct command; cbn [G.advance_phase G.admitted_phase G.birth] in *;
    rewrite ?Absent in Delta; try discriminate.
  all: try match type of Delta with context [G.phase_write ?id ?subject _ _] =>
    unfold G.phase_write in Delta;
    destruct (id =? subject) eqn:Same; [apply Nat.eqb_eq in Same; subst id|discriminate]
  end.
  - exfalso. apply NoBirth. now left.
  - congruence.
  - destruct Allowed; congruence.
  - destruct (D.member g newly_closed) eqn:Marked; [|discriminate].
    apply D.member_spec in Marked. destruct Allowed as (_ & _ & Open).
    specialize (Open _ Marked). rewrite Absent in Open. unfold G.open_value in Open. intuition discriminate.
  - congruence.
  - discriminate.
Qed.

Lemma prior_capture_can_only_disappear s command after generation :
  O.invariant s -> In generation (D.used_generations s) -> D.next s command = Some after ->
  In generation (D.used_generations after) /\
  (captured_at after generation = captured_at s generation \/ captured_at after generation = None).
Proof.
  intros Inv Known Step. pose proof (G.accepted_direct_step_projects_generation_observation _ _ _ Step)
    as [History [Allowed _]].
  split; [rewrite History; apply in_or_app; now right|].
  unfold captured_at. destruct (D.episode_at after generation) as [episode|] eqn:After; [left|now right].
  assert (NotBorn : ~ In generation (G.birth command)).
  { destruct command; cbn [G.birth In G.admitted_phase] in *; try tauto.
    intros [->|[]]. contradiction. }
  destruct (existing_episode_after_nonbirth_was_present _ _ _ _ _ Step NotBorn After) as [old Before].
  pose proof (E.live_episode_preserves_capture_and_attributes_retirement _ _ _ _ _ _ Inv Step Before After)
    as [Owner [View _]]. rewrite Before. cbn [option_map]. now rewrite Owner, View.
Qed.

Theorem accepted_run_cannot_retarget_capture s word after generation :
  O.invariant s -> In generation (D.used_generations s) -> D.run_checked s word = Some after ->
  captured_at after generation = captured_at s generation \/ captured_at after generation = None.
Proof.
  revert s. induction word as [|command rest IH]; intros s Inv Known Run; cbn [D.run_checked] in Run.
  - injection Run as <-. now left.
  - destruct (D.next s command) as [middle|] eqn:Step; [|discriminate]. cbn [D.then_check] in Run.
    destruct (prior_capture_can_only_disappear _ _ _ _ Inv Known Step) as [Still Prior].
    pose proof (O.accepted_step_preserves_exact_ownership _ _ _ Step Inv) as MiddleInv.
    destruct (IH _ MiddleInv Still Run); [|now right]. destruct Prior; [left|right]; congruence.
Qed.

Lemma installed_parent_keeps_exact_view s word after parent old future :
  O.invariant s -> D.run_checked s word = Some after ->
  D.episode_at s parent = Some old -> D.episode_at after parent = Some future -> D.view future = D.view old.
Proof.
  intros Inv Run Old Future. assert (Born : In parent (D.used_generations s))
    by (eapply O.generation_history; eassumption).
  destruct (accepted_run_cannot_retarget_capture _ _ _ _ Inv Born Run) as [Frame|Gone];
    unfold captured_at in *; rewrite ?Old, ?Future in *; cbn [option_map] in *; congruence.
Qed.

Fixpoint birth_rank (history : list nat) (id : nat) :=
  match history with
  | [] => 0
  | newest :: prior => if newest =? id then length prior else birth_rank prior id
  end.

Lemma prior_birth_has_smaller_rank history id : In id history -> birth_rank history id < length history.
Proof.
  induction history as [|head tail IH]; cbn [birth_rank length In]; [contradiction|].
  destruct (head =? id) eqn:Same; [lia|]. apply Nat.eqb_neq in Same.
  intros [<-|At]; [contradiction|]. specialize (IH At). lia.
Qed.

Lemma new_history_prefix_does_not_retime_old_birth prefix history id :
  ~ In id prefix -> birth_rank (prefix ++ history) id = birth_rank history id.
Proof.
  induction prefix as [|actor rest IH]; intros Absent; cbn [app birth_rank]; [reflexivity|].
  destruct (actor =? id) eqn:Same.
  - exfalso. apply Nat.eqb_eq in Same as ->. apply Absent. now left.
  - apply IH. intro Found. apply Absent. now right.
Qed.

Definition instance_rank s id := birth_rank (D.used_instances s) id.
Definition parents_are_older s :=
  forall child row parent episode,
    D.get (D.instances s) child = Some row -> D.parent_generation row = Some parent ->
    D.episode_at s parent = Some episode -> instance_rank s (D.owner_instance episode) < instance_rank s child.

Lemma preserved_instance_rank s command after id :
  D.next s command = Some after -> In id (D.used_instances s) -> instance_rank after id = instance_rank s id.
Proof.
  intros Step Known.
  pose proof (O.accepted_step_projects_immutable_instance_metadata _ _ _ Step) as (History & Fresh & _).
  unfold instance_rank. rewrite History. apply new_history_prefix_does_not_retime_old_birth.
  intro Born. exact (Fresh _ Born Known).
Qed.

Theorem accepted_step_parents_are_older s command after :
  O.invariant s -> DirectChildAncestry.ChildAncestry.live_parent_links s -> parents_are_older s ->
  D.next s command = Some after -> parents_are_older after.
Proof.
  intros Inv ParentLinks Ranked Step child row parent episode Located Parent Found.
  pose proof (O.accepted_step_projects_immutable_instance_metadata _ _ _ Step) as (History & Fresh & Metadata).
  assert (Identity : O.updated_instance_metadata s command child = Some (O.immutable_instance row)).
  { rewrite <- Metadata. unfold O.instance_metadata. now rewrite Located. }
  assert (Prior : O.instance_metadata s child = Some (O.immutable_instance row) ->
    instance_rank after (D.owner_instance episode) < instance_rank after child).
  { unfold O.instance_metadata. destruct (D.get (D.instances s) child) as [before|] eqn:Old; [|discriminate].
    cbn [option_map]. unfold O.immutable_instance. intros [= _ SamePlacement].
    assert (PriorParent : D.parent_generation before = Some parent) by (unfold D.parent_generation in *; now rewrite SamePlacement).
    destruct (ParentLinks _ _ _ Old PriorParent) as [old ParentBefore].
    destruct (E.live_episode_preserves_capture_and_attributes_retirement _ _ _ _ _ _ Inv Step ParentBefore Found)
      as (SameOwner & _).
    destruct (O.episode_has_exact_pointer _ _ _ Inv ParentBefore) as [old_owner [OwnerLookup _]].
    assert (OwnerKnown : In (D.owner_instance old) (D.used_instances s)) by (eapply O.instance_history; eassumption).
    assert (ChildKnown : In child (D.used_instances s)) by (eapply O.instance_history; eassumption).
    rewrite <- SameOwner, (preserved_instance_rank _ _ _ _ Step OwnerKnown),
      (preserved_instance_rank _ _ _ _ Step ChildKnown).
    exact (Ranked child before parent old Old PriorParent ParentBefore). }
  destruct command; cbn [O.updated_instance_metadata] in Identity; try (now apply Prior).
  - destruct (instance =? child); [|now apply Prior].
    unfold O.immutable_instance in Identity. injection Identity as _ Placement.
    unfold D.parent_generation in Parent. now rewrite <- Placement in Parent.
  - destruct (instance =? child) eqn:New; [|now apply Prior].
    apply Nat.eqb_eq in New as ->. unfold O.immutable_instance in Identity. injection Identity as _ Placement.
    unfold D.parent_generation in Parent. rewrite <- Placement in Parent. injection Parent as <-.
    destruct (DirectSpawnBudget.SpawnBudget.accepted_spawn_uses_declared_edge _ _ _ _ _ _ Step)
      as (old & old_row & _ & _ & At & OldOwner & _).
    destruct (E.live_episode_preserves_capture_and_attributes_retirement _ _ _ _ _ _ Inv Step At Found)
      as (SameOwner & _).
    assert (OwnerKnown : In (D.owner_instance old) (D.used_instances s)) by (eapply O.instance_history; eassumption).
    rewrite <- SameOwner, (preserved_instance_rank _ _ _ _ Step OwnerKnown).
    unfold instance_rank at 2. rewrite History. cbn [O.owner_birth app birth_rank]. rewrite Nat.eqb_refl.
    now apply prior_birth_has_smaller_rank.
  - destruct (instance =? child); [discriminate|now apply Prior].
Qed.

Theorem reachable_parents_are_older word after : D.run_checked D.initial word = Some after -> parents_are_older after.
Proof.
  assert (Preserved : forall s, O.invariant s -> DirectChildAncestry.ChildAncestry.live_parent_links s ->
    parents_are_older s -> D.run_checked s word = Some after -> parents_are_older after).
  { induction word as [|command tail IH]; intros s Inv Parents Ranked Run; cbn [D.run_checked] in Run.
    - injection Run as <-. exact Ranked.
    - destruct (D.next s command) as [middle|] eqn:Step; [|discriminate]. cbn [D.then_check] in Run.
      eapply IH; [| | |exact Run].
      + eapply O.accepted_step_preserves_exact_ownership; eassumption.
      + eapply DirectChildAncestry.ChildAncestry.accepted_step_keeps_child_parent_live; eassumption.
      + eapply accepted_step_parents_are_older; eassumption. }
  intro Run. eapply Preserved; [| | |exact Run].
  - exact (O.accepted_run_has_exact_ownership [] D.initial eq_refl).
  - intros id row parent Found. discriminate.
  - intros child row parent episode Found. discriminate.
Qed.

Record LexicalFrame := frame {
  generation_id : nat;
  instance_id : nat;
  location : D.InstancePlacement
}.
Inductive lexical_chain (s : D.State) : option nat -> list LexicalFrame -> Prop :=
| chain_empty : lexical_chain s None []
| chain_more generation episode row tail :
    D.episode_at s generation = Some episode ->
    D.instance_of s episode = Some row ->
    lexical_chain s (D.parent_generation row) tail ->
    lexical_chain s (Some generation) (frame generation (D.owner_instance episode) (D.placement row) :: tail).

Lemma lexical_chain_owners_remain_in_current_instances s parent chain :
  lexical_chain s parent chain -> incl (map instance_id chain) (map fst (D.instances s)).
Proof.
  intro Chain. induction Chain as [|g e x tail Episode Owner Chain IH]; cbn [map fst instance_id]; [now intros i []|].
  intros i [<-|Below].
  - unfold D.instance_of in Owner. apply D.get_recorded in Owner.
    exact (in_map fst _ (D.owner_instance e, x) Owner).
  - now apply IH.
Qed.

Theorem ranked_live_parent_links_yield_a_finite_distinct_chain s :
  O.invariant s -> DirectChildAncestry.ChildAncestry.live_parent_links s -> parents_are_older s ->
  forall g e, D.episode_at s g = Some e ->
  exists chain, lexical_chain s (Some g) chain /\ NoDup (map instance_id chain) /\
    Forall (fun row => instance_rank s (instance_id row) <= instance_rank s (D.owner_instance e)) chain.
Proof.
  intros Inv Links Older.
  assert (Build : forall rank g e, D.episode_at s g = Some e -> instance_rank s (D.owner_instance e) = rank ->
    exists chain, lexical_chain s (Some g) chain /\ NoDup (map instance_id chain) /\
      Forall (fun row => instance_rank s (instance_id row) <= instance_rank s (D.owner_instance e)) chain).
  { intro rank. induction rank as [rank Next] using lt_wf_ind.
    intros g e At Rank.
    destruct (O.episode_has_exact_pointer _ _ _ Inv At) as [row [Owner _]].
    destruct (D.parent_generation row) as [ancestor|] eqn:Parent.
    - destruct (Links _ _ _ Owner Parent) as [prior Prior].
      pose proof (Older _ _ _ _ Owner Parent Prior) as Lower.
      rewrite Rank in Lower.
      destruct (Next _ Lower _ _ Prior eq_refl) as (tail & Chain & Unique & Upper).
      exists (frame g (D.owner_instance e) (D.placement row) :: tail). repeat split.
      + eapply chain_more; [exact At|exact Owner|now rewrite Parent].
      + cbn [map instance_id]. constructor; [|exact Unique].
        intro Repeat. apply in_map_iff in Repeat as (member & IsOwner & AtTail).
        rewrite Forall_forall in Upper. specialize (Upper member AtTail). rewrite IsOwner in Upper. lia.
      + constructor; [cbn [instance_id]; lia|].
        rewrite Forall_forall in Upper |- *. intros member AtTail. specialize (Upper member AtTail). lia.
    - exists [frame g (D.owner_instance e) (D.placement row)]. repeat split.
      + eapply chain_more; [exact At|exact Owner|rewrite Parent; constructor].
      + constructor; [cbn [In]; tauto|constructor].
      + constructor; [reflexivity|constructor]. }
  intros g e At. exact (Build _ _ _ At eq_refl).
Qed.

Theorem reachable_parent_has_chain_within_actual_fuel word s g episode :
  D.run_checked D.initial word = Some s -> D.episode_at s g = Some episode ->
  exists chain, lexical_chain s (Some g) chain /\ NoDup (map instance_id chain) /\
    length chain <= length (D.instances s).
Proof.
  intros Run At.
  pose proof (O.accepted_run_has_exact_ownership _ _ Run) as Inv.
  pose proof (DirectChildAncestry.ChildAncestry.reachable_child_has_its_parent_episode _ _ Run) as Parents.
  pose proof (reachable_parents_are_older _ _ Run) as Older.
  destruct (ranked_live_parent_links_yield_a_finite_distinct_chain _ Inv Parents Older _ _ At)
    as (chain & Exact & Distinct & _).
  exists chain. repeat split; try assumption.
  pose proof (NoDup_incl_length Distinct (lexical_chain_owners_remain_in_current_instances _ _ _ Exact)) as Bound.
  now rewrite !length_map in Bound.
Qed.

Definition first_private_on_chain s name chain :=
  option_map generation_id (find (fun frame =>
    match D.episode_at s (generation_id frame) with Some episode => D.private_here s episode name | None => false end) chain).

Theorem nearest_private_at_sufficient_fuel_matches_ordered_chain s parent chain name fuel :
  lexical_chain s parent chain -> length chain <= fuel ->
  D.nearest_private s fuel parent name = first_private_on_chain s name chain.
Proof.
  intro Chain. revert fuel. induction Chain as [|g e row tail At Owner Next IH]; intros fuel Depth.
  - now destruct fuel.
  - destruct fuel; [cbn [length] in Depth; lia|].
    cbn [D.nearest_private]. rewrite At. cbn [D.then_check]. unfold first_private_on_chain.
    cbn [find generation_id]. rewrite At.
    destruct (D.private_here s e name); [reflexivity|].
    unfold D.episode_parent. rewrite Owner. cbn [D.then_check]. apply IH. cbn [length] in Depth. lia.
Qed.

Lemma same_generation_keeps_exact_owner s word after g old future :
  O.invariant s -> D.run_checked s word = Some after ->
  D.episode_at s g = Some old -> D.episode_at after g = Some future -> D.owner_instance old = D.owner_instance future.
Proof.
  intros Inv Run Before After.
  assert (Known : In g (D.used_generations s)) by (eapply O.generation_history; eassumption).
  destruct (accepted_run_cannot_retarget_capture _ _ _ _ Inv Known Run) as [Stable|Gone];
    unfold captured_at in *; rewrite ?Before, ?After in *; cbn [option_map] in *; congruence.
Qed.

Theorem fixed_parent_retains_exact_lexical_chain
    history s word after parent chain :
  D.run_checked D.initial history = Some s -> D.run_checked s word = Some after ->
  lexical_chain s parent chain ->
  (forall g, parent = Some g -> exists episode, D.episode_at after g = Some episode) ->
  lexical_chain after parent chain.
Proof.
  intros History Run Chain ParentSurvives.
  pose proof (O.accepted_run_has_exact_ownership _ _ History) as Inv.
  pose proof (O.accepted_run_append _ _ _ _ _ History Run) as Total.
  pose proof (O.accepted_run_has_exact_ownership _ _ Total) as InvAfter.
  pose proof (DirectChildAncestry.ChildAncestry.reachable_child_has_its_parent_episode _ _ Total) as ParentLinks.
  induction Chain as [|g old row tail Before Owner Chain IH]; [constructor|].
  destruct (ParentSurvives g eq_refl) as [future After].
  pose proof (same_generation_keeps_exact_owner _ _ _ _ _ _ Inv Run Before After) as SameOwner.
  destruct (O.episode_has_exact_pointer _ _ _ InvAfter After) as (future_row & FutureLookup & _).
  unfold D.instance_of in Owner, FutureLookup. rewrite <- SameOwner in FutureLookup.
  destruct (DirectAttemptFrames.DemandFrame.extant_instance_keeps_component_and_placement _ _ _ _ _ _ Inv Run Owner FutureLookup)
    as [_ SamePlacement].
  assert (SameParent : D.parent_generation future_row = D.parent_generation row)
    by (unfold D.parent_generation; now rewrite SamePlacement).
  assert (Tail : lexical_chain after (D.parent_generation row) tail).
  { apply IH. intros parent Parent. eapply ParentLinks; [exact FutureLookup|now rewrite SameParent]. }
  rewrite SameOwner, <- SamePlacement.
  eapply chain_more with (episode := future) (row := future_row).
  - exact After.
  - unfold D.instance_of. now rewrite <- SameOwner.
  - now rewrite SameParent.
Qed.

Theorem fixed_parent_has_same_chain_at_actual_fuel
    history s word after parent old future :
  D.run_checked D.initial history = Some s -> D.run_checked s word = Some after ->
  D.episode_at s parent = Some old -> D.episode_at after parent = Some future ->
  exists chain,
    lexical_chain s (Some parent) chain /\ lexical_chain after (Some parent) chain /\
    length chain <= length (D.instances s) /\ length chain <= length (D.instances after) /\
    forall name,
      D.nearest_private s (length (D.instances s)) (Some parent) name = first_private_on_chain s name chain /\
      D.nearest_private after (length (D.instances after)) (Some parent) name = first_private_on_chain after name chain.
Proof.
  intros History Run Before After.
  destruct (reachable_parent_has_chain_within_actual_fuel _ _ _ _ History Before) as (chain & Exact & Unique & Depth).
  assert (StillExact : lexical_chain after (Some parent) chain).
  { eapply fixed_parent_retains_exact_lexical_chain; [exact History|exact Run|exact Exact|].
    intros g [= <-]. now exists future. }
  pose proof (NoDup_incl_length Unique (lexical_chain_owners_remain_in_current_instances _ _ _ StillExact)) as Bound.
  rewrite !length_map in Bound. exists chain. repeat split; try assumption;
    apply nearest_private_at_sufficient_fuel_matches_ordered_chain; assumption.
Qed.

Definition placement_segment (place : D.InstancePlacement) :=
  match place with D.AtRoot slot => D.RootSlot slot | D.AtSpawn _ slot => D.SpawnSlot slot end.
Definition path_segments chain := map (fun frame => placement_segment (location frame)) chain.

Lemma scope_path_matches_ancestor_chain s parent chain :
  lexical_chain s parent chain -> forall row fuel, D.parent_generation row = parent -> S (length chain) <= fuel ->
  D.scope_path s fuel (D.placement row) = Some (placement_segment (D.placement row) :: path_segments chain).
Proof.
  intro Chain. induction Chain as [|g old owner tail At Owner Tail IH]; intros row fuel Parent Depth;
    destruct fuel; try lia.
  - unfold D.parent_generation in Parent. destruct (D.placement row); [reflexivity|discriminate].
  - unfold D.parent_generation in Parent. destruct (D.placement row) as [slot|captured slot]; [discriminate|].
    injection Parent as ->. cbn [D.scope_path placement_segment]. rewrite At. cbn [D.then_check].
    rewrite Owner. cbn [D.then_check]. rewrite IH; [reflexivity|reflexivity|cbn [length] in Depth; lia].
Qed.

Theorem generation_location_matches_ordered_lexical_path s g chain :
  lexical_chain s (Some g) chain -> length chain <= S (length (D.instances s)) ->
  D.generation_location s g = Some (path_segments chain).
Proof.
  intros Chain Depth. inversion Chain as [|gen ep row tail At Owner Tail]; subst.
  unfold D.generation_location, D.scoped_location. rewrite At. cbn [D.then_check]. rewrite Owner.
  cbn [D.then_check path_segments]. apply scope_path_matches_ancestor_chain with (parent := D.parent_generation row);
    [exact Tail|reflexivity|exact Depth].
Qed.

Theorem fixed_parent_scope_is_unchanged history s word after parent old future :
  D.run_checked D.initial history = Some s -> D.run_checked s word = Some after ->
  D.episode_at s parent = Some old -> D.episode_at after parent = Some future ->
  exists path, D.generation_location s parent = Some path /\ D.generation_location after parent = Some path.
Proof.
  intros History Run Before After.
  destruct (fixed_parent_has_same_chain_at_actual_fuel _ _ _ _ _ _ _ History Run Before After)
    as (chain & Prior & Later & OldBound & NewBound & _).
  exists (path_segments chain). split; apply generation_location_matches_ordered_lexical_path; try assumption; lia.
Qed.

End LexicalAncestry.
Print Assumptions LexicalAncestry.reachable_parents_are_older.
Print Assumptions LexicalAncestry.reachable_parent_has_chain_within_actual_fuel.
Print Assumptions LexicalAncestry.nearest_private_at_sufficient_fuel_matches_ordered_chain.
Print Assumptions LexicalAncestry.fixed_parent_has_same_chain_at_actual_fuel.
Print Assumptions LexicalAncestry.fixed_parent_scope_is_unchanged.
