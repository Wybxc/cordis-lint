(** The actual child starts at a rank are funded by accepted Spawn receipts
    at the same target rank. Each physical Spawn receipt gives one startup
    credit in the checked word. *)
From Stdlib Require Import List Bool PeanoNat Lia.
Require DirectLifecycle DirectOwnership DirectAttemptFrames
  DirectSpawnBudget DirectChildBeginBudget RankedRootBudget RankedRootCatalogBudget
  DirectRetirementTopology DirectBeginTallies RankedSpawnAllocation.
Import ListNotations.
Import DirectSpawnBudget.SpawnBudget RankedRootBudget.RootBudget.

Module ChildLevelBudget.
Module D := DirectLifecycle.DirectReplay.
Module O := DirectOwnership.Ownership.
Module B := DirectChildBeginBudget.ChildBeginBudget.

Record ChildReceipt := spawned_child {
  child_instance : nat;
  child_component : nat;
  child_parent : nat;
  child_slot : nat
}.

Definition child_begin_at := DirectBeginTallies.BeginTallies.child_begin_at.

Definition is_spawn_at (rank : nat -> nat) limit command :=
  match command with D.Spawn _ _ component _ => rank component =? limit | _ => false end.
Definition child_spawn_at rank limit (_ : D.State) command (_ : D.State) := is_spawn_at rank limit command.

Definition recorded_spawn command :=
  match command with
  | D.Spawn parent instance component slot => [spawned_child instance component parent slot]
  | _ => []
  end.
Definition spawn_roster word := flat_map recorded_spawn word.
Definition spawned_at_rank (rank : nat -> nat) limit word :=
  filter (fun receipt => rank (child_component receipt) =? limit) (spawn_roster word).

Lemma child_roster_size_is_exact_spawn_count rank limit word last :
  D.run_checked D.initial word = Some last ->
  length (spawned_at_rank rank limit word) = count_steps (child_spawn_at rank limit) D.initial word.
Proof.
  intro Run. unfold child_spawn_at. rewrite (label_cost_matches_filter _ _ _ _ Run).
  unfold spawned_at_rank, spawn_roster. clear Run last.
  induction word as [|command rest IH]; [reflexivity|].
  destruct command; cbn [flat_map recorded_spawn filter is_spawn_at child_component];
    try exact IH.
  cbn [app filter child_component]. destruct (rank component =? limit); cbn [length]; lia.
Qed.

Lemma child_receipt_metadata_has_prior_or_spawn s command after id component parent slot :
  D.next s command = Some after -> O.instance_metadata after id = Some (component, D.AtSpawn parent slot) ->
  O.instance_metadata s id = Some (component, D.AtSpawn parent slot) \/ command = D.Spawn parent id component slot.
Proof.
  intros Step At.
  pose proof (O.accepted_step_projects_immutable_instance_metadata _ _ _ Step) as (_ & _ & Inspect).
  rewrite Inspect in At. destruct command; cbn [O.updated_instance_metadata] in At; try (left; exact At).
  all: match type of At with
       | (if ?actor =? ?requested then _ else _) = _ =>
           destruct (actor =? requested) eqn:Actor; [|now left]
       end.
  all: try discriminate.
  right. apply Nat.eqb_eq in Actor as ->. congruence.
Qed.

Lemma recorded_child_metadata_comes_from_prior_or_spawn s word after id component parent slot :
  D.run_checked s word = Some after -> O.instance_metadata after id = Some (component, D.AtSpawn parent slot) ->
  O.instance_metadata s id = Some (component, D.AtSpawn parent slot) \/ In (D.Spawn parent id component slot) word.
Proof.
  revert s. induction word as [|command rest IH]; intros s Run At; cbn [D.run_checked] in Run.
  - now injection Run as <-; left.
  - destruct (D.next s command) as [next|] eqn:Step; [|discriminate]. cbn [D.then_check] in Run.
    destruct (IH _ Run At) as [Prior|Tail]; [|now right; right].
    destruct (child_receipt_metadata_has_prior_or_spawn _ _ _ _ _ _ _ Step Prior) as [Earlier|Head].
    + now left.
    + right. now left.
Qed.

Theorem reachable_child_is_in_exact_spawn_roster word s id row parent slot :
  D.run_checked D.initial word = Some s -> D.get (D.instances s) id = Some row ->
  D.placement row = D.AtSpawn parent slot -> In (spawned_child id (D.component row) parent slot) (spawn_roster word).
Proof.
  intros Run At Child.
  assert (Metadata : O.instance_metadata s id = Some (D.component row, D.AtSpawn parent slot)).
  { unfold O.instance_metadata, O.immutable_instance. rewrite At. cbn [option_map]. now rewrite Child. }
  destruct (recorded_child_metadata_comes_from_prior_or_spawn _ _ _ _ _ _ _ Run Metadata) as [Impossible|Spawned];
    [discriminate|].
  unfold spawn_roster. apply in_flat_map. exists (D.Spawn parent id (D.component row) slot).
  split; [exact Spawned|cbn [recorded_spawn]; now left].
Qed.

Lemma spawn_receipt_is_an_actual_command word receipt :
  In receipt (spawn_roster word) -> In (D.Spawn (child_parent receipt) (child_instance receipt)
    (child_component receipt) (child_slot receipt)) word.
Proof.
  unfold spawn_roster. intros At. apply in_flat_map in At as (command & InWord & Record).
  destruct command; cbn [recorded_spawn In] in Record; try contradiction.
  now destruct Record as [<-|[]].
Qed.

Definition roster_begins roster word := sum_by (fun receipt => root_begins (child_instance receipt) word) roster.

Lemma sum_has_members_weight {T : Type} (weight : T -> nat) rows row :
  In row rows -> weight row <= sum_by weight rows.
Proof.
  induction rows as [|entry rest IH]; [contradiction|].
  cbn [In sum_by]. intros [<-|Other]; [lia|specialize (IH Other); lia].
Qed.

Lemma roster_counts_split_command roster command rest :
  roster_begins roster (command :: rest) =
  sum_by (fun receipt => indicator (own_begin (child_instance receipt) command)) roster + roster_begins roster rest.
Proof.
  unfold roster_begins. rewrite <- sum_by_add. apply RankedRootCatalogBudget.CatalogBudget.sum_by_extensional.
  intro receipt. unfold root_begins. cbn [filter]. now destruct (own_begin (child_instance receipt) command).
Qed.

Lemma actual_child_begin_has_recorded_spawn_charge rank level history s command after suffix roster :
  D.run_checked D.initial history = Some s ->
  incl (spawned_at_rank rank level (history ++ command :: suffix)) roster ->
  indicator (child_begin_at rank level s command after) <=
    sum_by (fun receipt => indicator (own_begin (child_instance receipt) command)) roster.
Proof.
  intros History Covers.
  destruct (child_begin_at rank level s command after) eqn:Begin; [|apply Nat.le_0_l].
  destruct command; cbn [child_begin_at DirectBeginTallies.BeginTallies.child_begin_at] in Begin; try discriminate.
  destruct (D.get (D.instances s) instance) as [row|] eqn:Owner; [|discriminate].
  destruct (D.placement row) as [slot|parent slot] eqn:Place; [discriminate|].
  assert (Listed : In (spawned_child instance (D.component row) parent slot) roster).
  { apply Covers. unfold spawned_at_rank. apply filter_In. split; [|exact Begin].
    unfold spawn_roster. rewrite flat_map_app. apply in_or_app. left.
    exact (reachable_child_is_in_exact_spawn_roster history s instance row parent slot History Owner Place). }
  pose proof (sum_has_members_weight (fun child => indicator (own_begin (child_instance child)
    (D.Begin instance generation captured))) roster _ Listed) as Charge.
  cbn [child_instance own_begin] in Charge. now rewrite Nat.eqb_refl in Charge.
Qed.

Theorem accepted_child_begins_are_covered_by_spawn_roster rank level roster prefix s word last :
  D.run_checked D.initial prefix = Some s -> D.run_checked s word = Some last ->
  incl (spawned_at_rank rank level (prefix ++ word)) roster ->
  count_steps (child_begin_at rank level) s word <= roster_begins roster word.
Proof.
  revert prefix s. induction word as [|command rest IH]; intros prefix s History Run Includes.
  - cbn [count_steps]. apply Nat.le_0_l.
  - cbn [D.run_checked] in Run. destruct (D.next s command) as [next|] eqn:Step; [|discriminate].
    cbn [D.then_check] in Run.
    assert (Single : D.run_checked s [command] = Some next) by (cbn [D.run_checked]; now rewrite Step).
    pose proof (O.accepted_run_append _ _ _ _ _ History Single) as Prefix.
    assert (FutureIncludes : incl (spawned_at_rank rank level ((prefix ++ [command]) ++ rest)) roster).
    { rewrite <- app_assoc. exact Includes. }
    pose proof (IH _ _ Prefix Run FutureIncludes) as Tail.
    pose proof (actual_child_begin_has_recorded_spawn_charge rank level prefix s command next rest roster History Includes) as Head.
    cbn [count_steps]. rewrite Step, roster_counts_split_command. now apply Nat.add_le_mono.
Qed.

Corollary empty_ranked_child_spawn_roster_has_no_begins rank level word after :
  D.run_checked D.initial word = Some after -> spawned_at_rank rank level word = [] ->
  count_steps (child_begin_at rank level) D.initial word = 0.
Proof.
  intros Run Empty.
  pose proof (accepted_child_begins_are_covered_by_spawn_roster rank level [] [] _ word after eq_refl Run) as Bound.
  assert (Covers : incl (spawned_at_rank rank level ([] ++ word)) []) by (cbn [app]; rewrite Empty; apply incl_refl).
  specialize (Bound Covers). cbn [roster_begins sum_by] in Bound. lia.
Qed.

Lemma child_begin_count_is_length_of_captures id word :
  root_begins id word = length (B.captures_of id word).
Proof.
  unfold root_begins, B.captures_of. induction word as [|command tail IH]; [reflexivity|].
  destruct command; cbn [filter own_begin flat_map B.capture_of]; try exact IH.
  destruct (instance =? id); cbn [app length]; now rewrite IH.
Qed.

Lemma no_matching_begin_means_no_captures id word :
  Forall (fun command => own_begin id command = false) word -> B.captures_of id word = [].
Proof.
  intro Clear. induction Clear as [|command rest NotBegin _ IH]; [reflexivity|].
  unfold B.captures_of in *. cbn [flat_map]. rewrite IH.
  destruct command; cbn [B.capture_of own_begin] in *; try reflexivity. now rewrite NotBegin.
Qed.

Lemma accepted_suffix_cannot_spawn_an_ever_used_instance s word last parent child component slot :
  D.run_checked s word = Some last -> In child (D.used_instances s) ->
  ~ In (D.Spawn parent child component slot) word.
Proof.
  revert s. induction word as [|command rest IH]; intros s Run Prior Present; [contradiction|].
  cbn [D.run_checked In] in *. destruct (D.next s command) as [middle|] eqn:Step; [|discriminate].
  cbn [D.then_check] in Run.
  pose proof (O.accepted_step_projects_immutable_instance_metadata _ _ _ Step) as (History & Fresh & _).
  destruct Present as [Head|Tail].
  - subst command. exact (Fresh child ltac:(now left) Prior).
  - apply (IH _ Run); [rewrite History; apply in_or_app; now right|exact Tail].
Qed.

Lemma allocated_spawn_still_identifies_same_child_at_later_lookup
    prefix before parent child component slot row :
  D.run_checked D.initial prefix = Some before -> In (D.Spawn parent child component slot) prefix ->
  D.get (D.instances before) child = Some row ->
  D.component row = component /\ D.placement row = D.AtSpawn parent slot.
Proof.
  intros Run Spawn Row.
  destruct (accepted_in_word_splits _ _ _ _ Run Spawn) as (earlier & first & spawned & tail & _ & Prefix & Step & Suffix).
  pose proof (D.spawn_retains_scope_slot _ _ _ _ _ _ Step) as Allocated.
  assert (One : D.run_checked first [D.Spawn parent child component slot] = Some spawned)
    by (cbn [D.run_checked]; now rewrite Step).
  pose proof (O.accepted_run_append _ _ _ _ _ Prefix One) as BornReachable.
  pose proof (O.accepted_run_has_exact_ownership _ _ BornReachable) as BornInv.
  exact (DirectAttemptFrames.DemandFrame.extant_instance_keeps_component_and_placement _ _ _ _ _ _
    BornInv Suffix Allocated Row).
Qed.

Definition requirement_cap (catalog : D.Map D.Declaration) :=
  fold_right (fun row n => max (length (D.requirements (snd row))) n) 0 catalog.
Lemma requirement_count_in_exact_catalog_is_capped catalog component declaration :
  D.get catalog component = Some declaration -> length (D.requirements declaration) <= requirement_cap catalog.
Proof.
  intro Located. apply D.get_recorded in Located. unfold requirement_cap.
  induction catalog as [|[c decl] rest IH]; cbn [In fold_right snd] in *; [contradiction|].
  destruct Located as [Same|Later].
  - inversion Same; subst. apply Nat.le_max_l.
  - apply Nat.le_trans with (m := fold_right (fun row n => max (length (D.requirements (snd row))) n) 0 rest);
      [now apply IH|apply Nat.le_max_r].
Qed.

Theorem each_spawn_receipt_funds_at_most_one_begin word last receipt :
  D.run_checked D.initial word = Some last ->
  In receipt (spawn_roster word) -> root_begins (child_instance receipt) word <= 1.
Proof.
  intros Accepted Recorded.
  destruct receipt as [id component parent slot]. cbn [child_instance].
  apply spawn_receipt_is_an_actual_command in Recorded. cbn [child_parent child_instance child_component child_slot] in Recorded.
  destruct (first_matching_begin id word) as [Empty|(prefix & generation & view & suffix & Shape & NoEarlier)]; [lia|].
  rewrite Shape in Accepted, Recorded.
  destruct (accepted_prefix_splits _ _ _ _ Accepted) as (before & Before & FromBefore).
  pose proof FromBefore as FullSuffix. cbn [D.run_checked] in FromBefore.
  destruct (D.next before (D.Begin id generation view)) as [started|] eqn:Begin; [|discriminate].
  pose proof (D.accepted_begin _ _ _ _ _ Begin) as (row & _ & At & _).
  pose proof (O.accepted_run_has_exact_ownership _ _ Before) as Inv.
  pose proof (O.instance_history _ Inv _ _ At) as Used.
  apply in_app_or in Recorded as [Earlier|Impossible].
  2:{ exfalso. exact (accepted_suffix_cannot_spawn_an_ever_used_instance _ _ _ _ _ _ _ FullSuffix Used Impossible). }
  destruct (allocated_spawn_still_identifies_same_child_at_later_lookup _ _ _ _ _ _ _ Before Earlier At)
    as [_ Place].
  assert (Parent : D.parent_generation row = Some parent) by (unfold D.parent_generation; now rewrite Place).
  rewrite child_begin_count_is_length_of_captures.
  eapply (DirectRetirementTopology.RetirementTopology.ordinary_physical_child_starts_at_most_once
    word last prefix generation view suffix before started id row parent);
    [now rewrite Shape|exact Shape|now apply no_matching_begin_means_no_captures|
     exact Before|exact Begin|exact At|exact Parent].
Qed.

Corollary each_spawn_receipt_funds_begins_with_final_catalog_cap word last max_requirements receipt :
  D.run_checked D.initial word = Some last ->
  (forall component declaration, D.get (D.declarations last) component = Some declaration ->
    length (D.requirements declaration) <= max_requirements) ->
  In receipt (spawn_roster word) -> root_begins (child_instance receipt) word <= S max_requirements.
Proof.
  intros Run _ Recorded.
  pose proof (each_spawn_receipt_funds_at_most_one_begin _ _ _ Run Recorded). lia.
Qed.

Lemma constant_roster_credits {T : Type} (items : list T) credit :
  sum_by (fun _ => credit) items = length items * credit.
Proof. induction items; cbn [sum_by length Nat.mul]; congruence. Qed.

Theorem accepted_prefix_child_starts_at_rank_at_most_spawns rank level word last :
  D.run_checked D.initial word = Some last ->
  count_steps (child_begin_at rank level) D.initial word <=
    count_steps (child_spawn_at rank level) D.initial word.
Proof.
  intro Run.
  assert (Recognized : incl (spawned_at_rank rank level ([] ++ word)) (spawned_at_rank rank level word))
    by (cbn [app]; apply incl_refl).
  pose proof (accepted_child_begins_are_covered_by_spawn_roster rank level _ [] _ word last eq_refl Run Recognized) as Count.
  eapply Nat.le_trans; [exact Count|].
  assert (Credits : sum_by (fun _ : ChildReceipt => 1) (spawned_at_rank rank level word) =
    count_steps (child_spawn_at rank level) D.initial word).
  { rewrite constant_roster_credits, Nat.mul_1_r.
    exact (child_roster_size_is_exact_spawn_count _ _ _ _ Run). }
  rewrite <- Credits. unfold roster_begins.
  apply sum_by_le. intros receipt Member. unfold spawned_at_rank in Member. apply filter_In in Member as [Recorded _].
  exact (each_spawn_receipt_funds_at_most_one_begin _ _ _ Run Recorded).
Qed.

Corollary accepted_prefix_child_starts_at_rank_funded_by_ranked_spawns rank level word last max_requirements :
  D.run_checked D.initial word = Some last ->
  (forall component declaration, D.get (D.declarations last) component = Some declaration ->
    length (D.requirements declaration) <= max_requirements) ->
  count_steps (child_begin_at rank level) D.initial word <=
    S max_requirements * count_steps (child_spawn_at rank level) D.initial word.
Proof.
  intros Run _.
  pose proof (accepted_prefix_child_starts_at_rank_at_most_spawns rank level word last Run). nia.
Qed.

Corollary accepted_final_child_starts_at_rank_use_the_actual_catalog rank level word last :
  D.run_checked D.initial word = Some last ->
  count_steps (child_begin_at rank level) D.initial word <=
    S (requirement_cap (D.declarations last)) * count_steps (child_spawn_at rank level) D.initial word.
Proof.
  intro Run. eapply accepted_prefix_child_starts_at_rank_funded_by_ranked_spawns; [exact Run|].
  apply requirement_count_in_exact_catalog_is_capped.
Qed.

Lemma spawn_label_count_is_exact_shared_ranked_spawn_tally rank level s word after :
  D.run_checked s word = Some after ->
  count_steps (child_spawn_at rank level) s word =
  sum_by (RankedSpawnAllocation.SpawnRankAllocation.spawn_at_rank rank level) word.
Proof.
  revert s. induction word as [|command tail IH]; intros s Run; [reflexivity|].
  cbn [D.run_checked count_steps sum_by] in *. destruct (D.next s command) as [middle|]; [|discriminate].
  cbn [D.then_check] in Run. rewrite (IH _ Run). f_equal. destruct command; reflexivity.
Qed.

Theorem accepted_prefix_children_at_rank_at_most_spawn_tally rank level word last :
  D.run_checked D.initial word = Some last ->
  count_steps (DirectBeginTallies.BeginTallies.child_begin_at rank level) D.initial word <=
    sum_by (RankedSpawnAllocation.SpawnRankAllocation.spawn_at_rank rank level) word.
Proof.
  intro Run.
  rewrite <- (spawn_label_count_is_exact_shared_ranked_spawn_tally _ _ _ _ _ Run).
  exact (accepted_prefix_child_starts_at_rank_at_most_spawns _ _ _ _ Run).
Qed.

Theorem accepted_prefix_children_at_rank_within_spawn_budget rank level word last max_requirements :
  D.run_checked D.initial word = Some last ->
  (forall component declaration, D.get (D.declarations last) component = Some declaration ->
    length (D.requirements declaration) <= max_requirements) ->
  count_steps (DirectBeginTallies.BeginTallies.child_begin_at rank level) D.initial word <=
    S max_requirements * sum_by (RankedSpawnAllocation.SpawnRankAllocation.spawn_at_rank rank level) word.
Proof.
  intros Run Included.
  rewrite <- (spawn_label_count_is_exact_shared_ranked_spawn_tally _ _ _ _ _ Run).
  exact (accepted_prefix_child_starts_at_rank_funded_by_ranked_spawns _ _ _ _ _ Run Included).
Qed.

End ChildLevelBudget.
Print Assumptions ChildLevelBudget.child_roster_size_is_exact_spawn_count.
Print Assumptions ChildLevelBudget.empty_ranked_child_spawn_roster_has_no_begins.
Print Assumptions ChildLevelBudget.each_spawn_receipt_funds_begins_with_final_catalog_cap.
Print Assumptions ChildLevelBudget.accepted_prefix_child_starts_at_rank_funded_by_ranked_spawns.
Print Assumptions ChildLevelBudget.accepted_final_child_starts_at_rank_use_the_actual_catalog.
Print Assumptions ChildLevelBudget.accepted_prefix_children_at_rank_within_spawn_budget.
Print Assumptions ChildLevelBudget.each_spawn_receipt_funds_at_most_one_begin.
Print Assumptions ChildLevelBudget.accepted_prefix_child_starts_at_rank_at_most_spawns.
Print Assumptions ChildLevelBudget.accepted_prefix_children_at_rank_at_most_spawn_tally.
