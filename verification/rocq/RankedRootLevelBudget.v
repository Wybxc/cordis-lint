(** An arbitrary accepted prefix has a root-start budget at every rank.
    Count physical Begin steps by the actual pre-step instance placement. *)
From Stdlib Require Import List Bool PeanoNat Lia.
Require DirectLifecycle DirectOwnership DirectTableDomain RankedRootViews
  DirectSpawnBudget RankedRootBudget RankedRootCatalogBudget RankedVisibilityBudget
  GenerationRankRecurrence.
Import ListNotations.
Import DirectSpawnBudget.SpawnBudget RankedRootBudget.RootBudget RankedRootCatalogBudget.CatalogBudget.

Module RootLevelBudget.
Module D := DirectLifecycle.DirectReplay.
Module O := DirectOwnership.Ownership.
Module K := DirectTableDomain.DirectTableKeys.
Module F := RankedRootViews.RootViewRank.

Definition root_begin_at (rank : nat -> nat) level s command (_ : D.State) :=
  match command with
  | D.Begin id _ _ =>
      match D.get (D.instances s) id with
      | Some row => match D.placement row with
                    | D.AtRoot _ => rank (D.component row) =? level
                    | D.AtSpawn _ _ => false
                    end
      | None => false
      end
  | _ => false
  end.

Definition roots_at_rank (rank : nat -> nat) level word :=
  filter (fun row => rank (component row) =? level) (root_rows word).

Definition root_inputs word := length (root_rows word) + restarts word.
Definition root_inputs_at rank level word :=
  length (roots_at_rank rank level word) +
  sum_by (fun row => root_restarts (instance row) word) (roots_at_rank rank level word).

Definition roster_begins roster word :=
  sum_by (fun row => root_begins (instance row) word) roster.

Lemma root_metadata_has_same_predecessor_or_root s command after id component_id address :
  D.next s command = Some after ->
  O.instance_metadata after id = Some (component_id, D.AtRoot address) ->
  O.instance_metadata s id = Some (component_id, D.AtRoot address) \/
  command = D.Root id component_id address.
Proof.
  intros Step At.
  pose proof (O.accepted_step_projects_immutable_instance_metadata _ _ _ Step) as (_ & _ & Inspect).
  rewrite Inspect in At. destruct command; cbn [O.updated_instance_metadata] in At;
    try (left; exact At).
  all: match type of At with
       | (if ?actor =? ?requested then _ else _) = _ =>
           destruct (actor =? requested) eqn:Actor; [|now left]
       end.
  all: try discriminate.
  right. apply Nat.eqb_eq in Actor as ->. congruence.
Qed.

Lemma present_root_comes_from_old_state_or_root_receipt s word after id component_id address :
  D.run_checked s word = Some after ->
  O.instance_metadata after id = Some (component_id, D.AtRoot address) ->
  O.instance_metadata s id = Some (component_id, D.AtRoot address) \/
  In (D.Root id component_id address) word.
Proof.
  revert s. induction word as [|command rest IH]; intros s Run At; cbn [D.run_checked] in Run.
  - now injection Run as <-; left.
  - destruct (D.next s command) as [next|] eqn:Step; [|discriminate].
    cbn [D.then_check] in Run. destruct (IH _ Run At) as [Before|Later]; [|now right; right].
    destruct (root_metadata_has_same_predecessor_or_root _ _ _ _ _ _ Step Before) as [Originally|Root].
    + now left.
    + right. cbn [In]. now left.
Qed.

Theorem reachable_root_is_in_exact_install_roster word state id row address :
  D.run_checked D.initial word = Some state ->
  D.get (D.instances state) id = Some row -> D.placement row = D.AtRoot address ->
  In (root_row id (D.component row) address) (root_rows word).
Proof.
  intros Run Owner Root.
  assert (RootMetadata : O.instance_metadata state id = Some (D.component row, D.AtRoot address)).
  { unfold O.instance_metadata, O.immutable_instance. rewrite Owner. cbn [option_map]. now rewrite Root. }
  destruct (present_root_comes_from_old_state_or_root_receipt _ _ _ _ _ _ Run RootMetadata)
    as [Impossible|Installed]; [discriminate|].
  unfold root_rows. apply in_flat_map. exists (D.Root id (D.component row) address).
  split; [exact Installed|cbn [installed]; now left].
Qed.

Lemma mapped_filtered_keys_stay_distinct {A B} (key : A -> B) keep rows :
  NoDup (map key rows) -> NoDup (map key (filter keep rows)).
Proof.
  induction rows as [|row rest IH]; intro NoRepeats; [constructor|].
  cbn [map] in NoRepeats. inversion NoRepeats as [|head tail Fresh Unique]; subst.
  cbn [filter]. destruct (keep row); [|now apply IH].
  cbn [map]. constructor; [|now apply IH].
  intro Found. apply in_map_iff in Found as (other & Same & Listed).
  apply filter_In in Listed as [Before _]. apply Fresh. rewrite <- Same. now apply in_map.
Qed.

Lemma roots_at_rank_have_distinct_ids s word last rank level :
  D.run_checked s word = Some last -> NoDup (map instance (roots_at_rank rank level word)).
Proof.
  intro Run. unfold roots_at_rank. apply mapped_filtered_keys_stay_distinct.
  eapply accepted_root_ids_are_unique; exact Run.
Qed.

Lemma roots_at_rank_do_not_exceed_installations rank level word :
  length (roots_at_rank rank level word) <= length (root_rows word).
Proof. unfold roots_at_rank. apply filter_length_le. Qed.

Lemma sum_by_charges_a_member {A} (f : A -> nat) rows row :
  In row rows -> f row <= sum_by f rows.
Proof.
  induction rows as [|head rest IH]; [contradiction|].
  cbn [In sum_by]. intros [<-|Later]; [lia|specialize (IH Later); lia].
Qed.

Lemma roster_counts_split_command roster command rest :
  roster_begins roster (command :: rest) =
  sum_by (fun row => indicator (own_begin (instance row) command)) roster + roster_begins roster rest.
Proof.
  unfold roster_begins. rewrite <- sum_by_add. apply sum_by_extensional. intro row.
  unfold root_begins. cbn [filter]. now destruct (own_begin (instance row) command).
Qed.

Lemma genuine_root_begin_has_roster_charge rank level history s command after suffix roster :
  D.run_checked D.initial history = Some s ->
  incl (roots_at_rank rank level (history ++ command :: suffix)) roster ->
  indicator (root_begin_at rank level s command after) <=
    sum_by (fun row => indicator (own_begin (instance row) command)) roster.
Proof.
  intros History Covers.
  destruct (root_begin_at rank level s command after) eqn:Start; [|apply Nat.le_0_l].
  assert (Label : exists id g captured, command = D.Begin id g captured).
  { destruct command; cbn [root_begin_at] in Start; try discriminate; eauto. }
  destruct Label as (id & generation & captured & ->). cbn [root_begin_at] in Start.
  destruct (D.get (D.instances s) id) as [row|] eqn:Owner; [|discriminate].
  destruct (D.placement row) as [address|parent address] eqn:Place; [|discriminate].
  assert (Listed : In (root_row id (D.component row) address) roster).
  { apply Covers. unfold roots_at_rank. apply filter_In. split; [|exact Start].
    unfold root_rows. rewrite flat_map_app. apply in_or_app. left.
    exact (reachable_root_is_in_exact_install_roster history s id row address History Owner Place). }
  pose proof (sum_by_charges_a_member (fun root => indicator (own_begin (instance root)
      (D.Begin id generation captured))) roster _ Listed) as Charge.
  cbn [instance own_begin] in Charge. now rewrite Nat.eqb_refl in Charge.
Qed.

Theorem genuine_root_begins_are_bounded_by_roster_count rank level roster prefix s word last :
  D.run_checked D.initial prefix = Some s ->
  D.run_checked s word = Some last ->
  incl (roots_at_rank rank level (prefix ++ word)) roster ->
  count_steps (root_begin_at rank level) s word <= roster_begins roster word.
Proof.
  revert prefix s. induction word as [|command rest IH]; intros prefix s History Run Includes.
  - cbn [count_steps]. apply Nat.le_0_l.
  - cbn [D.run_checked] in Run. destruct (D.next s command) as [next|] eqn:Step; [|discriminate].
    cbn [D.then_check] in Run.
    assert (Single : D.run_checked s [command] = Some next)
      by (cbn [D.run_checked]; now rewrite Step).
    pose proof (O.accepted_run_append _ _ _ _ _ History Single) as Prefix.
    assert (NextIncludes : incl (roots_at_rank rank level ((prefix ++ [command]) ++ rest)) roster).
    { rewrite <- app_assoc. exact Includes. }
    pose proof (IH _ _ Prefix Run NextIncludes) as Tail.
    pose proof (genuine_root_begin_has_roster_charge rank level prefix s command next rest roster History Includes) as Head.
    cbn [count_steps]. rewrite Step, roster_counts_split_command. now apply Nat.add_le_mono.
Qed.

Corollary accepted_root_begins_at_rank_are_covered_by_actual_roster rank level word last :
  D.run_checked D.initial word = Some last ->
  count_steps (root_begin_at rank level) D.initial word <= roster_begins (roots_at_rank rank level word) word.
Proof.
  intro Run. apply (genuine_root_begins_are_bounded_by_roster_count rank level _ [] _ _ last).
  - reflexivity.
  - exact Run.
  - cbn [app]. unfold incl; auto.
Qed.

Lemma sum_constant_is_roster_size {A} (rows : list A) units :
  sum_by (fun _ => units) rows = length rows * units.
Proof. induction rows; cbn [sum_by length Nat.mul]; congruence. Qed.

Lemma rank_roster_inputs_do_not_exceed_global rank level word last :
  D.run_checked D.initial word = Some last ->
  root_inputs_at rank level word <= root_inputs word.
Proof.
  intro Run. unfold root_inputs_at, root_inputs. apply Nat.add_le_mono.
  - apply roots_at_rank_do_not_exceed_installations.
  - apply sum_owned_restarts_not_counted_twice. eapply roots_at_rank_have_distinct_ids; exact Run.
Qed.

(** A prefix is allowed to omit future installations and declarations. The
    larger final ranked catalog transports the fixed rank to this prefix. *)
Theorem accepted_prefix_roots_at_rank_within_visibility_budget rank level word last catalog :
  D.run_checked D.initial word = Some last ->
  K.subtable (D.declarations last) catalog -> F.rank_edge catalog rank ->
  count_steps (root_begin_at rank level) D.initial word <=
  root_inputs_at rank level word + length (roots_at_rank rank level word) *
    count_steps (lower_visibility rank level) D.initial word.
Proof.
  intros Run Catalog Ranked.
  pose proof (accepted_root_begins_at_rank_are_covered_by_actual_roster rank level word last Run) as Actual.
  eapply Nat.le_trans; [exact Actual|].
  unfold roster_begins. set (roster := roots_at_rank rank level word) in *.
  set (cuts := count_steps (lower_visibility rank level) D.initial word).
  assert (Budget : sum_by (fun row => root_begins (instance row) word) roster <=
      sum_by (fun row => 1 + root_restarts (instance row) word + cuts) roster).
  { apply sum_by_le. intros row Here. unfold roster, roots_at_rank in Here.
    apply filter_In in Here as [Installed Position]. apply Nat.eqb_eq in Position.
    apply recorded_root_has_actual_label in Installed.
    pose proof (accepted_root_begins_have_catalog_bound word last catalog rank
      (instance row) (component row) (slot row) Run Installed Catalog Ranked) as Bound.
    now rewrite Position in Bound. }
  rewrite !sum_by_add, sum_of_first_starts_is_root_count, sum_constant_is_roster_size in Budget.
  unfold root_inputs_at. fold roster. lia.
Qed.

Theorem accepted_prefix_roots_at_rank_within_lower_begin_budget rank level word last catalog :
  D.run_checked D.initial word = Some last ->
  K.subtable (D.declarations last) catalog -> F.rank_edge catalog rank ->
  count_steps (root_begin_at rank level) D.initial word <=
  root_inputs_at rank level word + 2 * length (roots_at_rank rank level word) *
    count_steps (RankedVisibilityBudget.VisibilityBudget.lower_begin rank level) D.initial word.
Proof.
  intros Run Catalog Ranked.
  pose proof (accepted_prefix_roots_at_rank_within_visibility_budget rank level word last catalog Run Catalog Ranked) as RootBound.
  pose proof (RankedVisibilityBudget.VisibilityBudget.accepted_lower_visibility_at_most_twice_lower_begins
    rank level word last Run) as CutBudget.
  pose proof (Nat.mul_le_mono_l _ _ (length (roots_at_rank rank level word)) CutBudget).
  nia.
Qed.

Corollary accepted_prefix_roots_at_rank_within_global_input_limit rank level word last catalog inputs :
  D.run_checked D.initial word = Some last ->
  K.subtable (D.declarations last) catalog -> F.rank_edge catalog rank ->
  root_inputs word <= inputs ->
  count_steps (root_begin_at rank level) D.initial word <=
  inputs + 2 * inputs * count_steps (RankedVisibilityBudget.VisibilityBudget.lower_begin rank level) D.initial word.
Proof.
  intros Run Catalog Ranked Inputs.
  pose proof (accepted_prefix_roots_at_rank_within_lower_begin_budget rank level word last catalog Run Catalog Ranked) as Exact.
  pose proof (roots_at_rank_do_not_exceed_installations rank level word) as Roots.
  pose proof (rank_roster_inputs_do_not_exceed_global rank level word last Run) as OwnInputs.
  unfold root_inputs in *. nia.
Qed.

Module R := GenerationRankRecurrence.RankRecurrence.

Lemma sum_partition_by_rank {A} (rank : A -> nat) (cost : A -> nat) rows level :
  sum_by cost (filter (fun row => rank row <? S level) rows) =
  sum_by cost (filter (fun row => rank row =? level) rows) +
  sum_by cost (filter (fun row => rank row <? level) rows).
Proof.
  induction rows as [|row rest IH]; cbn [filter sum_by]; [reflexivity|].
  destruct (rank row <? S level) eqn:Through, (rank row =? level) eqn:At,
    (rank row <? level) eqn:Lower; cbn [sum_by] in *;
    repeat match goal with
    | H : (_ <? _) = true |- _ => apply Nat.ltb_lt in H
    | H : (_ <? _) = false |- _ => apply Nat.ltb_ge in H
    | H : (_ =? _) = true |- _ => apply Nat.eqb_eq in H
    | H : (_ =? _) = false |- _ => apply Nat.eqb_neq in H
    end; lia.
Qed.

Lemma summing_rank_inputs_charges_each_matching_root_once rank word levels :
  R.prefix_total (fun level => root_inputs_at rank level word) levels =
  sum_by (fun row => 1 + root_restarts (instance row) word)
    (filter (fun row => rank (component row) <? levels) (root_rows word)).
Proof.
  induction levels as [|level IH].
  - cbn [R.prefix_total].
    induction (root_rows word) as [|row rest Tail]; cbn [filter sum_by]; [reflexivity|].
    assert ((rank (component row) <? 0) = false) by (apply Nat.ltb_ge; lia).
    now rewrite H, <- Tail.
  - cbn [R.prefix_total]. rewrite IH, sum_partition_by_rank.
    unfold root_inputs_at, roots_at_rank.
    f_equal. symmetry.
    rewrite (sum_by_add (fun _ : InstalledRoot => 1) (fun row => root_restarts (instance row) word)).
    now rewrite sum_of_first_starts_is_root_count.
Qed.

Theorem rank_inputs_charge_no_installation_or_restart_twice rank word last levels :
  D.run_checked D.initial word = Some last ->
  R.prefix_total (fun level => root_inputs_at rank level word) levels <= root_inputs word.
Proof.
  intro Run. rewrite summing_rank_inputs_charges_each_matching_root_once.
  rewrite sum_by_add, sum_of_first_starts_is_root_count. unfold root_inputs.
  apply Nat.add_le_mono; [apply filter_length_le|].
  apply sum_owned_restarts_not_counted_twice. apply mapped_filtered_keys_stay_distinct.
  eapply accepted_root_ids_are_unique; exact Run.
Qed.

Definition is_root_input command :=
  match command with D.Root _ _ _ => true | D.Request _ D.Restart => true | _ => false end.

Lemma root_input_count_reads_actual_allocations_and_restart_commands word :
  root_inputs word = length (filter is_root_input word).
Proof.
  unfold root_inputs, root_rows, restarts.
  induction word as [|command rest IH]; [reflexivity|].
  cbn [flat_map filter]. rewrite length_app.
  destruct command; cbn [installed is_restart is_root_input length]; try lia.
  destruct request; cbn; lia.
Qed.

End RootLevelBudget.
Print Assumptions RootLevelBudget.reachable_root_is_in_exact_install_roster.
Print Assumptions RootLevelBudget.accepted_prefix_roots_at_rank_within_lower_begin_budget.
Print Assumptions RootLevelBudget.accepted_prefix_roots_at_rank_within_global_input_limit.
Print Assumptions RootLevelBudget.rank_inputs_charge_no_installation_or_restart_twice.
