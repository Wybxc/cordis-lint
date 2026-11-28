(** A completed root roster charges each accepted restart at most once and
    each physical cut once per installed root it may affect by rank. *)
From Stdlib Require Import List Bool PeanoNat Lia.
Require RankedRootBudget DirectSpawnBudget.
Import ListNotations.

Module CatalogBudget.
Import RankedRootBudget.RootBudget.
Import DirectSpawnBudget.SpawnBudget.

Record InstalledRoot := root_row {
  instance : nat;
  component : nat;
  slot : nat
}.

Definition installed command :=
  match command with D.Root i c address => [root_row i c address] | _ => [] end.
Definition root_rows word := flat_map installed word.

Lemma recorded_root_has_actual_label word row :
  In row (root_rows word) ->
  In (D.Root (instance row) (component row) (slot row)) word.
Proof.
  unfold root_rows. intro Listed. apply in_flat_map in Listed as (command & Present & Root).
  destruct command; cbn [installed In] in Root; try contradiction.
  destruct Root as [<-|[]]. exact Present.
Qed.

Lemma accepted_later_root_requires_absent_history s word last row :
  D.run_checked s word = Some last -> In row (root_rows word) ->
  ~ In (instance row) (D.used_instances s).
Proof.
  intros Run Present Already. apply recorded_root_has_actual_label in Present.
  destruct (accepted_in_word_splits _ _ _ _ Run Present)
    as (prefix & before & after & rest & Word & Prefix & Allocate & Suffix).
  pose proof (accepted_word_keeps_used_instances _ _ _ _ Prefix Already) as StillUsed.
  pose proof (O.accepted_step_projects_immutable_instance_metadata _ _ _ Allocate) as (_ & Fresh & _).
  apply (Fresh (instance row)); [cbn [O.owner_birth]; now left|exact StillUsed].
Qed.

Theorem accepted_root_ids_are_unique s word last :
  D.run_checked s word = Some last -> NoDup (map instance (root_rows word)).
Proof.
  revert s. induction word as [|command rest IH]; intros s Run.
  - constructor.
  - cbn [D.run_checked] in Run. destruct (D.next s command) as [after|] eqn:Step; [|discriminate].
    cbn [D.then_check] in Run.
    unfold root_rows at 1. cbn [flat_map].
    destruct command; cbn [installed app map]; try solve [exact (IH _ Run)].
    constructor; [|exact (IH _ Run)].
    intro Present. apply in_map_iff in Present as (row & Same & Listed).
    pose proof (accepted_later_root_requires_absent_history _ _ _ _ Run Listed) as Fresh.
    pose proof (O.accepted_step_projects_immutable_instance_metadata _ _ _ Step) as [History _].
    apply Fresh. rewrite History, Same. cbn [O.owner_birth app]. now left.
Qed.

Definition is_restart command :=
  match command with D.Request _ D.Restart => true | _ => false end.
Definition restarts word := length (filter is_restart word).
Definition root_total word :=
  sum_by (fun row => root_begins (instance row) word) (root_rows word).

Lemma sum_by_map {A C} (weight : C -> nat) (project : A -> C) items :
  sum_by weight (map project items) = sum_by (fun item => weight (project item)) items.
Proof. induction items; cbn [map sum_by]; lia. Qed.

Lemma indicator_filter_size {A} (test : A -> bool) items :
  sum_by (fun item => indicator (test item)) items = length (filter test items).
Proof. induction items as [|item rows IH]; cbn [filter sum_by]; [reflexivity|].
  rewrite IH. now destruct (test item).
Qed.

Lemma restart_charge_for_distinct_roots rows command :
  NoDup (map instance rows) ->
  sum_by (fun row => indicator (own_restart (instance row) command)) rows <=
  indicator (is_restart command).
Proof.
  intro Unique. rewrite <- (sum_by_map (fun id => indicator (own_restart id command)) instance rows).
  destruct command; try solve [cbn [own_restart is_restart indicator]; rewrite sum_by_zero; reflexivity].
  destruct request; cbn [own_restart is_restart].
  - change (sum_by (fun id => if instance0 =? id then 1 else 0) (map instance rows) <= 1).
    rewrite conditional_weight by exact Unique. destruct (D.member instance0 (map instance rows)); lia.
  - cbn [indicator]. rewrite sum_by_zero. reflexivity.
Qed.

Lemma sum_owned_restarts_not_counted_twice rows word :
  NoDup (map instance rows) ->
  sum_by (fun row => root_restarts (instance row) word) rows <= restarts word.
Proof.
  intro Unique. induction word as [|command rest IH].
  - change (sum_by (fun _ : InstalledRoot => 0) rows <= 0).
    now rewrite sum_by_zero.
  - assert (CountStep : forall row, root_restarts (instance row) (command :: rest) =
      indicator (own_restart (instance row) command) + root_restarts (instance row) rest).
    { intro row. unfold root_restarts. cbn [filter]. now destruct (own_restart (instance row) command). }
    replace (restarts (command :: rest)) with (indicator (is_restart command) + restarts rest)
      by (unfold restarts; cbn [filter]; now destruct (is_restart command)).
    assert (SumUnroll :
      sum_by (fun row => root_restarts (instance row) (command :: rest)) rows =
      sum_by (fun row => indicator (own_restart (instance row) command) + root_restarts (instance row) rest) rows).
    { clear IH Unique. induction rows as [|row tail Tail]; cbn [sum_by]; [reflexivity|].
      now rewrite CountStep, Tail. }
    rewrite SumUnroll, sum_by_add.
    pose proof (restart_charge_for_distinct_roots rows command Unique). lia.
Qed.

Definition roots_above_cut rank rows before command after :=
  length (filter (fun row => lower_visibility rank (rank (component row)) before command after) rows).

Fixpoint catalog_visibility_charges rank rows s word :=
  match word with
  | [] => 0
  | command :: rest =>
      match D.next s command with
      | None => 0
      | Some after =>
        roots_above_cut rank rows s command after + catalog_visibility_charges rank rows after rest
      end
  end.

Lemma sum_by_extensional {A} (left right : A -> nat) rows :
  (forall row, left row = right row) -> sum_by left rows = sum_by right rows.
Proof. intro Equal. induction rows; cbn [sum_by]; congruence. Qed.

Lemma catalog_cut_charges_count_root_multiplicity rank rows s word :
  catalog_visibility_charges rank rows s word =
    sum_by (fun row => count_steps (lower_visibility rank (rank (component row))) s word) rows.
Proof.
  revert s. induction word as [|command rest IH]; intro s; [symmetry; apply sum_by_zero|].
  cbn [catalog_visibility_charges]. destruct (D.next s command) as [after|] eqn:Step.
  - rewrite (IH after). unfold roots_above_cut. rewrite <- indicator_filter_size, <- sum_by_add.
    apply sum_by_extensional. intro row. cbn [count_steps]. now rewrite Step.
  - symmetry. rewrite <- (sum_by_zero rows).
    apply sum_by_extensional. intro row. cbn [count_steps]. now rewrite Step.
Qed.

Lemma sum_of_first_starts_is_root_count rows :
  sum_by (fun _ : InstalledRoot => 1) rows = length rows.
Proof. induction rows; cbn [sum_by length]; lia. Qed.

Theorem accepted_catalog_root_starts_have_ranked_budget word last table rank :
  D.run_checked D.initial word = Some last ->
  K.subtable (D.declarations last) table -> F.rank_edge table rank ->
  root_total word <= length (root_rows word) + restarts word +
    catalog_visibility_charges rank (root_rows word) D.initial word.
Proof.
  intros Run Table Rank.
  pose proof (accepted_root_ids_are_unique _ _ _ Run) as Unique.
  pose proof (sum_owned_restarts_not_counted_twice (root_rows word) word Unique) as Restarts.
  assert (Bound : root_total word <= sum_by (fun row =>
    1 + root_restarts (instance row) word +
      count_steps (lower_visibility rank (rank (component row))) D.initial word)
      (root_rows word)).
  { unfold root_total. apply sum_by_le. intros row Listed.
    eapply accepted_root_begins_have_catalog_bound; [exact Run| |exact Table|exact Rank].
    now apply recorded_root_has_actual_label. }
  rewrite !sum_by_add, sum_of_first_starts_is_root_count in Bound.
  rewrite catalog_cut_charges_count_root_multiplicity. lia.
Qed.

Corollary accepted_fixed_catalog_root_starts_have_ranked_budget word last order :
  D.run_checked D.initial word = Some last ->
  F.Realm.fixed_catalog_order (D.declarations last) = Some order ->
  exists rank, (forall root, rank root <= length order) /\ F.rank_edge (D.declarations last) rank /\ root_total word <= length (root_rows word) + restarts word +
    catalog_visibility_charges rank (root_rows word) D.initial word.
Proof.
  intros Run Order. destruct (F.fixed_catalog_supplies_root_view_rank _ _ Order) as (rank & Bound & Edges).
  exists rank. repeat split; try assumption.
  eapply accepted_catalog_root_starts_have_ranked_budget; [exact Run| |exact Edges].
  unfold K.subtable; auto.
Qed.

End CatalogBudget.
Print Assumptions CatalogBudget.accepted_catalog_root_starts_have_ranked_budget.
Print Assumptions CatalogBudget.accepted_fixed_catalog_root_starts_have_ranked_budget.
