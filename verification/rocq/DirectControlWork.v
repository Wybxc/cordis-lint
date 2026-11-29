(** Each accepted catalog declaration adds one entry. Accepted declarations
    are bounded by the size of the final admitted catalog. *)
From Stdlib Require Import List Bool PeanoNat Lia.
Require DirectLifecycle DirectTableDomain DirectSpawnBudget.
Import ListNotations.

Module ControlWork.
Module D := DirectLifecycle.DirectReplay.
Module T := DirectTableDomain.DirectTableKeys.
Module A := DirectSpawnBudget.SpawnBudget.

Definition declaration_tick (c : D.Command) :=
  match c with D.Declare _ _ => 1 | _ => 0 end.

Lemma dropping_absent_key_preserves_table {Entry} (rows : D.Map Entry) key :
  D.get rows key = None -> D.drop rows key = rows.
Proof.
  induction rows as [|[id row] rest IH]; [reflexivity|].
  unfold D.get, D.drop at 1. cbn [find fst filter].
  destruct (key =? id); cbn [negb option_map].
  - discriminate.
  - intro Missing.
    change ((id, row) :: D.drop rest key = (id, row) :: rest).
    now rewrite IH.
Qed.

Lemma step_does_not_duplicate_declarations s command after :
  D.next s command = Some after ->
  T.unique_keys (D.declarations s) ->
  T.unique_keys (D.declarations after) /\
  length (D.declarations after) = declaration_tick command + length (D.declarations s).
Proof.
  intros Step Unique. destruct command; try solve [
    apply D.atomic_close_checks_exact_tree in Step as [_ ->];
    cbn [D.close_batch D.with_instances D.with_episodes D.declarations declaration_tick Nat.add]; auto].
  all: T.expose_direct_write s Step.
  all: cbn [D.with_instances D.with_episodes D.with_calls D.with_routing D.set_instance
    D.set_episode D.add_episode D.add_instance D.add_token D.add_call D.declarations
    declaration_tick Nat.add]; try now split.
  split; [now apply T.put_preserves_keys|].
  assert (Absent : D.get (D.declarations s) component = None).
  { apply andb_true_iff in Guard as [Fresh _]. unfold D.has in Fresh.
    destruct (D.get (D.declarations s) component); [discriminate|reflexivity]. }
  unfold D.put. rewrite dropping_absent_key_preserves_table by exact Absent. reflexivity.
Qed.

Lemma run_counts_catalog_entries s word after :
  D.run_checked s word = Some after -> T.unique_keys (D.declarations s) ->
  T.unique_keys (D.declarations after) /\
  length (D.declarations after) = A.sum_by declaration_tick word + length (D.declarations s).
Proof.
  revert s. induction word as [|command rest IH]; intros s Run Unique; cbn [D.run_checked] in Run.
  - injection Run as <-. now split.
  - destruct (D.next s command) as [middle|] eqn:Step; [|discriminate].
    cbn [D.then_check] in Run.
    destruct (step_does_not_duplicate_declarations _ _ _ Step Unique) as [Next First].
    destruct (IH _ Run Next) as [End Rest]. split; [exact End|].
    cbn [A.sum_by]. lia.
Qed.

Lemma exact_lookup_contains_row {Entry} (rows : D.Map Entry) key row :
  D.get rows key = Some row -> In (key, row) rows.
Proof.
  induction rows as [|[id value] rest IH]; [discriminate|].
  unfold D.get at 1. cbn [find fst].
  destruct (key =? id) eqn:Same; cbn [option_map snd].
  - injection 1 as <-. apply Nat.eqb_eq in Same as ->. now left.
  - intro At. right. now apply IH.
Qed.

Lemma member_row_has_exact_lookup {Entry} (rows : D.Map Entry) key row :
  T.unique_keys rows -> In (key, row) rows -> D.get rows key = Some row.
Proof.
  unfold T.unique_keys. induction rows as [|[id value] rest IH]; [contradiction|].
  cbn [map fst In]. intros Unique [Head|Tail].
  - inversion Head; subst. unfold D.get. cbn [find fst option_map snd]. now rewrite Nat.eqb_refl.
  - inversion Unique as [|? ? NoMember Remain]; subst.
    assert (Other : (key =? id) = false).
    { apply Nat.eqb_neq. intros ->. apply NoMember. apply in_map with (f := fst) in Tail. exact Tail. }
    unfold D.get at 1. cbn [find fst]. rewrite Other. now apply IH.
Qed.

Theorem accepted_declarations_bounded_by_catalog word after catalog :
  D.run_checked D.initial word = Some after -> T.subtable (D.declarations after) catalog ->
  A.sum_by declaration_tick word <= length catalog.
Proof.
  intros Run Contains. destruct (run_counts_catalog_entries _ _ _ Run (NoDup_nil _)) as [Unique Total].
  change (length (D.declarations after) = A.sum_by declaration_tick word + 0) in Total.
  rewrite <- Nat.add_0_r with (n := A.sum_by declaration_tick word), <- Total.
  apply NoDup_incl_length.
  - apply NoDup_map_inv with (f := fst). exact Unique.
  - intros [key row] Present. apply exact_lookup_contains_row, Contains.
    now apply member_row_has_exact_lookup.
Qed.

End ControlWork.
Print Assumptions ControlWork.step_does_not_duplicate_declarations.
Print Assumptions ControlWork.accepted_declarations_bounded_by_catalog.
