(** Distinct direct table keys, independently of host observations. *)
From Stdlib Require Import List Bool PeanoNat Permutation.
Require DirectLifecycle PublishedObservation.
Import ListNotations.

Module DirectTableKeys.
Module D := DirectLifecycle.DirectReplay.
Module B := PublishedObservation.SealedReads.

Definition unique_keys {A} (table : D.Map A) := NoDup (map fst table).

Definition subtable {A} (before after : D.Map A) :=
  forall key value, D.get before key = Some value -> D.get after key = Some value.

Lemma drop_keys {A} g (table : D.Map A) :
  map fst (D.drop table g) = filter (fun key => negb (g =? key)) (map fst table).
Proof.
  induction table as [|[key value] rows IH]; [reflexivity|].
  unfold D.drop in *. cbn [map filter fst]. destruct (g =? key); cbn [negb map]; now rewrite IH.
Qed.

Lemma drop_preserves_keys {A} g (table : D.Map A) :
  unique_keys table -> unique_keys (D.drop table g).
Proof. unfold unique_keys. rewrite drop_keys. apply NoDup_filter. Qed.

Lemma put_preserves_keys {A} g (value : A) table :
  unique_keys table -> unique_keys (D.put table g value).
Proof.
  unfold unique_keys, D.put. cbn [map fst]. rewrite drop_keys. intro Unique. constructor.
  - intro Present. apply filter_In in Present as [_ Present]. now rewrite Nat.eqb_refl in Present.
  - now apply NoDup_filter.
Qed.

Lemma bulk_update_keeps_keys {A} (change : nat -> A -> A) (table : D.Map A) :
  map fst (map (fun '(id, value) => (id, change id value)) table) = map fst table.
Proof. induction table as [|[id value] rest IH]; cbn [map fst]; congruence. Qed.

Lemma closing_preserves_keys s generations :
  unique_keys (D.instances s) -> unique_keys (D.episodes s) ->
  unique_keys (D.instances (D.close_batch s generations)) /\
  unique_keys (D.episodes (D.close_batch s generations)).
Proof.
  unfold D.close_batch, unique_keys. cbn [D.with_instances D.with_episodes D.instances D.episodes].
  intros Instances Episodes. now rewrite !bulk_update_keeps_keys.
Qed.

Local Ltac reduce_checks Step :=
  repeat first
    [ progress cbn [D.then_check] in Step
    | lazymatch type of Step with
      | D.then_check ?checked _ = _ => destruct checked eqn:?
      | (if ?guard then _ else _) = _ => destruct guard eqn:?
      | (match ?checked with Some _ => _ | None => _ end) = _ => destruct checked eqn:?
      | (match ?checked with [] => _ | _ :: _ => _ end) = _ => destruct checked eqn:?
      | (let '(_, _) := ?checked in _) = _ => destruct checked eqn:?
      | (match ?checked with D.Registry => _ | D.Data => _ | D.Synchronous => _ | D.Startup => _ end) = _ =>
          destruct checked eqn:?
      | (match ?checked with D.Restart => _ | D.Dispose => _ end) = _ => destruct checked eqn:?
      end ]; try discriminate.


(** Expose the guarded direct checker writes after splitting the command. *)
Ltac expose_direct_write s Step :=
  cbn [D.next] in Step;
  try (lazymatch type of Step with context [D.ordinary_next] =>
    destruct (D.active_batch (D.routing_state s)); [discriminate|] end);
  try unfold D.ordinary_next in Step;
  try unfold D.declare in Step;
  try unfold D.install in Step;
  try unfold D.request in Step;
  try unfold D.begin_generation in Step;
  try unfold D.charge_effect in Step;
  try unfold D.end_effect in Step;
  try unfold D.stage_provision in Step;
  try unfold D.spawn_child in Step;
  try unfold D.own_entry in Step;
  try unfold D.own_ordered_entry in Step;
  try unfold D.note_fault in Step;
  try unfold D.mark_starting in Step;
  try unfold D.schedule_startup in Step;
  try unfold D.start_startup_job in Step;
  try unfold D.reserve_startup_lease in Step;
  try unfold D.provide_from_startup in Step;
  try unfold D.end_startup_job in Step;
  try unfold D.mark_startup_done in Step;
  try unfold D.publish_generation in Step;
  try unfold D.start_route in Step;
  try unfold D.select_registrations in Step;
  try unfold D.routing_complete in Step;
  try unfold D.admit_provider_call in Step;
  try unfold D.admit_local_scope in Step;
  try unfold D.admit_routed_call in Step;
  try unfold D.admit_call in Step;
  try unfold D.finish_route in Step;
  try unfold D.cleanup in Step;
  try unfold D.claim_entry in Step;
  try unfold D.complete_undo in Step;
  try unfold D.finish in Step;
  try unfold D.remove in Step;
  reduce_checks Step;
  try (progress cbn [D.own_entry D.admit_call] in Step; reduce_checks Step);
  try discriminate;
  try match type of Step with
      | D.guarded _ _ = Some _ => apply D.guarded_accept in Step as [Guard ->]
      | Some _ = Some _ => injection Step as <-
      end;
  try match goal with H : D.own_entry _ _ _ _ _ = _ |- _ => unfold D.own_entry in H end;
  try match goal with H : D.admit_call _ _ _ _ _ _ = _ |- _ =>
    unfold D.admit_call in H; reduce_checks H end;
  try match goal with H : D.then_check _ _ = Some _ |- _ => reduce_checks H end;
  repeat match goal with
       | H : D.guarded _ _ = Some ?temporary |- _ => apply D.guarded_accept in H as [?Guard ->]
       end;
  try match goal with |- context [if D.open_phase ?e then _ else _] => destruct (D.open_phase e) end.

Theorem accepted_step_preserves_tables s command after :
  D.next s command = Some after ->
  unique_keys (D.instances s) -> unique_keys (D.episodes s) ->
  (unique_keys (D.instances after) /\ unique_keys (D.episodes after)) /\
  subtable (D.declarations s) (D.declarations after).
Proof.
  intros Step Instances Episodes. destruct command; try solve [
    apply D.atomic_close_checks_exact_tree in Step as [_ ->];
    split; [now apply closing_preserves_keys|]; unfold subtable;
    cbn [D.close_batch D.with_instances D.with_episodes D.declarations]; auto ].
  all: expose_direct_write s Step.


  all: cbn [D.with_instances D.with_episodes D.with_calls D.with_routing D.set_instance
    D.set_episode D.add_instance D.add_episode D.add_token D.add_call D.instances D.episodes
    D.declarations].
  all: split; [split; auto using put_preserves_keys, drop_preserves_keys|].
  all: unfold subtable; intros query definition Present; try exact Present.
  rewrite B.get_put_other; [exact Present|].
  intros Same; subst query.
  unfold D.has in Guard. rewrite Present in Guard. discriminate.
Qed.

Corollary accepted_step_preserves_keys s command after :
  D.next s command = Some after ->
  unique_keys (D.instances s) -> unique_keys (D.episodes s) ->
  unique_keys (D.instances after) /\ unique_keys (D.episodes after).
Proof. intros Step Instances Episodes. exact (proj1 (accepted_step_preserves_tables _ _ _ Step Instances Episodes)). Qed.

Theorem accepted_run_preserves_tables s word after :
  D.run_checked s word = Some after ->
  unique_keys (D.instances s) -> unique_keys (D.episodes s) ->
  (unique_keys (D.instances after) /\ unique_keys (D.episodes after)) /\
  subtable (D.declarations s) (D.declarations after).
Proof.
  revert s. induction word as [|command rest IH]; intros s Accepted Instances Episodes;
    cbn [D.run_checked] in Accepted.
  - inversion Accepted; subst. split; [tauto|]. unfold subtable; auto.
  - destruct (D.next s command) as [middle|] eqn:Step; [|discriminate].
    cbn [D.then_check] in Accepted.
    destruct (accepted_step_preserves_tables _ _ _ Step Instances Episodes) as [[NextI NextE] Extends].
    destruct (IH _ Accepted NextI NextE) as [Unique More].
    split; [exact Unique|]. intros key value Present. exact (More _ _ (Extends _ _ Present)).
Qed.

Corollary accepted_run_has_unique_keys word after :
  D.run_checked D.initial word = Some after ->
  unique_keys (D.instances after) /\ unique_keys (D.episodes after).
Proof.
  intro Run. exact (proj1 (accepted_run_preserves_tables _ _ _ Run (NoDup_nil _) (NoDup_nil _))).
Qed.

End DirectTableKeys.
Print Assumptions DirectTableKeys.accepted_step_preserves_keys.
Print Assumptions DirectTableKeys.accepted_run_has_unique_keys.
Print Assumptions DirectTableKeys.accepted_run_preserves_tables.
