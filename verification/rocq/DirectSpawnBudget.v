(** Exact child-allocation accounting for accepted direct lifecycle traces.
    An unspent effect credit is either in the episode's unreserved quota or
    in a Fresh frame. Nested effect scopes cannot spend the same frame twice. *)
From Stdlib Require Import List Bool PeanoNat Lia.
Require DirectLifecycle DirectGenerationBudget RealmReplay RankedRootViews.
Import ListNotations.

Module SpawnBudget.
Module D := DirectLifecycle.DirectReplay.
Module G := DirectGenerationBudget.DirectBudget.
Module Realm := RealmReplay.RealmCheck.
Module Rank := RankedRootViews.RootViewRank.

Fixpoint fresh_frames (frames : list D.EffectFrame) : nat :=
  match frames with
  | [] => 0
  | D.Fresh :: tail => S (fresh_frames tail)
  | _ :: tail => fresh_frames tail
  end.

Definition episode_credit (e : D.Episode) :=
  D.remaining e + fresh_frames (D.effect_frames e).

Definition or_zero {A} (f : A -> nat) input :=
  match input with Some value => f value | None => 0 end.

Definition credit_at s g := or_zero episode_credit (D.episode_at s g).

Definition spawn_charge (g : nat) (command : D.Command) : nat :=
  match command with D.Spawn parent _ _ _ => if parent =? g then 1 else 0 | _ => 0 end.

Definition spawn_grant s (g : nat) (command : D.Command) : nat :=
  match command with
  | D.Begin i generation _ =>
      if generation =? g then
        match D.get (D.instances s) i with
        | Some instance => or_zero D.max_effects (D.definition_of s instance)
        | None => 0
        end
      else 0
  | _ => 0
  end.

Lemma credit_lookup rows target e query :
  or_zero episode_credit (D.get (D.put rows target e) query) =
  if target =? query then episode_credit e
  else or_zero episode_credit (D.get rows query).
Proof.
  destruct (target =? query) eqn:Same.
  - apply Nat.eqb_eq in Same as ->. now rewrite D.get_put_same.
  - apply Nat.eqb_neq in Same. rewrite G.B.get_put_other; congruence.
Qed.

Lemma new_episode_credit i v b : episode_credit (D.new_episode i v b) = b.
Proof. unfold episode_credit; cbn. now rewrite Nat.add_0_r. Qed.

Lemma fresh_tail frames : fresh_frames (tl frames) <= fresh_frames frames.
Proof. destruct frames as [|frame rest]; [reflexivity|]. destruct frame; cbn; lia. Qed.

Lemma allocation_consumes_fresh e :
  D.debited e = true -> 1 + episode_credit (D.allocate_child e) = episode_credit e.
Proof.
  unfold D.debited, episode_credit. destruct (D.effect_frames e) as [|[] rest] eqn:Stack;
    intro Debit; try discriminate; cbn [D.allocate_child D.remaining D.effect_frames D.replace_frame];
    unfold D.replace_frame; rewrite Stack; cbn [tl fresh_frames]; lia.
Qed.

Lemma open_frame_conserves_credit e :
  0 < D.remaining e -> episode_credit (D.debit e) = episode_credit e.
Proof. unfold episode_credit. cbn [D.debit D.remaining D.effect_frames fresh_frames]. lia. Qed.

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
      end ];
  try discriminate.

Lemma closing_preserves_credit s root members after query :
  D.next s (D.Close root members) = Some after -> credit_at after query = credit_at s query.
Proof.
  intros Step. apply D.atomic_close_checks_exact_tree in Step as [_ ->].
  unfold credit_at, D.episode_at, D.close_batch.
  cbn [D.with_instances D.with_episodes D.episodes]. rewrite G.close_map_get.
  destruct (D.get (D.episodes s) query) as [e|]; [|reflexivity].
  destruct (D.member query _); reflexivity.
Qed.

Local Ltac unfold_writes :=
  cbn [spawn_charge spawn_grant];
  unfold credit_at, D.episode_at;
  cbn [D.episodes D.with_instances D.with_episodes D.with_calls D.with_routing
    D.set_instance D.set_episode D.add_episode D.add_instance D.add_token D.add_call];
  try rewrite credit_lookup;
  try solve [lia].

Theorem accepted_step_spends_spawn_credit s command after query :
  D.next s command = Some after ->
  spawn_charge query command + credit_at after query <=
  credit_at s query + spawn_grant s query command.
Proof.
  intro Step. destruct command; try solve [rewrite (closing_preserves_credit _ _ _ _ _ Step);
    cbn [spawn_charge spawn_grant]; lia].
  all: cbn [D.next] in Step.
  all: try (lazymatch type of Step with context [D.ordinary_next] =>
    destruct (D.active_batch (D.routing_state s)); [discriminate|] end).
  all: cbn [D.ordinary_next] in Step.
  all: try unfold D.declare in Step.
  all: try unfold D.install in Step.
  all: try unfold D.request in Step.
  all: try unfold D.begin_generation in Step.
  all: try unfold D.charge_effect in Step.
  all: try unfold D.end_effect in Step.
  all: try unfold D.stage_provision in Step.
  all: try unfold D.spawn_child in Step.
  all: try unfold D.own_entry in Step.
  all: try unfold D.own_ordered_entry in Step.
  all: try unfold D.note_fault in Step.
  all: try unfold D.mark_starting in Step.
  all: try unfold D.schedule_startup in Step.
  all: try unfold D.start_startup_job in Step.
  all: try unfold D.reserve_startup_lease in Step.
  all: try unfold D.provide_from_startup in Step.
  all: try unfold D.end_startup_job in Step.
  all: try unfold D.mark_startup_done in Step.
  all: try unfold D.publish_generation in Step.
  all: try unfold D.start_route in Step.
  all: try unfold D.select_registrations in Step.
  all: try unfold D.routing_complete in Step.
  all: try unfold D.admit_provider_call in Step.
  all: try unfold D.admit_local_scope in Step.
  all: try unfold D.admit_routed_call in Step.
  all: try unfold D.admit_call in Step.
  all: try unfold D.finish_route in Step.
  all: try unfold D.cleanup in Step.
  all: try unfold D.claim_entry in Step.
  all: try unfold D.complete_undo in Step.
  all: try unfold D.finish in Step.
  all: try unfold D.remove in Step.
  all: reduce_checks Step.
  all: try (progress cbn [D.own_entry D.admit_call] in Step; reduce_checks Step).
  all: try discriminate.
  all: try match type of Step with
      | D.guarded _ _ = Some _ => apply D.guarded_accept in Step as [Guard ->]
      | Some _ = Some _ => injection Step as <-
      end.
  all: try match goal with H : D.own_entry _ _ _ _ _ = _ |- _ => unfold D.own_entry in H end.
  all: try match goal with H : D.admit_call _ _ _ _ _ _ = _ |- _ =>
    unfold D.admit_call in H; reduce_checks H end.
  all: try match goal with H : D.then_check _ _ = Some _ |- _ => reduce_checks H end.
  all: repeat match goal with
       | H : D.guarded _ _ = Some ?temporary |- _ => apply D.guarded_accept in H as [?Guard ->]
       end.
  all: try match goal with |- context [if D.open_phase ?e then _ else _] => destruct (D.open_phase e) end.
  all: unfold_writes.
  all: try match goal with |- context [if ?target =? ?query then _ else _] =>
    destruct (target =? query) eqn:PutQuery; [apply Nat.eqb_eq in PutQuery; subst query|]; try lia
  end.
  all: try match goal with At : D.episode_at _ _ = Some _ |- _ =>
    unfold D.episode_at in At; rewrite At
  end.
  all: try match goal with At : D.get (D.instances _) _ = Some _ |- _ => rewrite At end.
  all: try match goal with At : D.definition_of _ _ = Some _ |- _ => rewrite At end.
  all: cbn [or_zero].
  all: try rewrite new_episode_credit.
  all: try solve [lia].
  all: try reflexivity.
  all: try solve [rewrite open_frame_conserves_credit;
    [lia|apply Nat.ltb_lt; rewrite !andb_true_iff in Guard; tauto]].
  all: try solve [rewrite allocation_consumes_fresh;
    [lia|rewrite !andb_true_iff in Guard; tauto]].
  all: try solve [unfold episode_credit;
    cbn [D.remaining D.effect_frames D.finish_frame D.provide D.push_owned D.set_startup_queue
      D.update_startup];
    unfold D.replace_frame;
    try rewrite Nat.add_0_r;
    try (destruct async);
    pose proof (fresh_tail (D.effect_frames e)); cbn [fresh_frames]; lia].
  all: try solve [unfold episode_credit; cbn [D.remaining D.effect_frames D.finish_frame];
    match goal with Stack : D.effect_frames _ = ?frame :: _ |- _ =>
      rewrite Stack; destruct frame; cbn [fresh_frames]; lia end].
  all: try solve [unfold episode_credit; cbn [D.remaining D.effect_frames D.update_startup];
    destruct b; lia].
  all: try solve [unfold episode_credit; cbn [D.remaining D.effect_frames D.update_startup]; lia].
  all: try solve [rewrite D.get_drop_same; cbn [or_zero]; lia].
  all: try solve [rewrite G.looked_up_drop_preserves_other; [lia|now apply Nat.eqb_neq]].
  all: try solve [unfold episode_credit;
    cbn [D.remaining D.effect_frames D.request_retire D.set_phase D.set_journal]; lia].
  all: try match goal with |- context [D.get (D.drop _ ?target) ?query] =>
    destruct (target =? query) eqn:Drop;
    [apply Nat.eqb_eq in Drop as ->; rewrite D.get_drop_same; cbn [or_zero]; lia
    |apply Nat.eqb_neq in Drop; rewrite G.looked_up_drop_preserves_other by exact Drop; lia]
  end.
Qed.

Fixpoint sum_by {A} (weight : A -> nat) items :=
  match items with [] => 0 | item :: rest => weight item + sum_by weight rest end.

Fixpoint allocated_in (grant : D.State -> D.Command -> nat) s word :=
  match word with
  | [] => 0
  | command :: rest =>
      match D.next s command with
      | None => 0
      | Some middle => grant s command + allocated_in grant middle rest
      end
  end.

Definition children_spawned_by parent word := sum_by (spawn_charge parent) word.

Lemma run_budget (credit : D.State -> nat) charge grant s word after :
  (forall command, In command word -> forall from to,
      D.next from command = Some to -> charge command + credit to <= credit from + grant from command) ->
  D.run_checked s word = Some after ->
  sum_by charge word + credit after <= credit s + allocated_in grant s word.
Proof.
  revert s. induction word as [|command rest IH]; intros s Account Run; cbn [D.run_checked] in Run.
  - injection Run as <-. cbn. lia.
  - destruct (D.next s command) as [middle|] eqn:Step; cbn [D.then_check] in Run; [|discriminate].
    assert (Current := Account command (or_introl eq_refl) s middle Step).
    assert (Future : sum_by charge rest + credit after <= credit middle + allocated_in grant middle rest).
    { eapply IH; [|exact Run]. intros c Present; apply Account; now right. }
    cbn [sum_by allocated_in]. rewrite Step. lia.
Qed.

Theorem direct_run_spawns_within_credit s word after parent :
  D.run_checked s word = Some after ->
  children_spawned_by parent word + credit_at after parent <=
  credit_at s parent + allocated_in (fun prior => spawn_grant prior parent) s word.
Proof.
  unfold children_spawned_by.
  apply (run_budget (fun state => credit_at state parent) (spawn_charge parent)
    (fun state => spawn_grant state parent)).
  intros command _ prior next.
  apply accepted_step_spends_spawn_credit.
Qed.

Lemma no_grants_without_begin s word after parent :
  D.run_checked s word = Some after ->
  ~ In parent (G.births word) ->
  allocated_in (fun prior => spawn_grant prior parent) s word = 0.
Proof.
  revert s. induction word as [|command rest IH]; intros s Run Fresh; [reflexivity|].
  cbn [D.run_checked] in Run. destruct (D.next s command) as [middle|] eqn:Step; [|discriminate].
  cbn [D.then_check] in Run. unfold G.births in Fresh. cbn [flat_map] in Fresh.
  assert (Head : ~ In parent (G.birth command)).
  { intro Member. apply Fresh, in_or_app. now left. }
  assert (Tail : ~ In parent (G.births rest)).
  { intro Member. apply Fresh, in_or_app. now right. }
  cbn [allocated_in]. rewrite Step, (IH _ Run Tail).
  destruct command; cbn [G.birth spawn_grant] in *; try reflexivity.
  destruct (generation =? parent) eqn:IsParent; [|reflexivity].
  apply Nat.eqb_eq in IsParent as ->. exfalso. apply Head. now left.
Qed.

Lemma accepted_run_without_rebirth s word after generation :
  D.run_checked s word = Some after ->
  In generation (D.used_generations s) ->
  ~ In generation (G.births word).
Proof.
  revert s. induction word as [|command rest IH]; intros s Run Already Reborn; [contradiction|].
  cbn [D.run_checked] in Run. destruct (D.next s command) as [middle|] eqn:Step; [|discriminate].
  cbn [D.then_check] in Run.
  pose proof (G.accepted_direct_step_projects_generation_observation _ _ _ Step) as [History [Fresh _]].
  unfold G.births in Reborn. cbn [flat_map] in Reborn.
  apply in_app_or in Reborn as [Head|Tail].
  - destruct command; try contradiction. cbn [G.birth In] in Head.
    destruct Head as [<-|Falsehood]; [exact (Fresh Already)|contradiction].
  - apply (IH _ Run); [rewrite History; apply in_or_app; now right|exact Tail].
Qed.

Lemma accepted_prefix_split s prefix suffix after :
  D.run_checked s (prefix ++ suffix) = Some after ->
  exists middle, D.run_checked s prefix = Some middle /\ D.run_checked middle suffix = Some after.
Proof.
  revert s. induction prefix as [|command rest IH]; intros s Run.
  - exists s. cbn in *. auto.
  - cbn [app D.run_checked] in Run.
    destruct (D.next s command) as [step|] eqn:Step; [|discriminate].
    cbn [D.then_check] in Run. destruct (IH _ Run) as (middle & Prefix & Suffix).
    exists middle. split; [cbn [D.run_checked]; now rewrite Step|exact Suffix].
Qed.

Lemma sum_by_append {A} (weight : A -> nat) first rest :
  sum_by weight (first ++ rest) = sum_by weight first + sum_by weight rest.
Proof. induction first; cbn [app sum_by]; lia. Qed.

(** An exact Begin funds the whole lifetime of that generation. Its identifier
    cannot already have had a child in the prefix or buy more credit in the suffix. *)
Theorem direct_run_spawns_bounded_by_parent_declaration prefix suffix owner parent captured after prior instance row :
  D.run_checked D.initial (prefix ++ D.Begin owner parent captured :: suffix) = Some after ->
  D.run_checked D.initial prefix = Some prior ->
  D.get (D.instances prior) owner = Some instance ->
  D.definition_of prior instance = Some row ->
  children_spawned_by parent (prefix ++ D.Begin owner parent captured :: suffix) <= D.max_effects row.
Proof.
  intros Run Pre Instance Declared.
  apply accepted_prefix_split in Run as (middle & Prefix & Run).
  rewrite Pre in Prefix. injection Prefix as <-.
  cbn [D.run_checked] in Run.
  destruct (D.next prior (D.Begin owner parent captured)) as [started|] eqn:Begin; [|discriminate].
  cbn [D.then_check] in Run.
  pose proof (G.accepted_direct_step_projects_generation_observation _ _ _ Begin) as [History [Fresh _]].
  assert (NotEarlier : ~ In parent (G.births prefix)).
  { intro Earlier. apply Fresh.
    pose proof (G.accepted_run_records_each_begin_exactly_once _ _ _ Pre) as [PreHistory _].
    rewrite PreHistory. apply in_or_app. left. exact (proj1 (in_rev _ _) Earlier). }
  pose proof (no_grants_without_begin _ _ _ _ Pre NotEarlier) as NoEarlyFunds.
  pose proof (direct_run_spawns_within_credit _ _ _ parent Pre) as Earlier.
  rewrite NoEarlyFunds in Earlier. change (credit_at D.initial parent) with 0 in Earlier.
  assert (AliveHistory : In parent (D.used_generations started)).
  { rewrite History. cbn [G.birth app]. now left. }
  pose proof (accepted_run_without_rebirth _ _ _ _ Run AliveHistory) as NoLaterBegin.
  pose proof (no_grants_without_begin _ _ _ _ Run NoLaterBegin) as NoLaterFunds.
  pose proof (direct_run_spawns_within_credit _ _ _ parent Run) as Later.
  rewrite NoLaterFunds in Later.
  pose proof (accepted_step_spends_spawn_credit _ _ _ parent Begin) as NewCredit.
  cbn [spawn_charge spawn_grant] in NewCredit. rewrite Nat.eqb_refl, Instance, Declared in NewCredit.
  cbn [or_zero] in NewCredit.
  unfold children_spawned_by in *. rewrite sum_by_append. cbn [sum_by spawn_charge]. lia.
Qed.

Definition child_allocation command :=
  match command with D.Spawn _ _ _ _ => 1 | _ => 0 end.

Definition declared_budget s command :=
  match command with D.Begin _ parent _ => spawn_grant s parent command | _ => 0 end.

Lemma sum_by_add {A} (f g : A -> nat) entries :
  sum_by (fun key => f key + g key) entries = sum_by f entries + sum_by g entries.
Proof. induction entries; cbn [sum_by]; lia. Qed.

Lemma sum_by_le {A} (f g : A -> nat) entries :
  (forall key, In key entries -> f key <= g key) ->
  sum_by f entries <= sum_by g entries.
Proof.
  induction entries as [|key rest IH]; intro Bound; [reflexivity|].
  cbn [sum_by]. apply Nat.add_le_mono.
  - apply Bound; now left.
  - apply IH; intros entry Here; apply Bound; now right.
Qed.

Lemma sum_by_zero {A} (entries : list A) : sum_by (fun _ => 0) entries = 0.
Proof. induction entries; cbn [sum_by]; lia. Qed.

Lemma conditional_weight keys target amount :
  NoDup keys ->
  sum_by (fun key => if target =? key then amount else 0) keys =
  if D.member target keys then amount else 0.
Proof.
  intro Unique. induction Unique as [|key rest NotPresent _ IH]; [reflexivity|].
  cbn [sum_by D.member existsb]. rewrite IH.
  destruct (target =? key) eqn:Match; cbn [orb].
  - apply Nat.eqb_eq in Match as ->. apply D.member_false_spec in NotPresent.
    unfold D.member in *. rewrite NotPresent. lia.
  - reflexivity.
Qed.

Definition parent_ids command :=
  match command with
  | D.Spawn parent _ _ _ | D.Begin _ parent _ => [parent]
  | _ => []
  end.

Lemma aggregate_step_budget s command after parents :
  NoDup parents -> incl (parent_ids command) parents ->
  D.next s command = Some after ->
  child_allocation command + sum_by (credit_at after) parents <=
  sum_by (credit_at s) parents + declared_budget s command.
Proof.
  intros Unique Covers Step.
  pose proof (sum_by_le
    (fun parent => spawn_charge parent command + credit_at after parent)
    (fun parent => credit_at s parent + spawn_grant s parent command)
    parents (fun parent _ => accepted_step_spends_spawn_credit _ _ _ parent Step)) as Budget.
  rewrite !sum_by_add in Budget.
  destruct command; cbn [child_allocation declared_budget parent_ids spawn_charge spawn_grant] in *;
    rewrite ?sum_by_zero in Budget; try lia.
  - rewrite conditional_weight in Budget by exact Unique.
    assert (Here : In generation parents) by (apply Covers; now left).
    assert (Found : D.member generation parents = true) by now apply D.member_spec.
    rewrite Found in Budget. now rewrite Nat.eqb_refl.
  - rewrite conditional_weight in Budget by exact Unique.
    assert (Here : In generation parents) by (apply Covers; now left).
    assert (Found : D.member generation parents = true) by now apply D.member_spec.
    now rewrite Found in Budget.
Qed.

(** Global bound with each actual Begin weighted by its checked declaration,
    rather than by a guessed catalog-wide constant. *)
Theorem direct_trace_total_children_within_allocated_budgets word after :
  D.run_checked D.initial word = Some after ->
  sum_by child_allocation word <= allocated_in declared_budget D.initial word.
Proof.
  intro Run. set (parents := nodup Nat.eq_dec (flat_map parent_ids word)).
  assert (Unique : NoDup parents) by (unfold parents; apply NoDup_nodup).
  assert (Covers : forall command, In command word -> incl (parent_ids command) parents).
  { intros command Present parent InCommand. unfold parents. apply nodup_In, in_flat_map.
    exists command. auto. }
  pose proof (run_budget (fun s => sum_by (credit_at s) parents) child_allocation
    declared_budget D.initial word after
    (fun c Present => fun s next => aggregate_step_budget s c next parents Unique (Covers c Present))
    Run) as Bound.
  cbv beta in Bound.
  change (sum_by (credit_at D.initial) parents) with (sum_by (fun _ : nat => 0) parents) in Bound.
  rewrite (sum_by_zero parents) in Bound. lia.
Qed.

Theorem accepted_spawn_uses_declared_edge s parent child child_component slot after :
  D.next s (D.Spawn parent child child_component slot) = Some after ->
  exists e instance declaration child_declaration,
    D.episode_at s parent = Some e /\
    D.instance_of s e = Some instance /\
    D.definition_of s instance = Some declaration /\
    D.get (D.declarations s) child_component = Some child_declaration /\
    D.debited e = true /\ In child_component (D.children declaration) /\
    slot = D.spawn_slot e /\
    ~ In child (D.used_instances s) /\
    D.get (D.instances after) child = Some (D.new_instance child_component (D.AtSpawn parent slot)).
Proof.
  intros Accepted. pose proof (D.spawn_retains_scope_slot _ _ _ _ _ _ Accepted) as Placement.
  cbn [D.next] in Accepted. destruct (D.active_batch (D.routing_state s)); [discriminate|].
  cbn [D.ordinary_next] in Accepted.
  destruct (D.episode_at s parent) as [e|] eqn:Parent; cbn [D.then_check] in Accepted; [|discriminate].
  unfold D.spawn_child, D.episode_definition in Accepted.
  destruct (D.get (D.instances s) (D.owner_instance e)) as [instance|] eqn:Owner; cbn [D.then_check] in Accepted; [|discriminate].
  destruct (D.definition_of s instance) as [row|] eqn:Declaration; cbn [D.then_check] in Accepted; [|discriminate].
  apply D.guarded_accept in Accepted as [Guard _].
  rewrite !andb_true_iff in Guard. destruct Guard as [[[[[_ Frame] Declares] Catalog] Fresh] Slot].
  unfold D.has in Catalog. destruct (D.get (D.declarations s) child_component) as [child_row|]; [|discriminate].
  apply D.member_spec in Declares. apply Nat.eqb_eq in Slot.
  apply negb_true_iff, D.member_false_spec in Fresh.
  exists e, instance, row, child_row. unfold D.instance_of. repeat split; auto.
Qed.

Theorem accepted_spawn_strictly_increases_catalog_rank s parent child child_component slot after rank :
  Rank.rank_edge (D.declarations s) rank ->
  D.next s (D.Spawn parent child child_component slot) = Some after ->
  exists e instance,
    D.episode_at s parent = Some e /\ D.instance_of s e = Some instance /\
    rank (D.component instance) < rank child_component.
Proof.
  intros Ranked Step. apply accepted_spawn_uses_declared_edge in Step
    as (e & owner & row & child_row & Located & Instance & Declared & ChildDeclared & _ & Allowed & _).
  exists e, owner. split; [exact Located|]. split; [exact Instance|].
  unfold D.definition_of in Declared.
  apply Ranked.
  - apply (in_map fst) with (x := (D.component owner, row)). now apply D.get_recorded.
  - apply (in_map fst) with (x := (child_component, child_row)). now apply D.get_recorded.
  - unfold Realm.edges. rewrite Declared, ChildDeclared.
    apply D.member_spec in Allowed. now rewrite Allowed.
Qed.

End SpawnBudget.
Print Assumptions SpawnBudget.direct_run_spawns_bounded_by_parent_declaration.
Print Assumptions SpawnBudget.direct_trace_total_children_within_allocated_budgets.
Print Assumptions SpawnBudget.accepted_spawn_strictly_increases_catalog_rank.
