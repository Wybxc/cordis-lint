(** Reachable direct tables keep both directions of the instance/episode
    link. An episode key cannot be retargeted to a different instance. *)
From Stdlib Require Import List Bool PeanoNat Permutation.
Require DirectLifecycle DirectGenerationBudget DirectTableDomain.
Import ListNotations.

Module Ownership.
Module D := DirectLifecycle.DirectReplay.
Module G := DirectGenerationBudget.DirectBudget.
Module K := DirectTableDomain.DirectTableKeys.

Definition pointer table instance := D.then_check (D.get table instance) D.current_generation.
Definition owner table generation := option_map D.owner_instance (D.get table generation).
Definition current_pointer s := pointer (D.instances s).
Definition episode_owner s := owner (D.episodes s).
Definition allocated {A} (table : D.Map A) history :=
  forall key row, D.get table key = Some row -> In key history.
Definition exact_links instances episodes := forall i g,
  pointer instances i = Some g <-> owner episodes g = Some i.
Record invariant s : Prop := {
  instance_history : allocated (D.instances s) (D.used_instances s);
  generation_history : allocated (D.episodes s) (D.used_generations s);
  ownership_exact : exact_links (D.instances s) (D.episodes s)
}.

Lemma put_get {A} (table : D.Map A) inserted row requested :
  D.get (D.put table inserted row) requested = if inserted =? requested then Some row else D.get table requested.
Proof.
  destruct (inserted =? requested) eqn:Same.
  - apply Nat.eqb_eq in Same as ->. apply D.get_put_same.
  - apply Nat.eqb_neq in Same. now rewrite G.B.get_put_other by congruence.
Qed.

Lemma drop_get {A} (table : D.Map A) removed requested :
  D.get (D.drop table removed) requested = if removed =? requested then None else D.get table requested.
Proof.
  destruct (removed =? requested) eqn:Same.
  - apply Nat.eqb_eq in Same as ->. apply D.get_drop_same.
  - apply Nat.eqb_neq in Same. now apply G.looked_up_drop_preserves_other.
Qed.

Lemma lookup_map_values {A B} (f : nat -> A -> B) (table : D.Map A) key :
  D.get (map (fun '(id, row) => (id, f id row)) table) key =
  option_map (f key) (D.get table key).
Proof.
  unfold D.get. induction table as [|[id row] rest IH]; cbn [map find fst snd option_map]; [reflexivity|].
  destruct (key =? id) eqn:Same; [|exact IH]. apply Nat.eqb_eq in Same as ->. reflexivity.
Qed.

Lemma allocated_put {A} (table : D.Map A) history next key (row : A) :
  allocated table history -> incl history next -> In key next -> allocated (D.put table key row) next.
Proof.
  intros Prior History Born requested value. rewrite put_get. destruct (key =? requested) eqn:Same.
  - apply Nat.eqb_eq in Same as ->. auto.
  - intro Found. apply History. eapply Prior; eassumption.
Qed.

Lemma allocated_drop {A} (table : D.Map A) history key :
  allocated table history -> allocated (D.drop table key) history.
Proof.
  intros Prior requested value. rewrite drop_get. destruct (key =? requested); [discriminate|apply Prior].
Qed.

Lemma allocated_map {A B} (f : nat -> A -> B) (table : D.Map A) history :
  allocated table history -> allocated (map (fun '(id, row) => (id, f id row)) table) history.
Proof.
  intros Prior requested value. rewrite lookup_map_values. destruct (D.get table requested) eqn:Found;
    [intros _; eapply Prior; eassumption|discriminate].
Qed.

Lemma pointer_put table i x q :
  pointer (D.put table i x) q = if i =? q then D.current_generation x else pointer table q.
Proof. unfold pointer. rewrite put_get. now destruct (i =? q). Qed.
Lemma pointer_drop table i q :
  pointer (D.drop table i) q = if i =? q then None else pointer table q.
Proof. unfold pointer. rewrite drop_get. now destruct (i =? q). Qed.
Lemma owner_put table g e q :
  owner (D.put table g e) q = if g =? q then Some (D.owner_instance e) else owner table q.
Proof. unfold owner. rewrite put_get. now destruct (g =? q). Qed.
Lemma owner_drop table g q :
  owner (D.drop table g) q = if g =? q then None else owner table q.
Proof. unfold owner. rewrite drop_get. now destruct (g =? q). Qed.

Lemma set_same_pointer s i before after : invariant s -> D.get (D.instances s) i = Some before ->
  D.current_generation before = D.current_generation after -> invariant (D.set_instance s i after).
Proof.
  intros [Instances Episodes Links] Lookup Stable. constructor; cbn [D.set_instance D.with_instances D.instances
    D.episodes D.used_instances D.used_generations].
  - eapply allocated_put; [exact Instances|apply incl_refl|]. eapply Instances; eassumption.
  - exact Episodes.
  - intros q g. rewrite pointer_put. destruct (i =? q) eqn:Same; [|apply Links].
    apply Nat.eqb_eq in Same as ->. specialize (Links q g). unfold pointer in Links. rewrite Lookup in Links. cbn [D.then_check] in Links. now rewrite Stable in Links.
Qed.

Lemma same_owner_preserves_links instances episodes g before after :
  exact_links instances episodes -> D.get episodes g = Some before ->
  D.owner_instance before = D.owner_instance after -> exact_links instances (D.put episodes g after).
Proof.
  intros Links Lookup Stable q n. rewrite owner_put. destruct (g =? n) eqn:Same; [|apply Links].
  apply Nat.eqb_eq in Same as ->. specialize (Links q n). unfold owner in Links. rewrite Lookup in Links. cbn [option_map] in Links. now rewrite Stable in Links.
Qed.

Lemma set_same_owner s g before after : invariant s -> D.episode_at s g = Some before ->
  D.owner_instance before = D.owner_instance after -> invariant (D.set_episode s g after).
Proof.
  intros [Instances Episodes Links] Lookup Stable. constructor; cbn [D.set_episode D.with_episodes D.instances
    D.episodes D.used_instances D.used_generations].
  - exact Instances.
  - eapply allocated_put; [exact Episodes|apply incl_refl|]. eapply Episodes; eassumption.
  - eapply same_owner_preserves_links; eassumption.
Qed.

Lemma add_token_same_owner s g before after token : invariant s -> D.episode_at s g = Some before ->
  D.owner_instance before = D.owner_instance after -> invariant (D.add_token s g after token).
Proof.
  intros Inv Lookup Stable.
  destruct (set_same_owner _ _ _ _ Inv Lookup Stable). constructor; assumption.
Qed.

Lemma add_inactive_instance s i x : invariant s -> ~ In i (D.used_instances s) ->
  D.current_generation x = None -> invariant (D.add_instance s i x).
Proof.
  intros [Instances Episodes Links] Fresh NoCurrent. constructor;
    cbn [D.add_instance D.instances D.episodes D.used_instances D.used_generations].
  - eapply allocated_put; [exact Instances| |now left]. intros key InHistory. now right.
  - exact Episodes.
  - intros q g. rewrite pointer_put. destruct (i =? q) eqn:Same; [|apply Links].
    apply Nat.eqb_eq in Same as ->. specialize (Links q g).
    assert (Absent : D.get (D.instances s) q = None).
    { destruct (D.get (D.instances s) q) eqn:Found; [|reflexivity]. exfalso; apply Fresh. eapply Instances; eassumption. }
    unfold pointer in Links. rewrite Absent in Links. now rewrite NoCurrent.
Qed.

Lemma begin_sets_both_links s i g x e :
  invariant s -> D.has (D.instances s) i = true -> current_pointer s i = None ->
  ~ In g (D.used_generations s) -> D.current_generation x = Some g -> D.owner_instance e = i ->
  invariant (D.add_episode s i g x e).
Proof.
  intros [Instances Episodes Links] Located Idle Fresh Points Owns. constructor;
    cbn [D.add_episode D.instances D.episodes D.used_instances D.used_generations].
  - eapply allocated_put; [exact Instances|apply incl_refl|].
    unfold D.has in Located. destruct (D.get (D.instances s) i) eqn:Found; [|discriminate]. eapply Instances; eassumption.
  - eapply allocated_put; [exact Episodes| |now left]. intros key InHistory. now right.
  - assert (Absent : episode_owner s g = None).
    { unfold episode_owner, owner. destruct (D.get (D.episodes s) g) eqn:Found; [|reflexivity].
      exfalso; apply Fresh. eapply Episodes; eassumption. }
    unfold current_pointer in Idle. unfold episode_owner in Absent.
    intros q n. rewrite pointer_put, owner_put, Points, Owns.
    destruct (i =? q) eqn:At, (g =? n) eqn:There; try apply Links.
    + apply Nat.eqb_eq in At as ->. apply Nat.eqb_eq in There as ->. tauto.
    + apply Nat.eqb_eq in At as ->. apply Nat.eqb_neq in There.
      specialize (Links q n). rewrite Idle in Links. split; [congruence|intros Other; apply Links in Other; discriminate].
    + apply Nat.eqb_neq in At. apply Nat.eqb_eq in There as ->.
      specialize (Links q n). rewrite Absent in Links. split; [intros Other; apply Links in Other; discriminate|congruence].
Qed.

Lemma finish_removes_both_links s g e x : invariant s -> D.episode_at s g = Some e ->
  D.instance_of s e = Some x ->
  invariant (D.set_instance (D.with_episodes s (D.drop (D.episodes s) g)) (D.owner_instance e)
    (D.instance_update x (D.is_wanted x) None (D.failed_view x))).
Proof.
  intros [Instances Episodes Links] Found Located. unfold D.episode_at in Found. constructor; cbn [D.set_instance D.with_instances
    D.with_episodes D.instances D.episodes D.used_instances D.used_generations].
  - eapply allocated_put; [exact Instances|apply incl_refl|]. eapply Instances; eassumption.
  - now apply allocated_drop.
  - assert (Owns : owner (D.episodes s) g = Some (D.owner_instance e)) by (unfold owner; now rewrite Found).
    assert (Points : pointer (D.instances s) (D.owner_instance e) = Some g) by (now apply Links).
    intros q n. rewrite pointer_put, owner_drop. cbn [D.current_generation D.instance_update].
    destruct (D.owner_instance e =? q) eqn:At, (g =? n) eqn:There; try apply Links; try solve [split; discriminate].
    + apply Nat.eqb_eq in At as <-. apply Nat.eqb_neq in There. specialize (Links (D.owner_instance e) n).
      rewrite Points in Links. split; [discriminate|intros Other; apply Links in Other; congruence].
    + apply Nat.eqb_neq in At. apply Nat.eqb_eq in There as <-. specialize (Links q g).
      rewrite Owns in Links. split; [intros Wrong; apply Links in Wrong; congruence|discriminate].
Qed.

Lemma remove_inactive_instance s i x : invariant s -> D.get (D.instances s) i = Some x ->
  D.current_generation x = None -> invariant (D.with_instances s (D.drop (D.instances s) i)).
Proof.
  intros [Instances Episodes Links] Located NoCurrent. constructor;
    cbn [D.with_instances D.instances D.episodes D.used_instances D.used_generations].
  - now apply allocated_drop.
  - exact Episodes.
  - intros q n. rewrite pointer_drop. destruct (i =? q) eqn:Same; [|apply Links].
    apply Nat.eqb_eq in Same as ->. specialize (Links q n). unfold pointer at 1 in Links.
    rewrite Located in Links. cbn [D.then_check] in Links. now rewrite NoCurrent in Links.
Qed.

Lemma close_preserves_both_links s members : invariant s -> invariant (D.close_batch s members).
Proof.
  intros [Instances Episodes Links]. unfold D.close_batch. constructor;
    cbn [D.with_instances D.with_episodes D.instances D.episodes D.used_instances D.used_generations].
  - now apply allocated_map.
  - now apply allocated_map.
  - intros q g. unfold pointer, owner. rewrite !lookup_map_values.
    replace (D.then_check _ D.current_generation) with (pointer (D.instances s) q).
    2:{ unfold pointer. destruct (D.get (D.instances s) q) as [x|]; [|reflexivity].
        cbn [option_map D.then_check].
        destruct (D.parent_generation x) as [parent|]; [destruct (D.member parent members)|]; reflexivity. }
    replace (option_map _ (option_map _ _)) with (owner (D.episodes s) g).
    2:{ unfold owner. destruct (D.get (D.episodes s) g) as [e|]; [|reflexivity].
        destruct (D.member g members); reflexivity. }
    apply Links.
Qed.

Lemma invariant_frames s after : invariant s ->
  D.instances after = D.instances s -> D.episodes after = D.episodes s ->
  D.used_instances after = D.used_instances s -> D.used_generations after = D.used_generations s ->
  invariant after.
Proof.
  intros [Instances Episodes Links] Rows Generations Is Gs.
  constructor; now rewrite ?Rows, ?Generations, ?Is, ?Gs.
Qed.

Lemma routing_preserves_invariant s routes : invariant s -> invariant (D.with_routing s routes).
Proof. intro Stable. eapply invariant_frames; [exact Stable|reflexivity|reflexivity|reflexivity|reflexivity]. Qed.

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

Local Ltac expose_nonclose s Step :=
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

Theorem accepted_step_preserves_exact_ownership s command after :
  D.next s command = Some after -> invariant s -> invariant after.
Proof.
  intros Step Inv. destruct command; try solve [
    apply D.atomic_close_checks_exact_tree in Step as [_ ->]; now apply close_preserves_both_links].
  all: expose_nonclose s Step.
  all: try apply routing_preserves_invariant.
  all: try solve [eapply invariant_frames; [exact Inv|reflexivity|reflexivity|reflexivity|reflexivity]].
  all: try solve [eapply set_same_pointer; [eassumption|eassumption|reflexivity]].
  all: try solve [eapply set_same_owner; [eassumption|eassumption|reflexivity]].
  all: try solve [eapply add_token_same_owner; [eassumption|eassumption|reflexivity]].
  all: try solve [eapply finish_removes_both_links; eassumption].
  - eapply add_inactive_instance; [exact Inv| |reflexivity].
    apply D.member_false_spec, negb_true_iff. rewrite !andb_true_iff in Guard. tauto.
  - eapply set_same_owner.
    + eapply set_same_pointer; [exact Inv|eassumption|]. cbn [D.instance_update D.current_generation]. assumption.
    + eassumption.
    + reflexivity.
  - eapply set_same_pointer; [exact Inv|eassumption|]. cbn [D.instance_update D.current_generation]. assumption.
  - eapply set_same_pointer; [exact Inv|eassumption|]. cbn [D.instance_update D.current_generation]. assumption.
  - eapply begin_sets_both_links; [exact Inv| | | |reflexivity|reflexivity].
    + unfold D.has. now rewrite Heqo.
    + unfold current_pointer, pointer. rewrite Heqo. cbn [D.then_check].
      rewrite !andb_true_iff in Guard. destruct Guard as [[[Fresh Valid] Match] Inherited].
      unfold D.new_attempt in Valid.
      destruct (D.current_generation i); [now rewrite andb_false_r in Valid|reflexivity].
    + apply D.member_false_spec, negb_true_iff. rewrite !andb_true_iff in Guard. tauto.
  - eapply add_inactive_instance; [| |reflexivity].
    + eapply set_same_owner; [exact Inv|eassumption|reflexivity].
    + apply D.member_false_spec, negb_true_iff. rewrite !andb_true_iff in Guard. tauto.
  - eapply remove_inactive_instance; [exact Inv|eassumption|].
    apply andb_true_iff in Guard as [_ Idle]. now destruct (D.current_generation i).
Qed.

Theorem accepted_run_preserves_exact_ownership s word after :
  D.run_checked s word = Some after -> invariant s -> invariant after.
Proof.
  revert s. induction word as [|command rest IH]; intros s Run Inv; cbn [D.run_checked] in Run.
  - injection Run as <-. exact Inv.
  - destruct (D.next s command) as [middle|] eqn:Step; [|discriminate].
    cbn [D.then_check] in Run. apply (IH _ Run).
    exact (accepted_step_preserves_exact_ownership _ _ _ Step Inv).
Qed.

Theorem accepted_run_has_exact_ownership word after :
  D.run_checked D.initial word = Some after -> invariant after.
Proof.
  intro Run. apply (accepted_run_preserves_exact_ownership _ _ _ Run). constructor;
    try solve [intros ? ?; discriminate]; intros i g; split; discriminate.
Qed.

Theorem pointer_has_exact_episode s instance row generation :
  invariant s -> D.get (D.instances s) instance = Some row -> D.current_generation row = Some generation ->
  exists episode, D.episode_at s generation = Some episode /\ D.owner_instance episode = instance.
Proof.
  intros Inv Located Current.
  assert (Points : pointer (D.instances s) instance = Some generation) by (unfold pointer; now rewrite Located).
  apply (proj1 (ownership_exact _ Inv instance generation)) in Points.
  unfold owner in Points. destruct (D.get (D.episodes s) generation) as [episode|] eqn:Found; [|discriminate].
  exists episode. cbn [option_map] in Points. split; [exact Found|congruence].
Qed.

Theorem episode_has_exact_pointer s generation episode :
  invariant s -> D.episode_at s generation = Some episode ->
  exists row, D.instance_of s episode = Some row /\ D.current_generation row = Some generation.
Proof.
  intros Inv Found. assert (Owns : owner (D.episodes s) generation = Some (D.owner_instance episode)).
  { unfold owner. unfold D.episode_at in Found. now rewrite Found. }
  apply (proj2 (ownership_exact _ Inv (D.owner_instance episode) generation)) in Owns.
  unfold pointer in Owns. destruct (D.get (D.instances s) (D.owner_instance episode)) as [row|] eqn:Located;
    [|discriminate]. exists row. split; [exact Located|exact Owns].
Qed.

Lemma unique_entry_in_table_is_exact_lookup {A} (table : D.Map A) id value :
  K.unique_keys table -> In (id, value) table -> D.get table id = Some value.
Proof.
  induction table as [|[key entry] rest IH]; cbn [In]; [contradiction|].
  intros Unique [At|Later].
  - injection At as -> ->. unfold D.get. cbn [find fst]. now rewrite Nat.eqb_refl.
  - unfold K.unique_keys in Unique. inversion Unique as [|head keys Fresh NoDupTail]; subst.
    assert (Different : id <> key).
    { intros ->. apply Fresh. exact (in_map fst rest (key, value) Later). }
    unfold D.get. cbn [find fst]. apply Nat.eqb_neq in Different. rewrite Different.
    exact (IH NoDupTail Later).
Qed.

Lemma current_child_in_lookup_tree s parent current :
  In current (D.child_episodes s parent) ->
  exists id x, In (id, x) (D.instances s) /\
    D.parent_generation x = Some parent /\ D.current_generation x = Some current.
Proof.
  unfold D.child_episodes, D.child_instances. intros Member.
  apply in_flat_map in Member as ([id x] & Listed & Current).
  apply filter_In in Listed as [Present Spawned]. cbn [snd] in Spawned, Current.
  destruct (D.parent_generation x) as [ancestor|] eqn:Parent; [|discriminate].
  apply Nat.eqb_eq in Spawned as ->.
  destruct (D.current_generation x) as [generation|] eqn:Episode; [|contradiction].
  destruct Current as [<-|[]]. now exists id, x.
Qed.

Lemma non_root_member_of_closing_tree_has_parent s fuel actor child :
  In child (D.closing_tree s fuel actor) -> child <> actor ->
  exists parent id row, In (id, row) (D.instances s) /\
    D.parent_generation row = Some parent /\ D.current_generation row = Some child.
Proof.
  revert actor. induction fuel as [|small IH]; intros actor; cbn [D.closing_tree In]; [tauto|].
  destruct (D.episode_at s actor) as [episode|]; [|cbn [In]; tauto].
  destruct (D.open_phase episode); [|cbn [In]; tauto].
  cbn [In]. intros [<-|Member] Different; [contradiction|].
  apply in_flat_map in Member as (descendant & Listed & InTree).
  destruct (Nat.eq_dec child descendant) as [->|Away].
  - exists actor. now apply current_child_in_lookup_tree.
  - exact (IH descendant InTree Away).
Qed.

Theorem a_root_generation_is_not_a_descendant_of_another_closing_tree
    s root row slot generation fuel actor :
  invariant s -> K.unique_keys (D.instances s) -> D.get (D.instances s) root = Some row ->
  D.placement row = D.AtRoot slot -> D.current_generation row = Some generation ->
  In generation (D.closing_tree s fuel actor) -> generation = actor.
Proof.
  intros Inv Unique Located Root Current Closed.
  destruct (Nat.eq_dec generation actor) as [Same|Different]; [exact Same|].
  destruct (non_root_member_of_closing_tree_has_parent _ _ _ _ Closed Different)
    as (parent & id & child & InTable & HasParent & Captured).
  pose proof (unique_entry_in_table_is_exact_lookup _ _ _ Unique InTable) as Recorded.
  destruct (pointer_has_exact_episode _ _ _ _ Inv Located Current) as (first & At & Owns).
  destruct (pointer_has_exact_episode _ _ _ _ Inv Recorded Captured) as (second & At' & Owns').
  assert (SameEpisode : first = second) by congruence. subst second.
  assert (SameRoot : root = id) by congruence. subst id.
  assert (SameRow : child = row) by congruence. subst child.
  unfold D.parent_generation in HasParent. now rewrite Root in HasParent.
Qed.

Theorem reachable_root_generation_close_is_its_own_actor word s after root row slot generation actor members :
  D.run_checked D.initial word = Some s -> D.get (D.instances s) root = Some row ->
  D.placement row = D.AtRoot slot -> D.current_generation row = Some generation ->
  D.next s (D.Close actor members) = Some after -> In generation members -> generation = actor.
Proof.
  intros Run Located Root Current Close Member.
  pose proof (accepted_run_has_exact_ownership _ _ Run) as Inv.
  pose proof (K.accepted_run_has_unique_keys _ _ Run) as [Unique _].
  apply D.atomic_close_checks_exact_tree in Close as [Exact _].
  eapply a_root_generation_is_not_a_descendant_of_another_closing_tree;
    [exact Inv|exact Unique|exact Located|exact Root|exact Current|].
  exact (Permutation_in generation Exact Member).
Qed.

Lemma close_batch_frames_pointers s members query :
  current_pointer (D.close_batch s members) query = current_pointer s query.
Proof.
  unfold current_pointer, pointer, D.close_batch. cbn [D.with_instances D.with_episodes D.instances].
  rewrite lookup_map_values. destruct (D.get (D.instances s) query) as [row|]; [|reflexivity].
  cbn [option_map D.then_check].
  destruct (D.parent_generation row) as [parent|]; [destruct (D.member parent members)|]; reflexivity.
Qed.

Lemma new_attempt_is_unoccupied x view :
  D.new_attempt x view = true -> D.current_generation x = None.
Proof. unfold D.new_attempt. destruct (D.current_generation x); now rewrite ?andb_false_r. Qed.

Theorem accepted_begin_requires_and_fills_empty_pointer s after id generation captured :
  D.next s (D.Begin id generation captured) = Some after ->
  current_pointer s id = None /\ current_pointer after id = Some generation.
Proof.
  intro Step. expose_nonclose s Step. split.
  - unfold current_pointer, pointer. rewrite Heqo. cbn [D.then_check].
    rewrite !andb_true_iff in Guard. apply new_attempt_is_unoccupied with (view := v). tauto.
  - unfold current_pointer. cbn [D.add_episode D.instances]. rewrite pointer_put, Nat.eqb_refl. reflexivity.
Qed.

Lemma pointer_is_allocated_instance s query g :
  invariant s -> current_pointer s query = Some g -> In query (D.used_instances s).
Proof.
  intros Inv Points. unfold current_pointer, pointer in Points.
  destruct (D.get (D.instances s) query) as [row|] eqn:Found; [|discriminate].
  eapply instance_history; eassumption.
Qed.

Theorem existing_pointer_can_clear_only_at_own_finish s command after query g :
  invariant s -> D.next s command = Some after -> current_pointer s query = Some g ->
  current_pointer after query = Some g \/ command = D.Finish g.
Proof.
  intros Inv Step Points. destruct command; try solve [
    apply D.atomic_close_checks_exact_tree in Step as [_ ->]; left; now rewrite close_batch_frames_pointers].
  all: expose_nonclose s Step.
  all: try solve [left; exact Points].
  all: unfold current_pointer in *;
    cbn [D.with_instances D.with_episodes D.set_instance D.set_episode D.add_instance D.add_episode D.instances];
    rewrite ?pointer_put, ?pointer_drop.
  all: try match goal with |- context [if ?target =? ?requested then _ else _] =>
    destruct (target =? requested) eqn:Same; [apply Nat.eqb_eq in Same; subst target|left; exact Points] end.
  all: try solve [left; unfold pointer in Points;
    match goal with At : D.get (D.instances ?origin) _ = Some _ |- _ => rewrite At in Points end;
    exact Points].
  all: try solve [left; unfold pointer in Points;
    match goal with At : D.get (D.instances _) _ = Some ?row,
                    Before : D.current_generation ?row = Some _ |- _ =>
      rewrite At in Points; cbn [D.then_check] in Points; now rewrite Before in Points end].
  - exfalso. eapply (proj1 (D.member_false_spec query (D.used_instances s))).
    + apply negb_true_iff. rewrite !andb_true_iff in Guard. tauto.
    + eapply pointer_is_allocated_instance; eassumption.
  - exfalso. unfold pointer in Points. rewrite Heqo in Points. cbn [D.then_check] in Points.
    congruence.
  - exfalso. unfold pointer in Points. rewrite Heqo in Points. cbn [D.then_check] in Points.
    apply andb_true_iff in Guard as [Guard _]. apply andb_true_iff in Guard as [Guard _].
    apply andb_true_iff in Guard as [_ New]. now apply new_attempt_is_unoccupied in New; congruence.
  - exfalso. eapply (proj1 (D.member_false_spec query (D.used_instances s))).
    + apply negb_true_iff. rewrite !andb_true_iff in Guard. tauto.
    + eapply pointer_is_allocated_instance; eassumption.
  - destruct (D.owner_instance e =? query) eqn:Same; [|left; exact Points].
    apply Nat.eqb_eq in Same as <-. left. unfold pointer in Points.
    match goal with Located : D.instance_of _ _ = Some _ |- _ => unfold D.instance_of in Located; now rewrite Located in Points end.
  - destruct (D.owner_instance e =? query) eqn:Same; [|left; exact Points].
    apply Nat.eqb_eq in Same as <-. right.
    pose proof (proj2 (ownership_exact _ Inv (D.owner_instance e) generation)) as Back.
    assert (Found : owner (D.episodes s) generation = Some (D.owner_instance e)).
    { unfold owner. match goal with At : D.episode_at _ _ = Some _ |- _ => unfold D.episode_at in At; now rewrite At end. }
    specialize (Back Found). congruence.
  - exfalso. unfold pointer in Points. rewrite Heqo in Points. cbn [D.then_check] in Points.
    apply andb_true_iff in Guard as [_ Idle]. now rewrite Points in Idle.
Qed.

Theorem existing_pointer_survives_or_its_finish_occurs s word after id generation :
  invariant s -> D.run_checked s word = Some after -> current_pointer s id = Some generation ->
  current_pointer after id = Some generation \/ In (D.Finish generation) word.
Proof.
  revert s. induction word as [|command rest IH]; intros s Inv Run Points; cbn [D.run_checked] in Run.
  - injection Run as <-. now left.
  - destruct (D.next s command) as [middle|] eqn:Step; [|discriminate]. cbn [D.then_check] in Run.
    destruct (existing_pointer_can_clear_only_at_own_finish _ _ _ _ _ Inv Step Points) as [Still|Finished].
    + destruct (IH middle (accepted_step_preserves_exact_ownership _ _ _ Step Inv) Run Still) as [PointsAfter|Member].
      * now left.
      * right. now right.
    + right. left. exact Finished.
Qed.

Theorem successive_accepted_begins_require_their_exact_finish
    s first middle after id old_generation new_generation old_view new_view between :
  invariant s ->
  D.next s (D.Begin id old_generation old_view) = Some first ->
  D.run_checked first between = Some middle ->
  D.next middle (D.Begin id new_generation new_view) = Some after ->
  In (D.Finish old_generation) between.
Proof.
  intros Inv Start Word Again.
  pose proof (accepted_step_preserves_exact_ownership _ _ _ Start Inv) as NextInv.
  apply accepted_begin_requires_and_fills_empty_pointer in Start as [_ Point].
  apply accepted_begin_requires_and_fills_empty_pointer in Again as [Idle _].
  destruct (existing_pointer_survives_or_its_finish_occurs _ _ _ _ _ NextInv Word Point); congruence.
Qed.

(** Finishing an episode consumes an earlier retirement mark. This uses
    the direct checker’s actual ordered phase changes, including startup
    episodes closed before they ever publish. *)
Lemma open_generation_step_stays_open_or_is_marked s command after generation :
  G.observation s command after -> G.open_value (G.phase_at s generation) ->
  G.open_value (G.phase_at after generation) \/ In generation (G.marked G.Retirement command).
Proof.
  intros [_ [Allowed Phases]] Open. rewrite Phases.
  destruct command; cbn [G.admitted_phase G.advance_phase G.marked]; try solve [now left].
  - left. unfold G.phase_write. destruct (generation0 =? generation); [now left|exact Open].
  - left. unfold G.phase_write. destruct (generation0 =? generation); [right; now left|exact Open].
  - left. unfold G.phase_write. destruct (generation0 =? generation); [right; now right|exact Open].
  - destruct (D.member generation newly_closed) eqn:Marked; [right|now left].
    now apply D.member_spec.
  - left. unfold G.phase_write. destruct (generation0 =? generation) eqn:Same; [|exact Open].
    apply Nat.eqb_eq in Same as ->. cbn [G.admitted_phase] in Allowed.
    unfold G.open_value in Open. destruct Open as [Open|[Open|Open]]; congruence.
  - left. unfold G.phase_write. destruct (generation0 =? generation) eqn:Same; [|exact Open].
    apply Nat.eqb_eq in Same as ->. cbn [G.admitted_phase] in Allowed.
    unfold G.open_value in Open. destruct Open as [Open|[Open|Open]]; congruence.
Qed.

Theorem begun_generation_finish_has_first_accepted_close s word after generation :
  D.run_checked s word = Some after -> G.open_value (G.phase_at s generation) ->
  In (D.Finish generation) word ->
  exists prefix actor members before_close after_close rest,
    word = prefix ++ D.Close actor members :: rest /\
    D.run_checked s prefix = Some before_close /\
    D.next before_close (D.Close actor members) = Some after_close /\
    In generation members /\ In (D.Finish generation) rest /\
    ~ In (D.Finish generation) prefix.
Proof.
  revert s. induction word as [|command tail IH]; intros s Run Open Finish; [contradiction|].
  cbn [D.run_checked] in Run.
  destruct (D.next s command) as [middle|] eqn:Step; [|discriminate]. cbn [D.then_check] in Run.
  pose proof (G.accepted_direct_step_projects_generation_observation _ _ _ Step) as Observed.
  assert (CannotFinish : command <> D.Finish generation).
  { intros ->. destruct Observed as [_ [Cleaning _]]. cbn [G.admitted_phase] in Cleaning.
    unfold G.open_value in Open. destruct Open as [Open|[Open|Open]]; congruence. }
  destruct Finish as [Now|Later]; [contradiction|].
  destruct (open_generation_step_stays_open_or_is_marked _ _ _ _ Observed Open) as [Still|Marks].
  - destruct (IH middle Run Still Later) as (prefix & actor & members & before & after' & rest &
      Word & Before & Close & Marked & Finished & NoEarlierFinish).
    exists (command :: prefix), actor, members, before, after', rest.
    cbn [app D.run_checked]. rewrite Step. cbn [D.then_check]. repeat split; try assumption.
    + now rewrite Word.
    + intros [Earlier|Earlier]; [contradiction|now apply NoEarlierFinish].
  - destruct command; cbn [G.marked In] in Marks; try contradiction.
    exists [], generation0, newly_closed, s, middle, tail. cbn [app D.run_checked].
    repeat split; try assumption. cbn [In]; tauto.
Qed.

Theorem begun_generation_finish_has_earlier_accepted_close s word after generation :
  D.run_checked s word = Some after -> G.open_value (G.phase_at s generation) ->
  In (D.Finish generation) word ->
  exists prefix actor members before_close after_close rest,
    word = prefix ++ D.Close actor members :: rest /\
    D.run_checked s prefix = Some before_close /\
    D.next before_close (D.Close actor members) = Some after_close /\
    In generation members /\ In (D.Finish generation) rest.
Proof.
  intros Run Open Finish.
  destruct (begun_generation_finish_has_first_accepted_close _ _ _ _ Run Open Finish)
    as (prefix & actor & members & before & after' & rest & Word & Before & Close & Marked & Later & _).
  exists prefix, actor, members, before, after', rest. auto.
Qed.

Theorem successive_accepted_begins_have_an_earlier_retirement_mark
    s first middle after id old_generation new_generation old_view new_view between :
  invariant s ->
  D.next s (D.Begin id old_generation old_view) = Some first ->
  D.run_checked first between = Some middle ->
  D.next middle (D.Begin id new_generation new_view) = Some after ->
  exists prefix actor members before_close after_close rest,
    between = prefix ++ D.Close actor members :: rest /\
    D.run_checked first prefix = Some before_close /\
    D.next before_close (D.Close actor members) = Some after_close /\
    In old_generation members /\ In (D.Finish old_generation) rest.
Proof.
  intros Inv Begin Between Again.
  pose proof (successive_accepted_begins_require_their_exact_finish _ _ _ _ _ _ _ _ _ _ Inv Begin Between Again) as Finish.
  pose proof (G.accepted_direct_step_projects_generation_observation _ _ _ Begin) as [_ [_ Phases]].
  apply (begun_generation_finish_has_earlier_accepted_close _ _ _ old_generation Between);
    [|exact Finish].
  rewrite Phases. cbn [G.advance_phase]. unfold G.phase_write. rewrite Nat.eqb_refl. now left.
Qed.

Definition immutable_instance row := (D.component row, D.placement row).
Definition instance_metadata s id := option_map immutable_instance (D.get (D.instances s) id).
Definition owner_birth command :=
  match command with D.Root id _ _ | D.Spawn _ id _ _ => [id] | _ => [] end.
Definition updated_instance_metadata s command id :=
  let earlier := instance_metadata s id in
  match command with
  | D.Root instance component slot =>
      if instance =? id then Some (component, D.AtRoot slot) else earlier
  | D.Spawn parent instance component slot =>
      if instance =? id then Some (component, D.AtSpawn parent slot) else earlier
  | D.Remove instance => if instance =? id then None else earlier
  | _ => earlier
  end.

Lemma close_batch_frames_instance_metadata s generations id :
  instance_metadata (D.close_batch s generations) id = instance_metadata s id.
Proof.
  unfold instance_metadata, D.close_batch. cbn [D.with_instances D.with_episodes D.instances].
  rewrite lookup_map_values. destruct (D.get (D.instances s) id) as [row|]; [|reflexivity].
  cbn [option_map]. destruct (D.parent_generation row) as [parent|];
    [destruct (D.member parent generations)|]; reflexivity.
Qed.

Theorem accepted_step_projects_immutable_instance_metadata s command after :
  D.next s command = Some after ->
  D.used_instances after = owner_birth command ++ D.used_instances s /\
  (forall id, In id (owner_birth command) -> ~ In id (D.used_instances s)) /\
  forall id, instance_metadata after id = updated_instance_metadata s command id.
Proof.
  intro Step. destruct command; try solve [
    apply D.atomic_close_checks_exact_tree in Step as [_ ->]; repeat split; try contradiction;
    intro id; apply close_batch_frames_instance_metadata].
  all: expose_nonclose s Step.
  all: split; [reflexivity|]; split.
  all: try solve [intros id Born; cbn [owner_birth In] in Born; contradiction].
  all: try solve [intros id [<-|[]]; apply D.member_false_spec, negb_true_iff;
    rewrite !andb_true_iff in Guard; tauto].
  all: intro id; cbn [updated_instance_metadata]; unfold instance_metadata;
    cbn [D.instances D.add_instance D.add_episode D.set_episode D.set_instance D.with_instances D.with_episodes];
    rewrite ?put_get, ?drop_get; try reflexivity.
  all: try match goal with |- context [if ?target =? ?requested then _ else _] =>
    destruct (target =? requested) eqn:Same; [apply Nat.eqb_eq in Same; subst requested|reflexivity] end.
  all: try solve [
    match goal with Found : D.get _ _ = Some _ |- _ => rewrite Found; reflexivity end].
  all: cbn [option_map immutable_instance D.new_instance]; try reflexivity.
  all: match goal with Found : D.instance_of _ _ = Some _ |- _ => unfold D.instance_of in Found; now rewrite Found end.
Qed.

Theorem old_instance_identity_is_preserved_until_removal s command after id row :
  invariant s -> D.next s command = Some after -> D.get (D.instances s) id = Some row ->
  command <> D.Remove id ->
  instance_metadata after id = Some (immutable_instance row).
Proof.
  intros Inv Accepted Located Present.
  pose proof (accepted_step_projects_immutable_instance_metadata _ _ _ Accepted) as (_ & Fresh & Meta).
  specialize (Meta id). rewrite Meta. destruct command; cbn [updated_instance_metadata];
    try solve [unfold instance_metadata; now rewrite Located].
  all: destruct (instance =? id) eqn:Same; [|unfold instance_metadata; now rewrite Located].
  all: apply Nat.eqb_eq in Same as ->; exfalso.
  - apply (Fresh id ltac:(now left)). eapply instance_history; eassumption.
  - apply (Fresh id ltac:(now left)). eapply instance_history; eassumption.
  - now apply Present.
Qed.

Lemma accepted_remove_requires_empty_pointer s after id :
  D.next s (D.Remove id) = Some after -> current_pointer s id = None.
Proof.
  intro Step. expose_nonclose s Step. unfold current_pointer, pointer.
  rewrite Heqo. cbn [D.then_check]. apply andb_true_iff in Guard as [_ Idle].
  destruct (D.current_generation i); [discriminate|reflexivity].
Qed.

Theorem removal_free_while_generation_is_held s word after id generation :
  invariant s -> D.run_checked s word = Some after -> current_pointer s id = Some generation ->
  ~ In (D.Finish generation) word ->
  current_pointer after id = Some generation /\ instance_metadata after id = instance_metadata s id.
Proof.
  revert s. induction word as [|command tail IH]; intros s Inv Run Current NoFinish.
  - cbn [D.run_checked] in Run. injection Run as <-. auto.
  - cbn [D.run_checked] in Run.
    destruct (D.next s command) as [middle|] eqn:Step; [|discriminate]. cbn [D.then_check] in Run.
    destruct (existing_pointer_can_clear_only_at_own_finish _ _ _ _ _ Inv Step Current) as [Later|Finished].
    2:{ exfalso. apply NoFinish. now left. }
    assert (NoRemove : command <> D.Remove id).
    { intros ->. pose proof (accepted_remove_requires_empty_pointer _ _ _ Step). congruence. }
    assert (Retained : instance_metadata middle id = instance_metadata s id).
    { unfold current_pointer, pointer in Current.
      destruct (D.get (D.instances s) id) as [row|] eqn:Located; [|discriminate].
      pose proof (old_instance_identity_is_preserved_until_removal _ _ _ _ _ Inv Step Located NoRemove) as Stable.
      unfold instance_metadata at 2. now rewrite Located. }
    destruct (IH middle (accepted_step_preserves_exact_ownership _ _ _ Step Inv) Run Later)
      as [Pointer Meta]; [intro InTail; apply NoFinish; now right|]. split; [exact Pointer|congruence].
Qed.

Lemma accepted_run_append left right s middle after :
  D.run_checked s left = Some middle -> D.run_checked middle right = Some after ->
  D.run_checked s (left ++ right) = Some after.
Proof.
  revert s. induction left as [|command rest IH]; intros s Prefix Tail; cbn [app D.run_checked] in *.
  - injection Prefix as <-. exact Tail.
  - destruct (D.next s command); [|discriminate]. cbn [D.then_check] in *. eauto.
Qed.

Theorem successive_reachable_root_begins_have_a_self_headed_close
    history s first middle after id root slot old_generation new_generation old_view new_view between :
  D.run_checked D.initial history = Some s ->
  D.get (D.instances s) id = Some root -> D.placement root = D.AtRoot slot ->
  D.next s (D.Begin id old_generation old_view) = Some first ->
  D.run_checked first between = Some middle ->
  D.next middle (D.Begin id new_generation new_view) = Some after ->
  exists prefix members before_close after_close rest,
    between = prefix ++ D.Close old_generation members :: rest /\
    D.run_checked first prefix = Some before_close /\
    D.next before_close (D.Close old_generation members) = Some after_close /\
    In old_generation members /\
    ~ In (D.Finish old_generation) prefix /\ In (D.Finish old_generation) rest.
Proof.
  intros History Located Root Begin Between Again.
  pose proof (accepted_run_has_exact_ownership _ _ History) as Inv.
  pose proof (accepted_step_preserves_exact_ownership _ _ _ Begin Inv) as NewInv.
  pose proof (successive_accepted_begins_require_their_exact_finish _ _ _ _ _ _ _ _ _ _ Inv Begin Between Again) as Finish.
  pose proof (accepted_begin_requires_and_fills_empty_pointer _ _ _ _ _ Begin) as [_ StartingPointer].
  pose proof (old_instance_identity_is_preserved_until_removal _ _ _ _ _ Inv Begin Located ltac:(discriminate)) as StartingIdentity.
  assert (Open : G.open_value (G.phase_at first old_generation)).
  { pose proof (G.accepted_direct_step_projects_generation_observation _ _ _ Begin) as [_ [_ Phases]].
    rewrite Phases. cbn [G.advance_phase]. unfold G.phase_write. rewrite Nat.eqb_refl. now left. }
  destruct (begun_generation_finish_has_first_accepted_close _ _ _ _ Between Open Finish)
    as (prefix & actor & members & before & after' & rest & Word & Before & Close & Marked & Finished & NoFinish).
  destruct (removal_free_while_generation_is_held _ _ _ _ _ NewInv Before StartingPointer NoFinish) as [Current Identity].
  rewrite StartingIdentity in Identity. unfold instance_metadata in Identity.
  unfold current_pointer, pointer in Current.
  destruct (D.get (D.instances before) id) as [row|] eqn:CurrentRow; [|discriminate].
  cbn [option_map D.then_check] in Identity, Current.
  assert (StillRoot : D.placement row = D.AtRoot slot) by (unfold immutable_instance in Identity; congruence).
  assert (Reachable : D.run_checked D.initial (history ++ D.Begin id old_generation old_view :: prefix) = Some before).
  { eapply accepted_run_append; [exact History|]. cbn [D.run_checked]. now rewrite Begin. }
  pose proof (reachable_root_generation_close_is_its_own_actor _ _ _ _ _ _ _ _ _ Reachable CurrentRow StillRoot Current Close Marked)
    as OwnActor. subst actor.
  exists prefix, members, before, after', rest. repeat split; assumption.
Qed.

End Ownership.
Print Assumptions Ownership.accepted_run_has_exact_ownership.
Print Assumptions Ownership.pointer_has_exact_episode.
Print Assumptions Ownership.episode_has_exact_pointer.
Print Assumptions Ownership.reachable_root_generation_close_is_its_own_actor.
Print Assumptions Ownership.existing_pointer_can_clear_only_at_own_finish.
Print Assumptions Ownership.successive_accepted_begins_require_their_exact_finish.
Print Assumptions Ownership.begun_generation_finish_has_earlier_accepted_close.
Print Assumptions Ownership.successive_accepted_begins_have_an_earlier_retirement_mark.
Print Assumptions Ownership.successive_reachable_root_begins_have_a_self_headed_close.
Print Assumptions Ownership.accepted_step_projects_immutable_instance_metadata.
