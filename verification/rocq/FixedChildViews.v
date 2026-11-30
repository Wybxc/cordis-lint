(** Exact child view persistence for a captured generation parent. *)
From Stdlib Require Import List Bool PeanoNat Lia.
Require DirectLifecycle DirectGenerationBudget DirectPhaseRank DirectTableDomain DirectOwnership DirectAttemptFrames DirectCandidateStep OrderedLexicalAncestry.
Import ListNotations.

Module ChildView.
Module D := DirectLifecycle.DirectReplay.
Module G := DirectGenerationBudget.DirectBudget.
Module P := DirectPhaseRank.PhaseRank.
Module K := DirectTableDomain.DirectTableKeys.
Module O := DirectOwnership.Ownership.
Module E := DirectAttemptFrames.EpisodeFrame.

Definition captured_at := OrderedLexicalAncestry.LexicalAncestry.captured_at.
Definition existing_episode_after_nonbirth_was_present := OrderedLexicalAncestry.LexicalAncestry.existing_episode_after_nonbirth_was_present.
Definition prior_capture_can_only_disappear := OrderedLexicalAncestry.LexicalAncestry.prior_capture_can_only_disappear.
Definition accepted_run_cannot_retarget_capture := OrderedLexicalAncestry.LexicalAncestry.accepted_run_cannot_retarget_capture.
Definition installed_parent_keeps_exact_view := OrderedLexicalAncestry.LexicalAncestry.installed_parent_keeps_exact_view.

Lemma existing_catalog_row_is_preserved s command after component row :
  D.next s command = Some after -> D.get (D.declarations s) component = Some row ->
  D.get (D.declarations after) component = Some row.
Proof.
  intros Step Prior. destruct command; try solve [
    apply D.atomic_close_checks_exact_tree in Step as [_ ->]; exact Prior].
  all: K.expose_direct_write s Step.
  all: try exact Prior.
  cbn [D.declarations]. rewrite O.put_get. destruct (component0 =? component) eqn:Same; [|exact Prior].
  apply Nat.eqb_eq in Same as ->. apply andb_true_iff in Guard as [Fresh _].
  unfold D.has in Fresh. now rewrite Prior in Fresh.
Qed.

Theorem accepted_run_preserves_catalog_row s word after component row :
  D.run_checked s word = Some after -> D.get (D.declarations s) component = Some row ->
  D.get (D.declarations after) component = Some row.
Proof.
  revert s. induction word as [|command rest IH]; intros s Run Prior; cbn [D.run_checked] in Run.
  - injection Run as <-. exact Prior.
  - destruct (D.next s command) as [middle|] eqn:Step; [|discriminate]. cbn [D.then_check] in Run.
    apply (IH _ Run). eapply existing_catalog_row_is_preserved; eassumption.
Qed.

Lemma active_id_phase_index s g : D.active_id s g = true <-> G.phase_at s g = Some D.Active.
Proof.
  unfold D.active_id, G.phase_at. destruct (D.episode_at s g) as [episode|]; cbn [option_map];
    unfold D.active; try destruct (D.phase episode); split; try discriminate; reflexivity.
Qed.

Lemma actively_published_rank s g :
  O.invariant s -> D.active_id s g = true -> P.rank s g = 3.
Proof.
  intros Inv Active. apply active_id_phase_index in Active.
  assert (Used : D.member g (D.used_generations s) = true).
  { apply D.member_spec. unfold G.phase_at in Active.
    destruct (D.episode_at s g) as [episode|] eqn:At; [|discriminate].
    eapply O.generation_history; eassumption. }
  unfold P.rank. now rewrite Used, Active.
Qed.

Definition published_at_least s g := 3 <= P.rank s g.
Definition captures_have_published s := forall g e key provider,
  D.episode_at s g = Some e -> In (key, provider) (D.view e) -> published_at_least s provider.

Lemma found_requirement_is_active s parent dep provider :
  D.find_requirement s parent dep = Some provider -> D.active_id s provider = true.
Proof.
  unfold D.find_requirement, D.active_option. destruct (if D.local dep then _ else _) as [g|]; [|discriminate].
  destruct (D.active_id s g) eqn:Active; [|discriminate]. intros [= <-]. exact Active.
Qed.

Lemma resolved_view_uses_active_generations s parent deps view key provider :
  D.resolve_requirements s parent deps = Some view -> In (key, provider) view -> D.active_id s provider = true.
Proof.
  revert view. induction deps as [|dep rest IH]; intros view SomeView; cbn [D.resolve_requirements] in SomeView.
  - injection SomeView as <-. contradiction.
  - destruct (D.find_requirement s parent dep) as [g|] eqn:At.
    + destruct (D.resolve_requirements s parent rest) as [resolved|] eqn:Resolved; [|discriminate].
      cbn [option_map] in SomeView. injection SomeView as <-.
      intros [Equal|Later].
      * injection Equal as _ <-. now apply found_requirement_is_active in At.
      * exact (IH resolved eq_refl Later).
    + destruct (D.optional dep); [|discriminate]. exact (IH view SomeView).
Qed.

Lemma computed_view_uses_active_generations s instance view key provider :
  D.compute_view s instance = Some view -> In (key, provider) view -> D.active_id s provider = true.
Proof.
  unfold D.compute_view. destruct (D.definition_of s instance) as [row|]; [|discriminate].
  cbn [D.then_check]. destruct (match D.parent_generation instance with Some g => D.active_id s g | None => true end);
    [|discriminate]. eapply resolved_view_uses_active_generations.
Qed.

Lemma accepted_step_preserves_published_age s command after g :
  D.next s command = Some after -> published_at_least s g -> published_at_least after g.
Proof.
  intros Step Before. unfold published_at_least in *.
  pose proof (G.accepted_direct_step_projects_generation_observation _ _ _ Step) as Observed.
  pose proof (P.observed_step_keeps_monotone_generation_rank _ _ _ g Observed). lia.
Qed.

Theorem accepted_step_captures_reference_only_already_published s command after :
  O.invariant s -> captures_have_published s -> D.next s command = Some after -> captures_have_published after.
Proof.
  intros Inv Prior Step g e key provider At Member.
  apply (accepted_step_preserves_published_age _ _ _ _ Step).
  destruct (in_dec Nat.eq_dec g (G.birth command)) as [Born|Existing].
  - destruct command; cbn [G.birth In] in Born; try contradiction.
    destruct Born as [->|[]].
    apply D.accepted_begin in Step as (x & row & _ & _ & View & _ & _ & New).
    unfold D.episode_at in At. rewrite New in At. injection At as <-. cbn [D.new_episode D.view] in Member.
    pose proof (computed_view_uses_active_generations _ _ _ _ _ View Member) as Active.
    unfold published_at_least. rewrite (actively_published_rank _ _ Inv Active). lia.
  - destruct (existing_episode_after_nonbirth_was_present _ _ _ _ _ Step Existing At) as [old Before].
    pose proof (E.live_episode_preserves_capture_and_attributes_retirement _ _ _ _ _ _ Inv Step Before At)
      as [_ [Frame _]]. rewrite <- Frame in Member. eapply Prior; eassumption.
Qed.

Theorem reachable_captures_reference_only_already_published word s :
  D.run_checked D.initial word = Some s -> captures_have_published s.
Proof.
  assert (Progress : forall earlier later,
    O.invariant earlier -> captures_have_published earlier ->
    D.run_checked earlier word = Some later -> captures_have_published later).
  { induction word as [|command rest IH]; intros earlier later Inv Prior Run; cbn [D.run_checked] in Run.
    - injection Run as <-. exact Prior.
    - destruct (D.next earlier command) as [middle|] eqn:Step; [|discriminate]. cbn [D.then_check] in Run.
      eapply IH; [| |exact Run].
      + eapply O.accepted_step_preserves_exact_ownership; eassumption.
      + eapply accepted_step_captures_reference_only_already_published; eassumption. }
  intro Run. eapply Progress; [| |exact Run].
  - exact (O.accepted_run_has_exact_ownership [] D.initial eq_refl).
  - intros g e key provider At. discriminate.
Qed.

Lemma committed_age_inactive_rank s g : published_at_least s g -> D.active_id s g = false -> 4 <= P.rank s g.
Proof.
  unfold published_at_least, P.rank. intros Age Inactive.
  destruct (D.member g (D.used_generations s)); [|lia].
  destruct (G.phase_at s g) as [[]|] eqn:Stage; cbn [P.index] in *; try lia.
  apply active_id_phase_index in Stage. congruence.
Qed.

Lemma previously_published_binding_cannot_reappear s word after generation :
  O.invariant s -> D.run_checked s word = Some after -> published_at_least s generation ->
  D.active_id after generation = true -> D.active_id s generation = true.
Proof.
  intros Inv Run Age Eventual. destruct (D.active_id s generation) eqn:Earlier; [reflexivity|].
  pose proof (committed_age_inactive_rank _ _ Age Earlier) as Closed.
  pose proof (O.accepted_run_preserves_exact_ownership _ _ _ Run Inv) as LaterInv.
  pose proof (actively_published_rank _ _ LaterInv Eventual) as ActiveRank.
  apply G.direct_run_has_generation_observations in Run.
  pose proof (P.observed_run_keeps_monotone_generation_rank _ _ _ generation Run). lia.
Qed.

Theorem inherited_global_resolution_can_only_lose_bindings s word after parent old future dep provider :
  O.invariant s -> captures_have_published s -> D.run_checked s word = Some after ->
  D.episode_at s parent = Some old -> D.episode_at after parent = Some future -> D.local dep = false ->
  D.find_requirement after (Some parent) dep = Some provider ->
  D.find_requirement s (Some parent) dep = Some provider.
Proof.
  intros Inv Captured Run Old Future Global Resolve.
  pose proof (installed_parent_keeps_exact_view _ _ _ _ _ _ Inv Run Old Future) as Frame.
  unfold D.find_requirement in *. rewrite Global, Future in Resolve. rewrite Global, Old.
  cbn [D.then_check] in *. rewrite Frame in Resolve.
  unfold D.active_option in *. destruct (D.get (D.view old) (D.service dep)) as [prior|] eqn:Binding;
    [|discriminate].
  destruct (D.active_id after prior) eqn:Later; [|discriminate]. injection Resolve as <-.
  assert (Age : published_at_least s prior).
  { exact (Captured parent old (D.service dep) prior Old (D.get_recorded _ _ _ Binding)). }
  rewrite (previously_published_binding_cannot_reappear _ _ _ _ Inv Run Age Later). reflexivity.
Qed.

Inductive ViewSubsequence : D.View -> D.View -> Prop :=
| empty_subsequence v : ViewSubsequence [] v
| keep_binding pair sub full : ViewSubsequence sub full -> ViewSubsequence (pair :: sub) (pair :: full)
| omit_binding pair sub full : ViewSubsequence sub full -> ViewSubsequence sub (pair :: full).

Lemma shrinking_resolution_gives_subsequence earlier later parent dependencies first final :
  (forall dep binding, In dep dependencies ->
    D.find_requirement later parent dep = Some binding -> D.find_requirement earlier parent dep = Some binding) ->
  D.resolve_requirements earlier parent dependencies = Some first ->
  D.resolve_requirements later parent dependencies = Some final -> ViewSubsequence final first.
Proof.
  revert first final. induction dependencies as [|dep rest IH]; intros first final Monotone Pre Post;
    cbn [D.resolve_requirements] in Pre, Post.
  - injection Pre as <-. injection Post as <-. constructor.
  - assert (Tail : forall dependency binding, In dependency rest -> D.find_requirement later parent dependency = Some binding ->
      D.find_requirement earlier parent dependency = Some binding) by (intros; eapply Monotone; [now right|eassumption]).
    destruct (D.find_requirement later parent dep) as [winner|] eqn:Eventually.
    + pose proof (Monotone dep winner ltac:(now left) Eventually) as Initial. rewrite Initial in Pre.
      destruct (D.resolve_requirements earlier parent rest) as [old|] eqn:Old; [|discriminate].
      destruct (D.resolve_requirements later parent rest) as [fresh|] eqn:Fresh; [|discriminate].
      cbn [option_map] in Pre, Post. injection Pre as <-. injection Post as <-. constructor.
      exact (IH _ _ Tail eq_refl eq_refl).
    + destruct (D.optional dep); [|discriminate].
      destruct (D.find_requirement earlier parent dep) as [winner|].
      * destruct (D.resolve_requirements earlier parent rest) as [old|] eqn:Old; [|discriminate].
        cbn [option_map] in Pre. injection Pre as <-. constructor.
        exact (IH _ _ Tail eq_refl Post).
      * exact (IH _ _ Tail Pre Post).
Qed.

Lemma subsequence_never_grows final first : ViewSubsequence final first -> length final <= length first.
Proof. induction 1; cbn [length]; lia. Qed.
Lemma equal_length_subsequence_is_equal final first :
  ViewSubsequence final first -> length final = length first -> final = first.
Proof.
  intro Sub. induction Sub; intro Same; cbn [length] in Same.
  - now destruct v.
  - f_equal. apply IHSub. lia.
  - pose proof (subsequence_never_grows _ _ Sub). lia.
Qed.

(** The two states come from an actual accepted word. The row is the same
    declaration's immutable metadata, regardless of current pointer or failure. *)
Theorem global_only_child_view_decreases_across_accepted_replay
    history s word after x y row parent first final :
  D.run_checked D.initial history = Some s -> D.run_checked s word = Some after ->
  D.parent_generation x = Some parent -> D.parent_generation y = Some parent ->
  D.component x = D.component y -> D.definition_of s x = Some row ->
  Forall (fun dep => D.local dep = false) (D.requirements row) ->
  D.compute_view s x = Some first -> D.compute_view after y = Some final ->
  ViewSubsequence final first /\ (final <> first -> length final < length first).
Proof.
  intros History Run ParX ParY Component Earlier Global First Final.
  pose proof (O.accepted_run_has_exact_ownership _ _ History) as Inv.
  pose proof (reachable_captures_reference_only_already_published _ _ History) as Captured.
  assert (Later : D.definition_of after y = Some row).
  { unfold D.definition_of in *. rewrite <- Component. eapply accepted_run_preserves_catalog_row; eassumption. }
  unfold D.compute_view in First, Final. rewrite Earlier, ParX in First. rewrite Later, ParY in Final.
  cbn [D.then_check] in First, Final.
  destruct (D.active_id s parent) eqn:ActiveFirst; [|discriminate].
  destruct (D.active_id after parent) eqn:ActiveFinal; [|discriminate].
  assert (Sub : ViewSubsequence final first).
  { eapply shrinking_resolution_gives_subsequence; [|exact First|exact Final].
    intros dep provider Member Eventual. rewrite Forall_forall in Global. specialize (Global dep Member).
    unfold D.active_id in ActiveFirst, ActiveFinal.
    destruct (D.episode_at s parent) as [old|] eqn:AtFirst; [|discriminate].
    destruct (D.episode_at after parent) as [future|] eqn:AtFinal; [|discriminate].
    eapply inherited_global_resolution_can_only_lose_bindings; eassumption. }
  split; [exact Sub|]. intro Different. pose proof (subsequence_never_grows _ _ Sub).
  assert (UnequalLengths : length final <> length first) by (intro; apply Different; now apply equal_length_subsequence_is_equal).
  lia.
Qed.

Theorem two_accepted_global_only_child_begins_cannot_gain_a_binding
    history s tail after earlier later id g next parent first final :
  D.run_checked D.initial history = Some s -> D.run_checked s tail = Some after ->
  D.next s (D.Begin id g first) = Some earlier -> D.next after (D.Begin id next final) = Some later ->
  (forall x y, D.get (D.instances s) id = Some x -> D.get (D.instances after) id = Some y ->
    D.component x = D.component y /\ D.parent_generation x = Some parent /\ D.parent_generation y = Some parent) ->
  (forall x row, D.get (D.instances s) id = Some x -> D.definition_of s x = Some row ->
    Forall (fun dep => D.local dep = false) (D.requirements row)) ->
  ViewSubsequence final first /\ (final <> first -> length final < length first).
Proof.
  intros History Run First Later Rows Global.
  apply D.accepted_begin in First as (x & row & At & Declared & View & _).
  apply D.accepted_begin in Later as (y & _ & There & _ & View' & _).
  destruct (Rows _ _ At There) as (Component & FirstParent & SecondParent).
  exact (global_only_child_view_decreases_across_accepted_replay history s tail after x y row parent first final
    History Run FirstParent SecondParent Component Declared (Global _ _ At Declared) View View').
Qed.

Lemma aged_episode_has_finished_staging s g episode :
  D.episode_at s g = Some episode -> published_at_least s g ->
  D.activating episode = false /\ D.starting episode = false.
Proof.
  intros At Age. unfold published_at_least, P.rank, G.phase_at in Age.
  rewrite At in Age. destruct (D.member g (D.used_generations s)); [|lia].
  cbn [option_map] in Age. unfold D.activating, D.starting.
  destruct (D.phase episode); cbn [P.index] in Age; try lia; auto.
Qed.

Theorem accepted_step_keeps_frozen_staged_providers s command after g old latest :
  O.invariant s -> D.next s command = Some after ->
  D.episode_at s g = Some old -> D.episode_at after g = Some latest ->
  published_at_least s g -> D.staged latest = D.staged old.
Proof.
  intros Inv Step Before After Age.
  pose proof (aged_episode_has_finished_staging _ _ _ Before Age) as [NotActivating NotStarting].
  destruct command; try solve [
    apply D.atomic_close_checks_exact_tree in Step as [_ ->];
    unfold D.episode_at in *; cbn [D.close_batch D.with_instances D.with_episodes D.episodes] in After;
    rewrite G.close_map_get, Before in After; cbn [option_map] in After;
    destruct D.member in After; inversion After; subst; reflexivity].
  all: K.expose_direct_write s Step.
  all: unfold D.episode_at in *.
  all: try (lazymatch type of After with context [if D.open_phase ?e then _ else _] => destruct (D.open_phase e) end).
  all: cbn [D.with_instances D.with_episodes D.with_calls D.with_routing D.set_instance D.set_episode
    D.add_episode D.add_instance D.add_token D.add_call D.episodes] in After.
  all: try solve [assert (latest = old) by congruence; now subst latest].
  all: try solve [
    lazymatch type of After with
    | D.get (D.drop _ ?target) ?query = Some _ =>
      destruct (Nat.eq_dec target query) as [->|Different];
      [rewrite D.get_drop_same in After; discriminate|
        rewrite G.looked_up_drop_preserves_other in After by exact Different;
        assert (latest = old) by congruence; now subst latest]
    end].
  all: rewrite O.put_get in After;
    lazymatch type of After with
    | (if ?target =? ?query then _ else _) = Some _ =>
      destruct (target =? query) eqn:Same;
      [apply Nat.eqb_eq in Same; try subst target; inversion After; subst latest|
       assert (latest = old) by congruence; now subst latest]
    end.
  all: try match goal with
  | Found : D.get (D.episodes ?state) ?query = Some ?before |- _ =>
    assert (old = before) by congruence; subst old
  end.
  all: try reflexivity.
  - exfalso. pose proof (O.generation_history _ Inv _ _ Before) as Existing.
    apply D.member_spec in Existing. rewrite !andb_true_iff in Guard.
    rewrite Existing in Guard. intuition discriminate.
  - unfold D.may_effect in Guard. rewrite NotActivating in Guard. discriminate.
  - unfold D.current_startup in Guard. rewrite NotStarting in Guard. discriminate.
Qed.

Theorem retained_committed_generation_keeps_staged s word after g old future :
  O.invariant s -> D.run_checked s word = Some after ->
  D.episode_at s g = Some old -> D.episode_at after g = Some future ->
  published_at_least s g -> D.staged future = D.staged old.
Proof.
  revert s old. induction word as [|command tail IH]; intros s old Inv Run Before After Age; cbn [D.run_checked] in Run.
  - injection Run as <-. congruence.
  - destruct (D.next s command) as [middle|] eqn:Step; [|discriminate]. cbn [D.then_check] in Run.
    pose proof (O.accepted_step_preserves_exact_ownership _ _ _ Step Inv) as MidInv.
    pose proof (accepted_step_preserves_published_age _ _ _ _ Step Age) as MidAge.
    destruct (D.episode_at middle g) as [earlier|] eqn:Mid.
    + rewrite (IH _ _ MidInv Run Mid After MidAge).
      exact (accepted_step_keeps_frozen_staged_providers _ _ _ _ _ _ Inv Step Before Mid Age).
    + pose proof (G.accepted_direct_step_projects_generation_observation _ _ _ Step) as [History _].
      assert (Known : In g (D.used_generations middle)).
      { rewrite History. apply in_or_app. right. eapply O.generation_history; eassumption. }
      assert (Absent : G.phase_at middle g = None) by (unfold G.phase_at; now rewrite Mid).
      destruct (P.accepted_direct_run_cannot_reopen_finished_generation _ _ _ _ Run Known Absent) as [_ Gone].
      unfold G.phase_at in Gone. now rewrite After in Gone.
Qed.

Definition begun_parents_were_active s := forall generation episode row parent,
  D.episode_at s generation = Some episode -> D.instance_of s episode = Some row ->
  D.parent_generation row = Some parent -> published_at_least s parent.

Theorem accepted_step_keeps_begun_parents_committed s command after :
  O.invariant s -> begun_parents_were_active s -> D.next s command = Some after -> begun_parents_were_active after.
Proof.
  intros Inv Parents Step generation episode row parent After Owner Parent.
  apply (accepted_step_preserves_published_age _ _ _ _ Step).
  assert (Run : D.run_checked s [command] = Some after) by (cbn [D.run_checked]; now rewrite Step).
  destruct (in_dec Nat.eq_dec generation (G.birth command)) as [Began|Old].
  - destruct command; cbn [G.birth In] in Began; try contradiction. destruct Began as [->|[]].
    pose proof (D.accepted_begin _ _ _ _ _ Step) as (old & decl & At & Decl & View & _ & _ & New).
    unfold D.episode_at in After. rewrite New in After. injection After as <-.
    unfold D.instance_of in Owner. cbn [D.owner_instance D.new_episode] in Owner.
    destruct (DirectAttemptFrames.DemandFrame.extant_instance_keeps_component_and_placement _ _ _ _ _ _ Inv Run At Owner)
      as [_ Placement].
    assert (WasParent : D.parent_generation old = Some parent)
      by (unfold D.parent_generation in *; now rewrite Placement in Parent).
    unfold D.compute_view in View. rewrite Decl in View. cbn [D.then_check] in View. rewrite WasParent in View.
    destruct (D.active_id s parent) eqn:Active; [|discriminate].
    unfold published_at_least. rewrite (actively_published_rank _ _ Inv Active). lia.
  - destruct (existing_episode_after_nonbirth_was_present _ _ _ _ _ Step Old After) as [old Before].
    destruct (O.episode_has_exact_pointer _ _ _ Inv Before) as [old_row [PriorOwner _]].
    destruct (E.live_episode_preserves_capture_and_attributes_retirement _ _ _ _ _ _ Inv Step Before After)
      as [SameOwner _].
    unfold D.instance_of in Owner, PriorOwner. rewrite <- SameOwner in Owner.
    destruct (DirectAttemptFrames.DemandFrame.extant_instance_keeps_component_and_placement _ _ _ _ _ _ Inv Run PriorOwner Owner)
      as [_ Placement].
    eapply Parents; [exact Before|exact PriorOwner|unfold D.parent_generation in *; now rewrite Placement in Parent].
Qed.

Theorem every_reachable_begun_child_has_an_already_committed_parent word s :
  D.run_checked D.initial word = Some s -> begun_parents_were_active s.
Proof.
  assert (Preserves : forall first after, O.invariant first -> begun_parents_were_active first ->
    D.run_checked first word = Some after -> begun_parents_were_active after).
  { induction word as [|command rest IH]; intros first after Inv Parents Run; cbn [D.run_checked] in Run.
    - now injection Run as <-.
    - destruct (D.next first command) as [middle|] eqn:Step; [|discriminate]. cbn [D.then_check] in Run.
      eapply IH; [| |exact Run].
      + eapply O.accepted_step_preserves_exact_ownership; eassumption.
      + eapply accepted_step_keeps_begun_parents_committed; eassumption. }
  intro Run. eapply Preserves; [| |exact Run].
  - exact (O.accepted_run_has_exact_ownership [] D.initial eq_refl).
  - intros g e row parent Found. discriminate.
Qed.

Lemma lexical_chain_records_exact_generation s parent chain frame :
  OrderedLexicalAncestry.LexicalAncestry.lexical_chain s parent chain -> In frame chain ->
  exists episode, D.episode_at s (OrderedLexicalAncestry.LexicalAncestry.generation_id frame) = Some episode /\ D.owner_instance episode = OrderedLexicalAncestry.LexicalAncestry.instance_id frame.
Proof.
  intro Chain. induction Chain; cbn [In]; [contradiction|].
  intros [<-|Below]; [now exists episode|now apply IHChain].
Qed.

Theorem live_chain_nodes_all_have_committed_age s parent chain :
  OrderedLexicalAncestry.LexicalAncestry.lexical_chain s parent chain -> begun_parents_were_active s ->
  (forall g, parent = Some g -> published_at_least s g) ->
  Forall (fun frame => published_at_least s (OrderedLexicalAncestry.LexicalAncestry.generation_id frame)) chain.
Proof.
  intros Chain Parents. induction Chain as [|g episode row tail Found Owner Tail IH]; intro Old;
    [constructor|].
  constructor.
  - cbn [OrderedLexicalAncestry.LexicalAncestry.generation_id]. now apply Old.
  - apply IH. intros parent Parent.
    exact (Parents g episode row parent Found Owner Parent).
Qed.

Lemma same_generation_keeps_private_declaration history s word after g old future key :
  D.run_checked D.initial history = Some s -> D.run_checked s word = Some after ->
  D.episode_at s g = Some old -> D.episode_at after g = Some future -> published_at_least s g ->
  D.private_here s old key = D.private_here after future key.
Proof.
  intros History Run Before After Age.
  pose proof (O.accepted_run_has_exact_ownership _ _ History) as Inv.
  pose proof (O.accepted_run_preserves_exact_ownership _ _ _ Run Inv) as InvAfter.
  pose proof (OrderedLexicalAncestry.LexicalAncestry.same_generation_keeps_exact_owner _ _ _ _ _ _ Inv Run Before After) as SameOwner.
  pose proof (retained_committed_generation_keeps_staged _ _ _ _ _ _ Inv Run Before After Age) as SameStaged.
  destruct (O.episode_has_exact_pointer _ _ _ Inv Before) as [row [Owner _]].
  destruct (O.episode_has_exact_pointer _ _ _ InvAfter After) as [future_row [OwnerAfter _]].
  pose proof (DirectCandidateStep.CandidateStep.accepted_run_catalog_total _ _ History) as Catalog.
  destruct (Catalog _ _ Owner) as [decl Declared].
  unfold D.instance_of in Owner, OwnerAfter. rewrite <- SameOwner in OwnerAfter.
  destruct (DirectAttemptFrames.DemandFrame.extant_instance_keeps_component_and_placement _ _ _ _ _ _ Inv Run Owner OwnerAfter)
    as [SameComponent _].
  assert (LaterDecl : D.definition_of after future_row = Some decl).
  { unfold D.definition_of in Declared |- *. rewrite SameComponent.
    exact (accepted_run_preserves_catalog_row _ _ _ _ _ Run Declared). }
  unfold D.private_here, D.episode_definition. rewrite SameStaged, <- SameOwner, Owner, OwnerAfter.
  cbn [D.then_check]. now rewrite Declared, LaterDecl.
Qed.

Lemma find_with_equal_flags {T : Type} (left right : T -> bool) rows :
  (forall item, In item rows -> left item = right item) -> find left rows = find right rows.
Proof.
  induction rows as [|item rest IH]; intro Flags; cbn [find]; [reflexivity|].
  rewrite (Flags item ltac:(now left)). destruct (right item); [reflexivity|].
  apply IH. intros other InRest. apply Flags. now right.
Qed.

Theorem fixed_parent_nearest_private_keeps_provider_identity
    history s word after parent old latest key :
  D.run_checked D.initial history = Some s -> D.run_checked s word = Some after ->
  D.episode_at s parent = Some old -> D.episode_at after parent = Some latest ->
  D.active_id s parent = true ->
  D.nearest_private after (length (D.instances after)) (Some parent) key =
    D.nearest_private s (length (D.instances s)) (Some parent) key /\
  forall chosen, D.nearest_private s (length (D.instances s)) (Some parent) key = Some chosen ->
    published_at_least s chosen.
Proof.
  intros History Run Before After ParentActive.
  destruct (OrderedLexicalAncestry.LexicalAncestry.fixed_parent_has_same_chain_at_actual_fuel _ _ _ _ _ _ _ History Run Before After)
    as (chain & AtLeft & AtRight & _ & _ & Nearest).
  destruct (Nearest key) as [Left Right].
  pose proof (O.accepted_run_has_exact_ownership _ _ History) as Inv.
  pose proof (every_reachable_begun_child_has_an_already_committed_parent _ _ History) as Parents.
  assert (Ages : Forall (fun frame => published_at_least s (OrderedLexicalAncestry.LexicalAncestry.generation_id frame)) chain).
  { eapply live_chain_nodes_all_have_committed_age; [exact AtLeft|exact Parents|].
    intros g [= <-]. unfold published_at_least. rewrite (actively_published_rank _ _ Inv ParentActive). lia. }
  split; rewrite ?Left, ?Right.
  - unfold OrderedLexicalAncestry.LexicalAncestry.first_private_on_chain. f_equal. apply find_with_equal_flags.
    intros frame InChain.
    destruct (lexical_chain_records_exact_generation _ _ _ _ AtLeft InChain) as [left_episode [Found _]].
    destruct (lexical_chain_records_exact_generation _ _ _ _ AtRight InChain) as [right_episode [Located _]].
    rewrite Found, Located. symmetry.
    rewrite Forall_forall in Ages.
    exact (same_generation_keeps_private_declaration _ _ _ _ _ _ _ _ History Run Found Located (Ages _ InChain)).
  - intros chosen Bound. unfold OrderedLexicalAncestry.LexicalAncestry.first_private_on_chain in Bound.
    destruct (find _ chain) as [source|] eqn:First; [|discriminate].
    apply find_some in First as [InChain _]. injection Bound as <-.
    rewrite Forall_forall in Ages. now apply Ages.
Qed.

Theorem fixed_parent_local_resolution_can_only_lose_bindings
    history s word after parent old future dep provider :
  D.run_checked D.initial history = Some s -> D.run_checked s word = Some after ->
  D.episode_at s parent = Some old -> D.episode_at after parent = Some future -> D.active_id s parent = true ->
  D.local dep = true -> D.find_requirement after (Some parent) dep = Some provider ->
  D.find_requirement s (Some parent) dep = Some provider.
Proof.
  intros History Run Before After Active Local Viewed.
  destruct (fixed_parent_nearest_private_keeps_provider_identity _ _ _ _ _ _ _ (D.service dep) History Run Before After Active)
    as [Same Age].
  unfold D.find_requirement in *. rewrite Local in *. rewrite Same in Viewed.
  unfold D.active_option in *. destruct (D.nearest_private s _ _ _) as [g|] eqn:Nearest; [|discriminate].
  destruct (D.active_id after g) eqn:Provider; [|discriminate]. injection Viewed as <-.
  pose proof (O.accepted_run_has_exact_ownership _ _ History) as Inv.
  rewrite (previously_published_binding_cannot_reappear _ _ _ _ Inv Run (Age _ eq_refl) Provider).
  reflexivity.
Qed.

Theorem fixed_parent_requirements_can_only_lose_bindings
    history s word after parent old future dep provider :
  D.run_checked D.initial history = Some s -> D.run_checked s word = Some after ->
  D.episode_at s parent = Some old -> D.episode_at after parent = Some future -> D.active_id s parent = true ->
  D.find_requirement after (Some parent) dep = Some provider -> D.find_requirement s (Some parent) dep = Some provider.
Proof.
  intros History Run Before After ParentActive Resolved.
  destruct (D.local dep) eqn:Local.
  - exact (fixed_parent_local_resolution_can_only_lose_bindings _ _ _ _ _ _ _ _ _
      History Run Before After ParentActive Local Resolved).
  - eapply inherited_global_resolution_can_only_lose_bindings;
      [exact (O.accepted_run_has_exact_ownership _ _ History)
      |exact (reachable_captures_reference_only_already_published _ _ History)
      |exact Run|exact Before|exact After|exact Local|exact Resolved].
Qed.

Theorem fixed_child_full_view_decreases_across_actual_replay
    history s word after x y row parent first final :
  D.run_checked D.initial history = Some s -> D.run_checked s word = Some after ->
  D.parent_generation x = Some parent -> D.parent_generation y = Some parent ->
  D.component x = D.component y -> D.definition_of s x = Some row ->
  D.compute_view s x = Some first -> D.compute_view after y = Some final ->
  ViewSubsequence final first /\ (final <> first -> length final < length first).
Proof.
  intros History Run ParentX ParentY SameComponent Earlier First Final.
  assert (Later : D.definition_of after y = Some row).
  { unfold D.definition_of in Earlier |- *. rewrite <- SameComponent.
    exact (accepted_run_preserves_catalog_row _ _ _ _ _ Run Earlier). }
  unfold D.compute_view in First, Final. rewrite Earlier, ParentX in First. rewrite Later, ParentY in Final.
  cbn [D.then_check] in First, Final.
  destruct (D.active_id s parent) eqn:ActiveFirst; [|discriminate].
  destruct (D.active_id after parent) eqn:ActiveFinal; [|discriminate].
  assert (Sub : ViewSubsequence final first).
  { eapply shrinking_resolution_gives_subsequence; [|exact First|exact Final].
    intros dep provider Member Eventual.
    pose proof ActiveFirst as FirstFlags. unfold D.active_id in FirstFlags, ActiveFinal.
    destruct (D.episode_at s parent) as [old|] eqn:Before; [|discriminate].
    destruct (D.episode_at after parent) as [future|] eqn:After; [|discriminate].
    exact (fixed_parent_requirements_can_only_lose_bindings _ _ _ _ _ _ _ _ _
      History Run Before After ActiveFirst Eventual). }
  split; [exact Sub|]. intro Different.
  pose proof (subsequence_never_grows _ _ Sub).
  assert (UnequalLengths : length final <> length first)
    by (intro; apply Different; now apply equal_length_subsequence_is_equal).
  lia.
Qed.

Theorem actual_fixed_parent_child_starts_cannot_add_capture_bindings
    history s first_state suffix after final_state id child g next parent first final :
  D.run_checked D.initial history = Some s ->
  D.get (D.instances s) id = Some child -> D.parent_generation child = Some parent ->
  D.next s (D.Begin id g first) = Some first_state -> D.run_checked first_state suffix = Some after ->
  D.next after (D.Begin id next final) = Some final_state ->
  ViewSubsequence final first /\ (final <> first -> length final < length first).
Proof.
  intros History FirstLookup Parent Begin Tail BeginAgain.
  assert (Run : D.run_checked s (D.Begin id g first :: suffix) = Some after).
  { cbn [D.run_checked]. now rewrite Begin. }
  pose proof (O.accepted_run_has_exact_ownership _ _ History) as Inv.
  apply D.accepted_begin in Begin as (x & row & At & Declared & View & _).
  apply D.accepted_begin in BeginAgain as (y & _ & There & _ & View' & _).
  rewrite FirstLookup in At. injection At as <-.
  destruct (DirectAttemptFrames.DemandFrame.extant_instance_keeps_component_and_placement _ _ _ _ _ _ Inv Run FirstLookup There)
    as [Component Placement].
  assert (ParentLater : D.parent_generation y = Some parent) by (unfold D.parent_generation in *; now rewrite Placement).
  exact (fixed_child_full_view_decreases_across_actual_replay history s _ after child y row parent first final
    History Run Parent ParentLater (eq_sym Component) Declared View View').
Qed.

(** The guard freezes capture by declaration slot, including when an
    optional public requirement was absent in the parent. *)
Lemma guarded_public_requirement_uses_exact_parent_capture
    s child declaration parent episode dep :
  D.inherited_globals_fresh s child declaration = true ->
  D.parent_generation child = Some parent ->
  D.episode_at s parent = Some episode ->
  In dep (D.requirements declaration) ->
  D.local dep = false ->
  D.find_requirement s (Some parent) dep = D.get (D.view episode) (D.service dep).
Proof.
  intros Guard Parent At Member Public.
  destruct (D.inherited_globals_fresh_export _ _ _ _ _ Guard Parent Member Public)
    as (actual & Actual & Eligible).
  rewrite At in Actual. injection Actual as <-.
  unfold D.find_requirement. rewrite Public, At. cbn [D.then_check].
  destruct (D.get (D.view episode) (D.service dep)) as [provider|];
    cbn [D.active_option]; [now rewrite (proj1 Eligible)|reflexivity].
Qed.

Theorem guarded_public_requirements_do_not_retarget
    s word after child later declaration parent old current :
  O.invariant s -> D.run_checked s word = Some after ->
  D.parent_generation child = Some parent ->
  D.parent_generation later = Some parent ->
  D.episode_at s parent = Some old -> D.episode_at after parent = Some current ->
  D.inherited_globals_fresh s child declaration = true ->
  D.inherited_globals_fresh after later declaration = true ->
  forall dep, In dep (D.requirements declaration) -> D.local dep = false ->
    D.find_requirement after (Some parent) dep = D.find_requirement s (Some parent) dep.
Proof.
  intros Inv Run Parent Later Old Current Guard GuardLater dep Member Public.
  rewrite (guarded_public_requirement_uses_exact_parent_capture _ _ _ _ _ _
    GuardLater Later Current Member Public).
  rewrite (guarded_public_requirement_uses_exact_parent_capture _ _ _ _ _ _
    Guard Parent Old Member Public).
  now rewrite (installed_parent_keeps_exact_view _ _ _ _ _ _ Inv Run Old Current).
Qed.

Definition local_optional dep := D.local dep && D.optional dep.

Lemma resolved_required_slot_is_present s parent deps view dep :
  D.resolve_requirements s parent deps = Some view -> In dep deps ->
  D.optional dep = false -> exists provider, D.find_requirement s parent dep = Some provider.
Proof.
  revert view. induction deps as [|head tail IH]; intros view Resolved Member Required;
    [contradiction|].
  cbn [D.resolve_requirements] in Resolved.
  destruct (D.find_requirement s parent head) as [provider|] eqn:Selection.
  - destruct Member as [<-|Member]; [now exists provider|].
    destruct (D.resolve_requirements s parent tail) as [rest|] eqn:Tail; [|discriminate].
    exact (IH _ eq_refl Member Required).
  - destruct Member as [<-|Member]; [now rewrite Required in Resolved|].
    destruct (D.optional head); [exact (IH _ Resolved Member Required)|discriminate].
Qed.

Lemma resolve_requirements_agrees_on_slots s after parent deps :
  (forall dep, In dep deps -> D.find_requirement s parent dep = D.find_requirement after parent dep) ->
  D.resolve_requirements s parent deps = D.resolve_requirements after parent deps.
Proof.
  induction deps as [|head tail IH]; intro Same; [reflexivity|].
  cbn [D.resolve_requirements]. rewrite (Same head (or_introl eq_refl)).
  rewrite IH; [reflexivity|intros dep Member; now apply Same; right].
Qed.

Lemma resolved_requirement_partition s parent (test : D.Dependency -> bool) deps view :
  D.resolve_requirements s parent deps = Some view ->
  exists chosen other,
    D.resolve_requirements s parent (filter test deps) = Some chosen /\
    D.resolve_requirements s parent (filter (fun dep => negb (test dep)) deps) = Some other /\
    length view = length chosen + length other.
Proof.
  revert view. induction deps as [|dep tail IH]; intros view Resolved.
  - injection Resolved as <-. now exists [], [].
  - cbn [D.resolve_requirements] in Resolved.
    destruct (D.find_requirement s parent dep) as [provider|] eqn:Selected.
    + destruct (D.resolve_requirements s parent tail) as [rest|] eqn:Rest; [|discriminate].
      cbn [option_map] in Resolved. injection Resolved as <-.
      destruct (IH _ eq_refl) as (chosen & other & Chosen & Other & Size).
      cbn [filter]. destruct (test dep); cbn [negb D.resolve_requirements]; rewrite Selected.
      * exists ((D.service dep, provider) :: chosen), other. rewrite Chosen, Other.
        cbn [option_map length]. repeat split; lia.
      * exists chosen, ((D.service dep, provider) :: other). rewrite Chosen, Other.
        cbn [option_map length]. repeat split; lia.
    + destruct (D.optional dep) eqn:Optional; [|discriminate].
      destruct (IH _ Resolved) as (chosen & other & Chosen & Other & Size).
      cbn [filter]. destruct (test dep); cbn [negb D.resolve_requirements];
        rewrite Selected, Optional; now exists chosen, other.
Qed.

(** Both captures are projected through the same immutable declaration.
    Public equality is slot-indexed, so no key-uniqueness assumption is needed. *)
Theorem accepted_fixed_parent_begins_preserve_fixed_capture
    history s first_state gap after next_state id child parent g next first final declaration :
  D.run_checked D.initial history = Some s ->
  D.get (D.instances s) id = Some child -> D.parent_generation child = Some parent ->
  D.definition_of s child = Some declaration ->
  D.next s (D.Begin id g first) = Some first_state ->
  D.run_checked first_state gap = Some after ->
  D.next after (D.Begin id next final) = Some next_state ->
  (forall dep, In dep (D.requirements declaration) -> D.local dep = false ->
    D.find_requirement after (Some parent) dep = D.find_requirement s (Some parent) dep) /\
  exists fixed initial_optional final_optional,
    D.resolve_requirements s (Some parent)
      (filter (fun dep => negb (local_optional dep)) (D.requirements declaration)) = Some fixed /\
    D.resolve_requirements s (Some parent)
      (filter local_optional (D.requirements declaration)) = Some initial_optional /\
    D.resolve_requirements after (Some parent)
      (filter local_optional (D.requirements declaration)) = Some final_optional /\
    length first = length initial_optional + length fixed /\
    length final = length final_optional + length fixed.
Proof.
  intros History At Parent Decl Before Gap Later.
  assert (Run : D.run_checked s (D.Begin id g first :: gap) = Some after).
  { cbn [D.run_checked]. now rewrite Before. }
  pose proof (O.accepted_run_has_exact_ownership _ _ History) as Inv.
  apply D.accepted_begin in Before as (x & row & AtX & DeclX & First & _ & Guard & _).
  apply D.accepted_begin in Later as (y & row' & AtY & DeclY & Final & _ & GuardLater & _).
  rewrite At in AtX. injection AtX as <-. rewrite Decl in DeclX. injection DeclX as <-.
  destruct (DirectAttemptFrames.DemandFrame.extant_instance_keeps_component_and_placement
    _ _ _ _ _ _ Inv Run At AtY) as [Component Placement].
  assert (ParentLater : D.parent_generation y = Some parent)
    by (unfold D.parent_generation in *; now rewrite Placement).
  assert (SameDecl : D.definition_of after y = Some declaration).
  { unfold D.definition_of in *. rewrite Component.
    exact (accepted_run_preserves_catalog_row _ _ _ _ _ Run Decl). }
  rewrite SameDecl in DeclY. injection DeclY as <-.
  unfold D.compute_view in First, Final. rewrite Decl, Parent in First.
  rewrite SameDecl, ParentLater in Final. cbn [D.then_check] in First, Final.
  destruct (D.active_id s parent) eqn:FirstActive; [|discriminate].
  destruct (D.active_id after parent) eqn:FinalActive; [|discriminate].
  pose proof FirstActive as BeforeParent. pose proof FinalActive as LaterParent.
  unfold D.active_id in BeforeParent, LaterParent.
  destruct (D.episode_at s parent) as [old|] eqn:Old; [|discriminate].
  destruct (D.episode_at after parent) as [current|] eqn:Current; [|discriminate].
  pose proof (guarded_public_requirements_do_not_retarget
    _ _ _ _ _ _ _ _ _ Inv Run Parent ParentLater Old Current Guard GuardLater) as Public.
  split; [exact Public|].
  assert (SameFixed : D.resolve_requirements s (Some parent)
    (filter (fun dep => negb (local_optional dep)) (D.requirements declaration)) =
    D.resolve_requirements after (Some parent)
      (filter (fun dep => negb (local_optional dep)) (D.requirements declaration))).
  { apply resolve_requirements_agrees_on_slots. intros dep Filtered.
    apply filter_In in Filtered as [Member Fixed].
    destruct (D.local dep) eqn:Local; [|symmetry; now apply Public].
    unfold local_optional in Fixed. rewrite Local in Fixed. cbn [andb] in Fixed.
    apply negb_true_iff in Fixed.
    destruct (resolved_required_slot_is_present _ _ _ _ _ Final Member Fixed) as [provider Resolved].
    rewrite Resolved. exact (fixed_parent_local_resolution_can_only_lose_bindings
      _ _ _ _ _ _ _ _ _ History Run Old Current FirstActive Local Resolved). }
  apply resolved_requirement_partition with (test := local_optional) in First, Final.
  destruct First as (initial_optional & fixed & InitialOptional & Fixed & BeforeSize).
  destruct Final as (final_optional & fixed' & FinalOptional & Fixed' & AfterSize).
  rewrite Fixed, Fixed' in SameFixed. injection SameFixed as <-.
  now exists fixed, initial_optional, final_optional.
Qed.

End ChildView.
Print Assumptions ChildView.retained_committed_generation_keeps_staged.
Print Assumptions ChildView.every_reachable_begun_child_has_an_already_committed_parent.
Print Assumptions ChildView.fixed_parent_nearest_private_keeps_provider_identity.
Print Assumptions ChildView.fixed_parent_local_resolution_can_only_lose_bindings.
Print Assumptions ChildView.actual_fixed_parent_child_starts_cannot_add_capture_bindings.
Print Assumptions ChildView.reachable_captures_reference_only_already_published.
Print Assumptions ChildView.inherited_global_resolution_can_only_lose_bindings.
Print Assumptions ChildView.global_only_child_view_decreases_across_accepted_replay.
Print Assumptions ChildView.two_accepted_global_only_child_begins_cannot_gain_a_binding.
Print Assumptions ChildView.accepted_fixed_parent_begins_preserve_fixed_capture.
