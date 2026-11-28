(** Exact child view persistence for a captured generation parent. *)
From Stdlib Require Import List Bool PeanoNat Lia.
Require DirectLifecycle DirectGenerationBudget DirectPhaseRank DirectTableDomain DirectOwnership DirectAttemptFrames DirectCandidateStep.
Import ListNotations.

Module ChildView.
Module D := DirectLifecycle.DirectReplay.
Module G := DirectGenerationBudget.DirectBudget.
Module P := DirectPhaseRank.PhaseRank.
Module K := DirectTableDomain.DirectTableKeys.
Module O := DirectOwnership.Ownership.
Module E := DirectAttemptFrames.EpisodeFrame.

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

Lemma published_generation_does_not_publish_again s command after g :
  D.next s command = Some after -> published_at_least s g -> command <> D.Publish g.
Proof.
  intros Step Age ->. pose proof (G.accepted_direct_step_projects_generation_observation _ _ _ Step)
    as [_ [Allowed _]]. cbn [G.admitted_phase] in Allowed. unfold published_at_least, P.rank in Age.
  destruct (D.member g (D.used_generations s)); [|lia].
  destruct Allowed as [Before|Before]; rewrite Before in Age; cbn [P.index] in Age; lia.
Qed.

Lemma active_payload_can_only_disappear s command after g :
  O.invariant s -> D.next s command = Some after -> published_at_least s g ->
  DirectCandidateStep.CandidateStep.active_payload after g = DirectCandidateStep.CandidateStep.active_payload s g \/ DirectCandidateStep.CandidateStep.active_payload after g = None.
Proof.
  intros Inv Step Age. pose proof (published_generation_does_not_publish_again _ _ _ g Step Age) as NoPublish.
  rewrite (DirectCandidateStep.CandidateStep.accepted_step_projects_active_payload _ _ _ g Step Inv).
  destruct command; cbn [DirectCandidateStep.CandidateStep.projected_payload]; try (now left).
  - destruct (generation =? g) eqn:Same; [|now left]. apply Nat.eqb_eq in Same as ->. contradiction.
  - destruct (D.member g newly_closed); auto.
Qed.

Lemma accepted_run_active_payload_can_only_disappear s word after g :
  O.invariant s -> D.run_checked s word = Some after -> published_at_least s g ->
  DirectCandidateStep.CandidateStep.active_payload after g = DirectCandidateStep.CandidateStep.active_payload s g \/ DirectCandidateStep.CandidateStep.active_payload after g = None.
Proof.
  revert s. induction word as [|command rest IH]; intros s Inv Run Age; cbn [D.run_checked] in Run.
  - injection Run as <-. now left.
  - destruct (D.next s command) as [middle|] eqn:Step; [|discriminate]. cbn [D.then_check] in Run.
    pose proof (O.accepted_step_preserves_exact_ownership _ _ _ Step Inv) as MiddleInv.
    pose proof (accepted_step_preserves_published_age _ _ _ g Step Age) as Known.
    destruct (active_payload_can_only_disappear _ _ _ _ Inv Step Age) as [Stable|Gone];
      destruct (IH _ MiddleInv Run Known); [left|right|right|right]; congruence.
Qed.

Lemma an_existing_active_parent_keeps_owner_and_staged s word after parent old future :
  O.invariant s -> D.run_checked s word = Some after ->
  D.episode_at s parent = Some old -> D.episode_at after parent = Some future ->
  D.active old = true -> D.active future = true ->
  D.owner_instance future = D.owner_instance old /\ D.staged future = D.staged old.
Proof.
  intros Inv Run Old Future WasActive NowActive. assert (Age : published_at_least s parent).
  { unfold published_at_least. assert (D.active_id s parent = true) by (unfold D.active_id; now rewrite Old).
    rewrite (actively_published_rank _ _ Inv H). lia. }
  destruct (accepted_run_active_payload_can_only_disappear _ _ _ _ Inv Run Age) as [Stable|Gone];
    unfold DirectCandidateStep.CandidateStep.active_payload, DirectCandidateStep.CandidateStep.if_active in *; rewrite ?Old, ?Future in *; cbn [D.then_check] in *;
    rewrite ?WasActive, ?NowActive in *; [|discriminate].
  unfold DirectCandidateStep.CandidateStep.payload in Stable. inversion Stable. auto.
Qed.

Lemma immediate_parent_private_lane_resolves_to_parent s parent episode key dep :
  O.invariant s -> D.episode_at s parent = Some episode -> D.active episode = true ->
  D.private_here s episode key = true -> D.service dep = key -> D.local dep = true ->
  D.find_requirement s (Some parent) dep = Some parent.
Proof.
  intros Inv Found Active Private Key Local.
  destruct (O.episode_has_exact_pointer _ _ _ Inv Found) as (owner & Owned & _).
  assert (LiveRows : length (D.instances s) <> 0).
  { destruct (D.instances s) eqn:Rows; [|discriminate]. unfold D.instance_of in Owned. now rewrite Rows in Owned. }
  unfold D.find_requirement. rewrite Local, Key. destruct (length (D.instances s)); [contradiction|].
  cbn [D.nearest_private]. rewrite Found. cbn [D.then_check]. rewrite Private.
  unfold D.active_option, D.active_id. now rewrite Found, Active.
Qed.

Theorem active_parent_keeps_immediate_private_bindings s word after parent old future key :
  O.invariant s -> D.run_checked s word = Some after ->
  D.episode_at s parent = Some old -> D.episode_at after parent = Some future ->
  D.active old = true -> D.active future = true -> D.private_here s old key = true ->
  D.private_here after future key = true.
Proof.
  intros Inv Run Old Future WasActive NowActive Private.
  destruct (an_existing_active_parent_keeps_owner_and_staged _ _ _ _ _ _ Inv Run Old Future WasActive NowActive)
    as [Owner Staged].
  assert (LaterInv : O.invariant after) by (eapply O.accepted_run_preserves_exact_ownership; eassumption).
  destruct (O.episode_has_exact_pointer _ _ _ Inv Old) as (earlier & At & _).
  destruct (O.episode_has_exact_pointer _ _ _ LaterInv Future) as (later & There & _).
  unfold D.instance_of in At, There. rewrite Owner in There.
  destruct (DirectAttemptFrames.DemandFrame.extant_instance_keeps_component_and_placement _ _ _ _ _ _ Inv Run At There) as [Component _].
  unfold D.private_here, D.episode_definition in *.
  rewrite Staged, Owner, There. rewrite At in Private. cbn [D.then_check] in *.
  apply andb_true_iff in Private as [Provided Declared]. rewrite Provided. cbn [andb].
  unfold D.definition_of in *. rewrite Component.
  destruct (D.get (D.declarations s) (D.component earlier)) as [row|] eqn:Declaration; [|discriminate].
  rewrite (accepted_run_preserves_catalog_row _ _ _ _ _ Run Declaration). exact Declared.
Qed.

Definition shares_immediate_private_lanes s parent row :=
  forall e dep, D.episode_at s parent = Some e -> In dep (D.requirements row) -> D.local dep = true ->
    D.private_here s e (D.service dep) = true.

Theorem fixed_child_view_with_immediate_private_lanes_decreases
    history s word after x y row parent first final :
  D.run_checked D.initial history = Some s -> D.run_checked s word = Some after ->
  D.parent_generation x = Some parent -> D.parent_generation y = Some parent ->
  D.component x = D.component y -> D.definition_of s x = Some row ->
  shares_immediate_private_lanes s parent row ->
  D.compute_view s x = Some first -> D.compute_view after y = Some final ->
  ViewSubsequence final first /\ (final <> first -> length final < length first).
Proof.
  intros History Run ParX ParY Component Earlier Private First Final.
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
    intros dep provider Member Eventual.
    unfold D.active_id in ActiveFirst, ActiveFinal.
    destruct (D.episode_at s parent) as [old|] eqn:AtFirst; [|discriminate].
    destruct (D.episode_at after parent) as [future|] eqn:AtFinal; [|discriminate].
    destruct (D.local dep) eqn:Local.
    - assert (PrivateFirst := Private old dep AtFirst Member Local).
      assert (PrivateFinal : D.private_here after future (D.service dep) = true).
      { eapply active_parent_keeps_immediate_private_bindings; eassumption. }
      pose proof (O.accepted_run_preserves_exact_ownership _ _ _ Run Inv) as InvFinal.
      pose proof (immediate_parent_private_lane_resolves_to_parent _ _ _ _ _ InvFinal AtFinal ActiveFinal
        PrivateFinal eq_refl Local) as Actual. rewrite Actual in Eventual. injection Eventual as <-.
      eapply immediate_parent_private_lane_resolves_to_parent;
        [exact Inv|exact AtFirst|exact ActiveFirst|exact PrivateFirst|reflexivity|exact Local].
    - eapply inherited_global_resolution_can_only_lose_bindings; eassumption. }
  split; [exact Sub|]. intro Different. pose proof (subsequence_never_grows _ _ Sub).
  assert (UnequalLengths : length final <> length first) by (intro; apply Different; now apply equal_length_subsequence_is_equal).
  lia.
Qed.

Theorem actual_fixed_parent_child_starts_cannot_add_capture_bindings
    history s first_state tail after final_state id child row g next parent first final :
  D.run_checked D.initial history = Some s ->
  D.get (D.instances s) id = Some child -> D.parent_generation child = Some parent ->
  D.definition_of s child = Some row -> shares_immediate_private_lanes s parent row ->
  D.next s (D.Begin id g first) = Some first_state ->
  D.run_checked first_state tail = Some after ->
  D.next after (D.Begin id next final) = Some final_state ->
  ViewSubsequence final first /\ (final <> first -> length final < length first).
Proof.
  intros History FirstLookup Parent Decl Private Begin Tail BeginAgain.
  assert (Run : D.run_checked s (D.Begin id g first :: tail) = Some after).
  { cbn [D.run_checked]. now rewrite Begin. }
  pose proof (O.accepted_run_has_exact_ownership _ _ History) as Inv.
  apply D.accepted_begin in Begin as (x & _ & At & _ & View & _).
  apply D.accepted_begin in BeginAgain as (y & _ & There & _ & View' & _).
  rewrite FirstLookup in At. injection At as <-.
  destruct (DirectAttemptFrames.DemandFrame.extant_instance_keeps_component_and_placement _ _ _ _ _ _ Inv Run FirstLookup There)
    as [Component Placement].
  assert (ParentLater : D.parent_generation y = Some parent) by (unfold D.parent_generation in *; now rewrite Placement).
  exact (fixed_child_view_with_immediate_private_lanes_decreases history s _ after child y row parent first final
    History Run Parent ParentLater (eq_sym Component) Decl Private View View').
Qed.

End ChildView.
Print Assumptions ChildView.reachable_captures_reference_only_already_published.
Print Assumptions ChildView.inherited_global_resolution_can_only_lose_bindings.
Print Assumptions ChildView.global_only_child_view_decreases_across_accepted_replay.
Print Assumptions ChildView.two_accepted_global_only_child_begins_cannot_gain_a_binding.
Print Assumptions ChildView.active_parent_keeps_immediate_private_bindings.
Print Assumptions ChildView.fixed_child_view_with_immediate_private_lanes_decreases.
Print Assumptions ChildView.actual_fixed_parent_child_starts_cannot_add_capture_bindings.
