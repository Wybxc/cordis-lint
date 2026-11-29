(** Retirement-only closure of the actual direct scheduler boundary. *)
From Stdlib Require Import List Bool PeanoNat Lia.
Require Import DirectLifecycle DirectOwnership DirectTableDomain DirectGenerationBudget
  DirectCandidateStep DirectCandidateCausality DirectAttemptFrames FixedChildViews
  SchedulerSweep DirectRetirementFrontier SweptRetirementClosure SweptRetirementProgress DirectRetirementPotential.
Import ListNotations.

Module SweptDrain.

Definition no_activation s :=
  forall g e, DirectReplay.episode_at s g = Some e -> DirectReplay.activating e = false.

(** The scheduler has swept stale open rows, no activation is running,
    and there is no partially admitted route batch. *)
Definition boundary s :=
  Sweep.no_stale s /\ no_activation s /\ DirectReplay.active_batch (DirectReplay.routing_state s) = None.

Definition no_retiring_episode s :=
  forall g e, DirectReplay.episode_at s g = Some e -> RetirementFrontier.retiring_phase e = false.

Definition has_retiring_episode s :=
  exists g e, DirectReplay.episode_at s g = Some e /\ RetirementFrontier.retiring_phase e = true.

Section Drain.
Context {Outcome : Type}.
Context (startup_settled : DirectReplay.State -> nat -> Prop).
Context (cleanup_report : DirectReplay.State -> nat -> nat -> option Outcome).
Local Notation action := (RetirementProgress.retirement_action startup_settled cleanup_report).

Lemma retirement_frame_routing s g e command after :
  action s g e command -> DirectReplay.next s command = Some after ->
  DirectReplay.routing_state after = DirectReplay.routing_state s.
Proof. intros Move Step. destruct Move; DirectTableKeys.expose_direct_write s Step; reflexivity. Qed.

Lemma retirement_does_not_publish_or_close s actor episode command target :
  action s actor episode command ->
  ~ CandidateStep.publishes command target /\
  ~ CandidateStep.closes command target.
Proof. destruct 1; cbn [CandidateStep.publishes CandidateStep.closes]; tauto. Qed.

Lemma active_id_reads_active_payload s g :
  DirectReplay.active_id s g =
    match CandidateStep.active_payload s g with
    | Some _ => true | None => false
    end.
Proof.
  unfold DirectReplay.active_id, CandidateStep.active_payload.
  destruct (DirectReplay.episode_at s g) as [e|]; cbn [DirectReplay.then_check]; [|reflexivity].
  unfold CandidateStep.if_active. now destruct (DirectReplay.active e).
Qed.

Lemma retirement_frames_active_ids s actor episode command after :
  Ownership.invariant s -> action s actor episode command -> DirectReplay.next s command = Some after ->
  forall g, DirectReplay.active_id after g = DirectReplay.active_id s g.
Proof.
  intros Inv Move Step g. rewrite !active_id_reads_active_payload.
  rewrite (CandidateStep.accepted_step_projects_active_payload _ _ _ _ Step Inv).
  now destruct Move.
Qed.

Lemma retirement_frames_export_selection word s actor episode command after :
  DirectReplay.run_checked DirectReplay.initial word = Some s ->
  action s actor episode command -> DirectReplay.next s command = Some after ->
  forall name, DirectReplay.select_export after name = DirectReplay.select_export s name.
Proof.
  intros History Move Step name.
  pose proof (Ownership.accepted_run_has_exact_ownership _ _ History) as Inv.
  pose proof (CandidateStep.accepted_run_catalog_total _ _ History) as Total.
  pose proof (DirectTableKeys.accepted_run_has_unique_keys _ _ History) as [UniqueI UniqueE].
  destruct (DirectTableKeys.accepted_step_preserves_tables _ _ _ Step UniqueI UniqueE) as [[_ UniqueNew] _].
  destruct (CandidateCausality.option_nat_eq_dec
    (DirectReplay.select_export after name) (DirectReplay.select_export s name)) as [Same | Different]; [exact Same|].
  exfalso.
  destruct (CandidateCausality.different_export_selections_have_candidate_difference
    after s name UniqueNew UniqueE Different) as ([g rank] & [[InOld NotNew] | [InNew NotOld]]).
  all: destruct (CandidateStep.accepted_step_exact_candidate_change
    s command after name g Step Inv Total UniqueI UniqueE) as [Same | [[Publish _] | [Close _]]];
    try solve [destruct (retirement_does_not_publish_or_close _ _ _ _ g Move); contradiction].
  - apply NotNew. apply CandidateStep.candidate_membership_uses_lookup; [exact UniqueNew|].
    rewrite Same. now apply CandidateStep.candidate_membership_uses_lookup.
  - apply NotOld. apply CandidateStep.candidate_membership_uses_lookup; [exact UniqueE|].
    rewrite <- Same. now apply CandidateStep.candidate_membership_uses_lookup.
Qed.

Lemma retirement_open_episode_keeps_phase s actor episode command after g latest :
  action s actor episode command -> DirectReplay.next s command = Some after ->
  DirectReplay.episode_at after g = Some latest -> DirectReplay.open_phase latest = true ->
  exists old, DirectReplay.episode_at s g = Some old /\ DirectReplay.phase old = DirectReplay.phase latest.
Proof.
  intros Move Step Later Open.
  pose proof (DirectBudget.accepted_direct_step_projects_generation_observation _ _ _ Step) as [_ [_ Index]].
  specialize (Index g).
  assert (Phase : DirectBudget.phase_at after g = Some (DirectReplay.phase latest)) by (unfold DirectBudget.phase_at; now rewrite Later).
  rewrite Phase in Index. clear Phase.
  destruct Move; cbn [DirectBudget.advance_phase] in Index.
  all: try match type of Index with
  | context [DirectBudget.phase_write ?target ?query _ _] =>
      unfold DirectBudget.phase_write in Index; destruct (target =? query)
  end.
  all: try solve [unfold DirectReplay.open_phase in Open; destruct (DirectReplay.phase latest); cbn in *; congruence].
  all: unfold DirectBudget.phase_at in Index;
    destruct (DirectReplay.episode_at s g) as [old|] eqn:Prior; [|discriminate];
    cbn [option_map] in Index; injection Index as Exact; now exists old.
Qed.

Lemma retirement_owner_keeps_wanted s actor episode command after id old latest :
  action s actor episode command -> DirectReplay.next s command = Some after ->
  DirectReplay.get (DirectReplay.instances s) id = Some old -> DirectReplay.get (DirectReplay.instances after) id = Some latest ->
  DirectReplay.is_wanted old = DirectReplay.is_wanted latest.
Proof.
  intros Move Step Prior Later. destruct Move; DirectTableKeys.expose_direct_write s Step.
  all: cbn [DirectReplay.set_instance DirectReplay.with_instances DirectReplay.with_episodes DirectReplay.set_episode DirectReplay.instances] in Later.
  all: try solve [rewrite Prior in Later; congruence].
  - destruct (Nat.eq_dec id0 id) as [-> | Other].
    + now rewrite DirectReplay.get_drop_same in Later.
    + rewrite DirectBudget.looked_up_drop_preserves_other in Later by exact Other.
      now rewrite Prior in Later; injection Later as <-.
  - rewrite Ownership.put_get in Later.
    destruct (DirectReplay.owner_instance e =? id) eqn:Same; [|now rewrite Prior in Later; injection Later as <-].
    apply Nat.eqb_eq in Same as <-. injection Later as <-.
    match goal with
    | Found : DirectReplay.instance_of s e = Some ?row |- _ =>
        unfold DirectReplay.instance_of in Found; rewrite Prior in Found; now injection Found as <-
    end.
Qed.

Lemma ready_dependencies_unchanged s after parent :
  (forall dep, DirectReplay.find_requirement after parent dep = DirectReplay.find_requirement s parent dep) ->
  forall deps, DirectReplay.resolve_requirements after parent deps = DirectReplay.resolve_requirements s parent deps.
Proof.
  intro Same. induction deps as [|dep rest IH]; [reflexivity|].
  cbn [DirectReplay.resolve_requirements]. now rewrite Same, IH.
Qed.

Lemma retirement_frames_active_parent_requirement
    word s actor episode command after parent dep :
  DirectReplay.run_checked DirectReplay.initial word = Some s ->
  action s actor episode command -> DirectReplay.next s command = Some after ->
  (forall g, parent = Some g -> DirectReplay.active_id s g = true) ->
  DirectReplay.find_requirement after parent dep = DirectReplay.find_requirement s parent dep.
Proof.
  intros History Move Step Parents.
  pose proof (Ownership.accepted_run_has_exact_ownership _ _ History) as Inv.
  pose proof (retirement_frames_active_ids _ _ _ _ _ Inv Move Step) as Active.
  unfold DirectReplay.find_requirement, DirectReplay.active_option.
  destruct parent as [parent|].
  - pose proof (Parents parent eq_refl) as ParentActive. clear Parents.
    assert (Foundation : DirectReplay.run_checked s [command] = Some after) by (cbn [DirectReplay.run_checked]; now rewrite Step).
    assert (ParentActiveAfter : DirectReplay.active_id after parent = true) by now rewrite Active.
    unfold DirectReplay.active_id in ParentActiveAfter.
    destruct (DirectReplay.episode_at after parent) as [future|] eqn:AfterParent; [|discriminate].
    pose proof ParentActive as BeforeActive. unfold DirectReplay.active_id in BeforeActive.
    destruct (DirectReplay.episode_at s parent) as [old|] eqn:BeforeParent; [|discriminate].
    destruct (DirectReplay.local dep) eqn:Local.
    + destruct (ChildView.fixed_parent_nearest_private_keeps_provider_identity
        _ _ _ _ _ _ _ (DirectReplay.service dep) History Foundation BeforeParent AfterParent ParentActive) as [Nearest _].
      rewrite Nearest. destruct (DirectReplay.nearest_private s _ _ _); [now rewrite Active|reflexivity].
    + cbn [DirectReplay.then_check].
      destruct (EpisodeFrame.live_episode_preserves_capture_and_attributes_retirement
        _ _ _ _ _ _ Inv Step BeforeParent AfterParent) as [_ [View _]].
      rewrite <- View. destruct (DirectReplay.get (DirectReplay.view old) (DirectReplay.service dep)); [now rewrite Active|reflexivity].
  - destruct (DirectReplay.local dep) eqn:Local; [now destruct (length (DirectReplay.instances after)), (length (DirectReplay.instances s))|].
    rewrite (retirement_frames_export_selection _ _ _ _ _ _ History Move Step).
    destruct (DirectReplay.select_export s (DirectReplay.service dep)); [now rewrite Active|reflexivity].
Qed.

Lemma retirement_keeps_current_view word s actor episode command after
    instance old latest view :
  DirectReplay.run_checked DirectReplay.initial word = Some s ->
  action s actor episode command -> DirectReplay.next s command = Some after ->
  DirectReplay.get (DirectReplay.instances s) instance = Some old -> DirectReplay.get (DirectReplay.instances after) instance = Some latest ->
  DirectReplay.compute_view s old = Some view -> DirectReplay.compute_view after latest = Some view.
Proof.
  intros History Move Step Before After View.
  assert (Single : DirectReplay.run_checked s [command] = Some after) by (cbn [DirectReplay.run_checked]; now rewrite Step).
  pose proof (Ownership.accepted_run_has_exact_ownership _ _ History) as Inv.
  destruct (DemandFrame.extant_instance_keeps_component_and_placement
    _ _ _ _ _ _ Inv Single Before After) as [Component Place].
  assert (Parent : DirectReplay.parent_generation old = DirectReplay.parent_generation latest)
    by (unfold DirectReplay.parent_generation; now rewrite Place).
  assert (Parents : forall g, DirectReplay.parent_generation old = Some g -> DirectReplay.active_id s g = true).
  { intros g Found. exact (SweptRetirement.computed_parent_is_active _ _ _ _ View Found). }
  unfold DirectReplay.compute_view in View |- *.
  destruct (DirectReplay.definition_of s old) as [declaration|] eqn:Declared; [|discriminate].
  assert (NewDefinition : DirectReplay.definition_of after latest = Some declaration).
  { unfold DirectReplay.definition_of in *. rewrite Component.
    exact (ChildView.existing_catalog_row_is_preserved _ _ _ _ _ Step Declared). }
  rewrite NewDefinition. cbn [DirectReplay.then_check] in View |- *. rewrite <- Parent.
  rewrite (ready_dependencies_unchanged s after (DirectReplay.parent_generation old)
    (fun dep => retirement_frames_active_parent_requirement _ _ _ _ _ _ _ dep History Move Step Parents)).
  destruct (DirectReplay.parent_generation old) as [g|] eqn:Found; [|exact View].
  rewrite (retirement_frames_active_ids _ _ _ _ _ Inv Move Step), (Parents g eq_refl).
  now rewrite (Parents g eq_refl) in View.
Qed.

Lemma retirement_keeps_swept_episode_current word s actor episode command after g latest :
  DirectReplay.run_checked DirectReplay.initial word = Some s -> Sweep.no_stale s ->
  action s actor episode command -> DirectReplay.next s command = Some after ->
  DirectReplay.episode_at after g = Some latest -> Sweep.sweeping latest = true ->
  DirectReplay.current after latest = true.
Proof.
  intros History Swept Move Step Later Open.
  destruct (retirement_open_episode_keeps_phase _ _ _ _ _ _ _ Move Step Later
    (Sweep.sweeping_is_open _ Open)) as (old & Before & SamePhase).
  assert (EarlierOpen : Sweep.sweeping old = true).
  { unfold Sweep.sweeping, DirectReplay.starting, DirectReplay.active in *. now rewrite SamePhase. }
  pose proof (Ownership.accepted_run_has_exact_ownership _ _ History) as Inv.
  pose proof (SweptRetirement.sweep_fixed_point_keeps_open_rows_current
    _ _ _ Inv Swept Before EarlierOpen) as Current.
  pose proof (Ownership.accepted_step_preserves_exact_ownership _ _ _ Step Inv) as AfterInv.
  destruct (Ownership.episode_has_exact_pointer _ _ _ Inv Before) as (row & Owner & _).
  destruct (Ownership.episode_has_exact_pointer _ _ _ AfterInv Later) as (new_row & NewOwner & _).
  destruct (EpisodeFrame.live_episode_preserves_capture_and_attributes_retirement
    _ _ _ _ _ _ Inv Step Before Later) as (SameOwner & SameView & Retire).
  unfold DirectReplay.current in Current |- *. rewrite Owner in Current. rewrite NewOwner.
  unfold DirectReplay.same_target in Current |- *.
  apply andb_true_iff in Current as [Target Staying].
  apply andb_true_iff in Target as [Wanted Target].
  apply negb_true_iff in Staying.
  destruct (DirectReplay.compute_view s row) as [v|] eqn:View; [|discriminate].
  assert (NextOwner : DirectReplay.get (DirectReplay.instances after) (DirectReplay.owner_instance old) = Some new_row).
  { rewrite SameOwner. exact NewOwner. }
  rewrite (retirement_keeps_current_view _ _ _ _ _ _ _ _ _ _
             History Move Step Owner NextOwner View).
  rewrite <- SameView, Target.
  assert (StillWanted : DirectReplay.is_wanted new_row = true).
  { rewrite <- (retirement_owner_keeps_wanted _ _ _ _ _ _ _ _ Move Step Owner NextOwner).
    exact Wanted. }
  assert (StillOpen : DirectReplay.retire latest = false).
  { destruct (DirectReplay.retire latest) eqn:Request; [|reflexivity].
    destruct (Retire eq_refl) as [Already|Impossible]; [congruence|].
    destruct Move; discriminate. }
  now rewrite StillWanted, StillOpen.
Qed.

Theorem accepted_retirement_preserves_swept_boundary word s actor episode command after :
  DirectReplay.run_checked DirectReplay.initial word = Some s -> boundary s ->
  action s actor episode command -> DirectReplay.next s command = Some after -> boundary after.
Proof.
  intros History (NoStale & Outside & Idle) Move Step.
  split; [|split].
  - intros id _. destruct (Sweep.stale_here after id) as [g|] eqn:Stale; [|reflexivity].
    destruct (Sweep.stale_here_exact _ _ _ Stale) as (_ & latest & _ & _ & Later & Open & NotCurrent).
    pose proof (retirement_keeps_swept_episode_current _ _ _ _ _ _ _ _
      History NoStale Move Step Later Open) as Current. congruence.
  - unfold no_activation. intros g latest At.
    destruct (DirectReplay.activating latest) eqn:Now; [|reflexivity].
    assert (DirectReplay.open_phase latest = true) by
      (unfold DirectReplay.activating, DirectReplay.open_phase in *; now destruct (DirectReplay.phase latest)).
    destruct (retirement_open_episode_keeps_phase _ _ _ _ _ _ _ Move Step At H) as (old & Before & Phase).
    specialize (Outside _ _ Before). unfold DirectReplay.activating in *. rewrite Phase, Now in Outside. discriminate.
  - now rewrite (retirement_frame_routing _ _ _ _ _ Move Step).
Qed.

Theorem accepted_retirement_word_preserves_swept_boundary
    history s moves final :
  DirectReplay.run_checked DirectReplay.initial history = Some s -> boundary s ->
  RetirementPotential.cleanup_word startup_settled cleanup_report s moves final -> boundary final.
Proof.
  intros Before Stable Suffix. revert history Before Stable.
  induction Suffix as [s | s g episode command after moves final Move Step Suffix IH];
    intros history Before Stable; [exact Stable|].
  apply (IH (history ++ [command])).
  - eapply Ownership.accepted_run_append; [exact Before|]. cbn [DirectReplay.run_checked]. now rewrite Step.
  - exact (accepted_retirement_preserves_swept_boundary history s g episode command after Before Stable Move Step).
Qed.

Lemma no_retiring_episode_or_present word s :
  DirectReplay.run_checked DirectReplay.initial word = Some s ->
  no_retiring_episode s \/ has_retiring_episode s.
Proof.
  intros History.
  destruct (existsb (fun row => RetirementFrontier.retiring_phase (snd row)) (DirectReplay.episodes s)) eqn:Any.
  - right. apply existsb_exists in Any as ([g e] & Listed & Retiring).
    exists g, e. split; [|exact Retiring].
    apply Ownership.unique_entry_in_table_is_exact_lookup; [|exact Listed].
    exact (proj2 (DirectTableKeys.accepted_run_has_unique_keys _ _ History)).
  - left. intros g e At. destruct (RetirementFrontier.retiring_phase e) eqn:Retiring; [|reflexivity].
    assert (Listed : In (g,e) (DirectReplay.episodes s)) by now apply DirectReplay.get_recorded.
    assert (SomeRetiring : existsb (fun row => RetirementFrontier.retiring_phase (snd row)) (DirectReplay.episodes s) = true).
    { apply existsb_exists. exists (g,e). now split. }
    congruence.
Qed.

Definition ready_along_drain s :=
  forall moves intermediate, RetirementPotential.cleanup_word startup_settled cleanup_report s moves intermediate ->
    has_retiring_episode intermediate ->
    exists g e, RetirementProgress.frontier intermediate g e /\ RetirementProgress.host_ready startup_settled cleanup_report intermediate g e.

(** One frontier must be ready at each reachable retirement state. In
    particular, the host may need to settle a fresh result after Claim. *)
Theorem host_ready_drain_reaches_no_retiring_episode s :
  forall history,
  DirectReplay.run_checked DirectReplay.initial history = Some s -> boundary s ->
  ready_along_drain s ->
  exists moves final,
    RetirementPotential.cleanup_word startup_settled cleanup_report s moves final /\ boundary final /\ no_retiring_episode final.
Proof.
  induction s as [s Smaller] using
    (well_founded_induction (RetirementPotential.cleanup_only_continuations_are_well_founded startup_settled cleanup_report)).
  intros history History Stable Ready.
  destruct (no_retiring_episode_or_present _ _ History) as [Complete|More].
  - exists [], s. split; [constructor|now split].
  - destruct (Ready [] s (RetirementPotential.cleanup_empty _ _ _) More) as (g & episode & Front & HereReady).
    destruct (RetirementProgress.ready_structural_frontier_has_actual_next startup_settled cleanup_report
      history s g episode History (proj2 (proj2 Stable)) Front HereReady) as (command & after & Move & Step).
    assert (Progress : RetirementPotential.cleanup_transition startup_settled cleanup_report after s)
      by (exists g, episode, command; now split).
    assert (NextHistory : DirectReplay.run_checked DirectReplay.initial (history ++ [command]) = Some after).
    { eapply Ownership.accepted_run_append; [exact History|]. cbn [DirectReplay.run_checked]. now rewrite Step. }
    assert (NextBoundary : boundary after).
    { exact (accepted_retirement_preserves_swept_boundary history s g episode command after History Stable Move Step). }
    assert (NextReady : ready_along_drain after).
    { intros moves intermediate Tail MoreAt.
      apply (Ready (command :: moves) intermediate); [|exact MoreAt].
      eapply RetirementPotential.cleanup_cons; eassumption. }
    destruct (Smaller after Progress _ NextHistory NextBoundary NextReady)
      as (moves & final & Tail & FinalBoundary & Done).
    exists (command :: moves), final. split; [|now split].
    eapply RetirementPotential.cleanup_cons; eassumption.
Qed.

Corollary actual_retirement_suffix_reaches_boundary_within_credit history s :
  DirectReplay.run_checked DirectReplay.initial history = Some s -> boundary s ->
  ready_along_drain s ->
  exists moves final, DirectReplay.run_checked s moves = Some final /\
    boundary final /\ no_retiring_episode final /\ length moves + RetirementPotential.potential final <= RetirementPotential.potential s.
Proof.
  intros History Stable Ready.
  destruct (host_ready_drain_reaches_no_retiring_episode s history History Stable Ready)
    as (moves & final & Tail & FinalBoundary & Done).
  destruct (RetirementPotential.finite_cleanup_word_is_accepted_and_within_credit _ _ _ _ _ Tail) as [Accepted Bound].
  exists moves, final. split; [exact Accepted|]. split; [exact FinalBoundary|]. now split.
Qed.
End Drain.
End SweptDrain.

Print Assumptions SweptDrain.accepted_retirement_preserves_swept_boundary.
Print Assumptions SweptDrain.accepted_retirement_word_preserves_swept_boundary.
Print Assumptions SweptDrain.host_ready_drain_reaches_no_retiring_episode.
Print Assumptions SweptDrain.actual_retirement_suffix_reaches_boundary_within_credit.
