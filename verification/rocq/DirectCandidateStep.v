(** Public candidate membership changes at accepted physical visibility cuts.
    Each change retains the actual provider generation, including descendants
    in an atomic close. The lookup projection tracks priorities as well. *)
From Stdlib Require Import List Bool PeanoNat Permutation.
Require DirectLifecycle DirectGenerationBudget DirectTableDomain DirectOwnership RankedRootViews.
Import ListNotations.

Module CandidateStep.
Module D := DirectLifecycle.DirectReplay.
Module G := DirectGenerationBudget.DirectBudget.
Module K := DirectTableDomain.DirectTableKeys.
Module O := DirectOwnership.Ownership.
Module R := RankedRootViews.RootViewRank.

Definition payload e := (D.owner_instance e, D.staged e).
Definition if_active e := if D.active e then Some (payload e) else None.
Definition active_payload s g := D.then_check (D.episode_at s g) if_active.
Definition projected_payload s command g :=
  match command with
  | D.Publish publisher =>
      if publisher =? g then option_map payload (D.episode_at s g) else active_payload s g
  | D.Close _ members =>
      if D.member g members then None else active_payload s g
  | _ => active_payload s g
  end.

Lemma reported_member_exact s root members g :
  Permutation members (D.closing_tree s (S (length (D.instances s))) root) ->
  D.member g members = D.member g (D.closing_tree s (S (length (D.instances s))) root).
Proof.
  intro Equal. destruct (D.member g members) eqn:Reported, (D.member g (D.closing_tree s (S (length (D.instances s))) root)) eqn:Actual; try reflexivity.
  - apply D.member_spec in Reported. apply D.member_false_spec in Actual.
    exfalso. apply Actual. eapply Permutation_in; eassumption.
  - apply D.member_false_spec in Reported. apply D.member_spec in Actual.
    exfalso. apply Reported. exact (Permutation_in g (Permutation_sym Equal) Actual).
Qed.

Lemma close_payload_exact s root members after g :
  D.next s (D.Close root members) = Some after ->
  active_payload after g = projected_payload s (D.Close root members) g.
Proof.
  intro Step. apply D.atomic_close_checks_exact_tree in Step as [Equal ->].
  unfold projected_payload, active_payload, D.episode_at, D.close_batch.
  cbn [D.with_instances D.with_episodes D.episodes].
  rewrite G.close_map_get, (reported_member_exact _ _ _ _ Equal).
  destruct (D.member g _) eqn:Closed; destruct (D.get (D.episodes s) g); reflexivity.
Qed.

Local Ltac write_payload :=
  cbn [projected_payload];
  unfold active_payload, D.episode_at;
  cbn [ D.with_instances D.with_episodes D.with_calls D.with_routing D.set_instance
    D.set_episode D.add_instance D.add_episode D.add_token D.add_call D.episodes];
  try rewrite O.put_get;
  try rewrite O.drop_get;
  try reflexivity.

Theorem accepted_step_projects_active_payload s command after g :
  D.next s command = Some after -> O.invariant s ->
  active_payload after g = projected_payload s command g.
Proof.
  intros Step Inv.
  pose proof (G.accepted_direct_step_projects_generation_observation _ _ _ Step) as [_ [Allowed _]].
  destruct command; try solve [now apply close_payload_exact].
  all: cbn [G.admitted_phase] in Allowed.
  all: K.expose_direct_write s Step.
  all: write_payload.
  all: try match goal with |- context [if ?target =? ?g then _ else _] =>
    destruct (target =? g) eqn:Same; [apply Nat.eqb_eq in Same; subst g|]; try reflexivity
  end.
  all: try match goal with At : D.episode_at _ _ = Some _ |- _ =>
    unfold D.episode_at in At; rewrite At; cbn [D.then_check option_map]; try reflexivity
  end.
  all: try solve [unfold if_active, payload; cbn [D.active D.phase D.owner_instance D.staged
    D.request_retire D.debit D.finish_frame D.allocate_child D.push_owned D.set_startup_queue
    D.update_startup D.set_phase D.set_journal]; destruct (D.phase e); reflexivity].
  all: try match goal with Located : D.get (D.episodes ?source) _ = Some _,
      Phase : G.phase_at _ _ = Some _ |- _ =>
    unfold G.phase_at, D.episode_at in Phase; rewrite Located in Phase;
    cbn [option_map] in Phase; injection Phase as Phase
  end.
  all: try solve [unfold if_active, D.active; cbn [D.phase D.set_phase]; rewrite Allowed; reflexivity].
  - destruct (D.get (D.episodes s) generation) as [old|] eqn:Already; [|reflexivity].
    exfalso. apply Allowed. eapply O.generation_history; eassumption.
  - assert (Activates : D.activating e = true).
    { unfold D.may_effect in Guard. rewrite !andb_true_iff in Guard. tauto. }
    unfold D.activating in Activates. unfold if_active, D.active. cbn [D.provide D.phase].
    now destruct (D.phase e).
  - assert (Starts : D.starting e = true).
    { unfold D.current_startup in Guard. rewrite !andb_true_iff in Guard. tauto. }
    unfold D.starting in Starts. unfold if_active, D.active. cbn [D.update_startup D.phase].
    now destruct (D.phase e).
Qed.

Definition component_at s instance := option_map D.component (D.get (D.instances s) instance).

Definition without_removed_component command i (component : nat) :=
  match command with D.Remove removed => if removed =? i then None else Some component
  | _ => Some component end.

Lemma close_component_frames s root members after instance :
  D.next s (D.Close root members) = Some after ->
  component_at after instance = component_at s instance.
Proof.
  intro Step. apply D.atomic_close_checks_exact_tree in Step as [_ ->].
  unfold component_at, D.close_batch. cbn [D.with_instances D.with_episodes D.instances].
  rewrite O.lookup_map_values. destruct (D.get (D.instances s) instance) as [row|]; [|reflexivity].
  cbn [option_map]. destruct (D.parent_generation row) as [parent|]; [|reflexivity].
  destruct (D.member parent _); reflexivity.
Qed.

Theorem accepted_step_existing_component_frames s command after i component :
  D.next s command = Some after -> O.invariant s ->
  component_at s i = Some component ->
  component_at after i = without_removed_component command i component.
Proof.
  intros Step Inv Before. destruct command;
    try solve [rewrite (close_component_frames _ _ _ _ _ Step); exact Before].
  all: K.expose_direct_write s Step.
  all: unfold component_at in *.
  all: cbn [without_removed_component D.with_instances D.with_episodes D.with_calls D.with_routing
    D.set_instance D.set_episode D.add_instance D.add_episode D.add_token D.add_call D.instances].
  all: try rewrite O.put_get; try rewrite O.drop_get; try exact Before.
  all: try match goal with |- context [if ?target =? ?i then _ else _] =>
    destruct (target =? i) eqn:Same; [apply Nat.eqb_eq in Same; subst i|]; try exact Before; try reflexivity
  end.
  all: try solve [match goal with Located : D.get (D.instances _) _ = Some _ |- _ =>
    rewrite Located in Before; exact Before end].
  all: try solve [match goal with Located : D.instance_of _ _ = Some _ |- _ =>
    unfold D.instance_of in Located; rewrite Located in Before; exact Before end].
  all: try solve [exfalso;
    match type of Before with context [D.get ?rows ?key] =>
      destruct (D.get rows key) as [entry|] eqn:Old; [|discriminate];
      pose proof (O.instance_history _ Inv _ _ Old) as Allocated;
      apply D.member_spec in Allocated; rewrite Allocated in Guard;
      rewrite !andb_true_iff in Guard; intuition discriminate end].
Qed.

Definition catalog_total s := forall i x, D.get (D.instances s) i = Some x ->
  exists row, D.definition_of s x = Some row.

Lemma close_catalog_total s root members after :
  D.next s (D.Close root members) = Some after -> catalog_total s -> catalog_total after.
Proof.
  intros Step Total i x Found. apply D.atomic_close_checks_exact_tree in Step as [_ ->].
  unfold D.close_batch in Found.
  cbn [D.with_instances D.with_episodes D.instances] in Found.
  rewrite O.lookup_map_values in Found.
  destruct (D.get (D.instances s) i) as [old|] eqn:Old; [|discriminate].
  cbn [option_map] in Found.
  assert (Component : D.component x = D.component old).
  { destruct (D.parent_generation old) as [parent|];
    try destruct (D.member parent _); injection Found as <-; reflexivity. }
  destruct (Total _ _ Old) as [row Declared]. exists row.
  unfold D.definition_of, D.close_batch in *.
  cbn [D.with_instances D.with_episodes D.declarations]. now rewrite Component.
Qed.

Theorem accepted_step_preserves_catalog_total s command after :
  D.next s command = Some after -> catalog_total s -> catalog_total after.
Proof.
  intros Step Total. destruct command; try solve [eapply close_catalog_total; eassumption].
  all: K.expose_direct_write s Step.
  all: intros i0 x Found.
  all: cbn [D.with_instances D.with_episodes D.with_calls D.with_routing
    D.set_instance D.set_episode D.add_instance D.add_episode D.add_token D.add_call D.instances] in Found.
  all: try rewrite O.put_get in Found; try rewrite O.drop_get in Found.
  all: try solve [exact (Total _ _ Found)].
  all: try match type of Found with context [if ?actor =? ?query then _ else _] =>
    destruct (actor =? query) eqn:Same; [apply Nat.eqb_eq in Same; subst query|];
      try discriminate; try solve [exact (Total _ _ Found)]
  end.
  all: try match type of Found with Some _ = Some _ => injection Found as <- end.
  all: try solve [match goal with Located : D.get (D.instances _) _ = Some _ |- _ =>
    exact (Total _ _ Located) end].
  all: try solve [match goal with Located : D.instance_of _ _ = Some _ |- _ =>
    exact (Total _ _ Located) end].
  all: try solve [rewrite !andb_true_iff in Guard;
    unfold D.definition_of; cbn [D.component D.new_instance D.declarations D.add_instance D.set_episode D.with_episodes];
    match goal with |- exists _, D.get ?rows ?key = Some _ =>
      destruct (D.get rows key) eqn:Lookup; [eauto|unfold D.has in Guard; rewrite Lookup in Guard; cbn in Guard; intuition discriminate]
    end].
  all: try solve [destruct (Total _ _ Found) as [old_decl Declared]; exists old_decl;
    unfold D.definition_of in *; cbn [D.declarations]; unfold D.has in Guard;
    rewrite !andb_true_iff, negb_true_iff in Guard; destruct Guard as [Unused _];
    rewrite O.put_get; destruct (component =? D.component x) eqn:Same; [|exact Declared];
    apply Nat.eqb_eq in Same as ->; now rewrite Declared in Unused].
Qed.

Theorem accepted_run_catalog_total word after :
  D.run_checked D.initial word = Some after -> catalog_total after.
Proof.
  assert (Preserves : forall s, catalog_total s -> D.run_checked s word = Some after -> catalog_total after).
  { induction word as [|command rest IH]; intros s Total Run; cbn [D.run_checked] in Run.
    - now injection Run as <-.
    - destruct (D.next s command) as [next|] eqn:Step; [|discriminate].
      apply (IH next); [eapply accepted_step_preserves_catalog_total; eassumption|exact Run]. }
  apply Preserves. intros i x False; discriminate.
Qed.

Definition lookup_candidate s name generation :=
  D.then_check (D.episode_at s generation) (fun episode => D.candidate s name (generation, episode)).

Definition candidate_from_payload s name (g : nat) (data : nat * list nat) :=
  let '(instance, staged) := data in
  if D.member name staged then
    D.then_check (component_at s instance) (fun component =>
    D.then_check (D.get (D.declarations s) component) (fun declaration =>
    D.then_check (D.get (D.provisions declaration) name)
      (option_map (fun priority => (g, priority)))))
  else None.

Lemma lookup_candidate_projects s name g :
  lookup_candidate s name g =
  D.then_check (active_payload s g) (candidate_from_payload s name g).
Proof.
  unfold lookup_candidate, active_payload.
  destruct (D.episode_at s g) as [e|]; [|reflexivity].
  unfold if_active, payload, D.candidate, candidate_from_payload.
  cbn [D.then_check]. destruct (D.active e); cbn [D.then_check andb]; [|reflexivity].
  destruct (D.member name (D.staged e)); [|reflexivity].
  unfold D.episode_definition, component_at, D.definition_of.
  now destruct (D.get (D.instances s) (D.owner_instance e)).
Qed.

Lemma active_payload_has_owner s g i staged :
  O.invariant s -> active_payload s g = Some (i, staged) ->
  exists row, D.get (D.instances s) i = Some row.
Proof.
  unfold active_payload, if_active, payload.
  intros Inv Active. destruct (D.episode_at s g) as [e|] eqn:At; [|discriminate].
  cbn [D.then_check] in Active. destruct (D.active e); [|discriminate].
  injection Active as <- _.
  apply O.episode_has_exact_pointer in At as (row & Owner & _); [|exact Inv].
  now exists row.
Qed.

Lemma persisting_active_payload_keeps_candidate s command after g i staged name :
  D.next s command = Some after ->
  O.invariant s -> catalog_total s ->
  K.unique_keys (D.instances s) -> K.unique_keys (D.episodes s) ->
  active_payload s g = Some (i, staged) -> active_payload after g = Some (i, staged) ->
  lookup_candidate s name g = lookup_candidate after name g.
Proof.
  intros Step Inv Total Instances Episodes Before After.
  rewrite !lookup_candidate_projects, Before, After. cbn [D.then_check].
  destruct (active_payload_has_owner _ _ _ _ Inv Before) as [owner Located].
  destruct (Total _ _ Located) as [row Declared].
  assert (Component : component_at s i = Some (D.component owner))
    by (unfold component_at; now rewrite Located).
  pose proof (accepted_step_existing_component_frames _ _ _ _ _ Step Inv Component) as SameComponent.
  pose proof (O.accepted_step_preserves_exact_ownership _ _ _ Step Inv) as NextInv.
  destruct (active_payload_has_owner _ _ _ _ NextInv After) as [new_owner NewLocated].
  assert (NewComponent : component_at after i = Some (D.component owner)).
  { rewrite SameComponent. destruct command; try reflexivity. cbn [without_removed_component].
    destruct (instance =? i) eqn:Removed; [|reflexivity].
    unfold component_at in SameComponent. cbn [without_removed_component] in SameComponent.
    now rewrite Removed, NewLocated in SameComponent. }
  pose proof (proj2 (K.accepted_step_preserves_tables _ _ _ Step Instances Episodes) _ _ Declared) as NextDeclared.
  unfold candidate_from_payload, D.definition_of in *.
  rewrite Component, NewComponent. cbn [D.then_check]. now rewrite Declared, NextDeclared.
Qed.

Lemma lookup_candidate_has_exact_id s name generation pair :
  lookup_candidate s name generation = Some pair -> fst pair = generation.
Proof.
  unfold lookup_candidate; destruct (D.episode_at s generation) as [e|]; [|discriminate].
  cbn [D.then_check]. intro Candidate.
  apply R.candidate_has_public_export in Candidate as (_ & _ & priority & _ & _ & _ & _ & ->).
  reflexivity.
Qed.

Lemma candidate_membership_uses_lookup s name generation priority :
  K.unique_keys (D.episodes s) ->
  (In (generation, priority) (D.candidates s name) <->
   lookup_candidate s name generation = Some (generation, priority)).
Proof.
  intros Unique. split.
  - unfold D.candidates. intro Present.
    apply in_flat_map in Present as ([other e] & Listed & Found).
    destruct (D.candidate s name (other, e)) as [pair|] eqn:Candidate; [|contradiction].
    destruct Found as [Same|[]]. subst pair.
    apply R.candidate_has_public_export in Candidate as Evidence.
    destruct Evidence as (_ & _ & _ & _ & _ & _ & _ & [= <- _]).
    unfold lookup_candidate, D.episode_at.
    rewrite (R.present_identifier_looks_up _ _ _ Unique Listed). exact Candidate.
  - intro Found. unfold lookup_candidate in Found. destruct (D.episode_at s generation) as [e|] eqn:At;
      [|discriminate].
    cbn [D.then_check] in Found. unfold D.candidates. apply in_flat_map.
    exists (generation, e). split.
    + now apply D.get_recorded.
    + now rewrite Found; left.
Qed.

Definition publishes command g := match command with D.Publish actor => actor = g | _ => False end.
Definition closes command g := match command with D.Close _ members => In g members | _ => False end.

Lemma publish_prior_inactive s g after name :
  D.next s (D.Publish g) = Some after -> lookup_candidate s name g = None.
Proof.
  intro Step. pose proof (G.accepted_direct_step_projects_generation_observation _ _ _ Step)
    as [_ [Allowed _]]. cbn [G.admitted_phase] in Allowed.
  unfold lookup_candidate. destruct (D.episode_at s g) as [e|] eqn:At; [|reflexivity].
  unfold G.phase_at in Allowed. rewrite At in Allowed. cbn [option_map] in Allowed.
  destruct Allowed as [Was|Was]; injection Was as Phase;
    cbn [D.then_check]; unfold D.candidate, D.active; now rewrite Phase.
Qed.

(** Publication may add its own provider only. Close may remove every member
    in its reported atomic batch. A visible priority cannot change in place. *)
Theorem accepted_step_exact_candidate_change s command after name g :
  D.next s command = Some after ->
  O.invariant s -> catalog_total s ->
  K.unique_keys (D.instances s) -> K.unique_keys (D.episodes s) ->
  lookup_candidate after name g = lookup_candidate s name g \/
  (publishes command g /\ lookup_candidate s name g = None) \/
  (closes command g /\ lookup_candidate after name g = None).
Proof.
  intros Step Inv Total Instances Episodes.
  pose proof (accepted_step_projects_active_payload _ _ _ g Step Inv) as Effect.
  assert (Stays : active_payload after g = active_payload s g ->
    lookup_candidate after name g = lookup_candidate s name g).
  { intro Same. destruct (active_payload s g) as [[owner staged]|] eqn:Before.
    - symmetry. eapply persisting_active_payload_keeps_candidate; eassumption.
    - rewrite !lookup_candidate_projects, Before, Same. reflexivity. }
  destruct command; cbn [publishes closes projected_payload] in *; try solve [left; now apply Stays].
  - destruct (generation =? g) eqn:Same; [|left; now apply Stays].
    apply Nat.eqb_eq in Same as ->. right; left. split; [reflexivity|eapply publish_prior_inactive; eassumption].
  - destruct (D.member g newly_closed) eqn:Marked; [|left; now apply Stays].
    apply D.member_spec in Marked. right; right. split; [exact Marked|].
    rewrite lookup_candidate_projects, Effect. reflexivity.
Qed.

Lemma candidate_source_is_rank_predecessor s rank x target dep g priority :
  K.unique_keys (D.episodes s) ->
  R.rank_edge (D.declarations s) rank ->
  D.definition_of s x = Some target -> In dep (D.requirements target) -> D.local dep = false ->
  In (g, priority) (D.candidates s (D.service dep)) ->
  exists e owner,
    D.episode_at s g = Some e /\ D.instance_of s e = Some owner /\
    rank (D.component owner) < rank (D.component x).
Proof.
  intros Unique Rank Target Required Global Present.
  apply candidate_membership_uses_lookup in Present; [|exact Unique].
  unfold lookup_candidate in Present. destruct (D.episode_at s g) as [e|] eqn:At; [|discriminate].
  cbn [D.then_check] in Present.
  pose proof (R.ranked_dependency_candidates_are_lower _ _ _ _ _ _ _ _
    Rank Target Required Global Present) as Lower.
  unfold R.lower_owner in Lower. cbn [snd] in Lower.
  destruct (D.instance_of s e) as [owner|] eqn:Owner; [|discriminate].
  exists e, owner. repeat split; try assumption. now apply Nat.ltb_lt.
Qed.

Theorem published_candidate_change_has_ranked_source
  s command after rank x target dep generation priority :
  D.next s command = Some after ->
  O.invariant s -> catalog_total s ->
  K.unique_keys (D.instances s) -> K.unique_keys (D.episodes s) ->
  R.rank_edge (D.declarations s) rank -> R.rank_edge (D.declarations after) rank ->
  D.definition_of s x = Some target ->
  In dep (D.requirements target) -> D.local dep = false ->
  let candidates_at state := In (generation, priority) (D.candidates state (D.service dep)) in
  ((~ candidates_at s /\ candidates_at after) ->
    publishes command generation /\ exists e owner,
      D.episode_at after generation = Some e /\ D.instance_of after e = Some owner /\
      rank (D.component owner) < rank (D.component x)) /\
  ((candidates_at s /\ ~ candidates_at after) ->
    closes command generation /\ exists e owner,
      D.episode_at s generation = Some e /\ D.instance_of s e = Some owner /\
      rank (D.component owner) < rank (D.component x)).
Proof.
  intros Step Inv Total Instances Episodes OldRank NewRank Target Required Global.
  cbn beta.
  pose proof (K.accepted_step_preserves_tables _ _ _ Step Instances Episodes)
    as [[_ NextEpisodes] Monotone].
  assert (NextTarget : D.definition_of after x = Some target).
  { unfold D.definition_of in *. now apply Monotone. }
  pose proof (accepted_step_exact_candidate_change s command after (D.service dep) generation
    Step Inv Total Instances Episodes) as Changes.
  split.
  - intros [Absent Present]. split.
    + rewrite (candidate_membership_uses_lookup _ _ _ _ Episodes) in Absent.
      rewrite (candidate_membership_uses_lookup _ _ _ _ NextEpisodes) in Present.
      destruct Changes as [Same|[[Publishes _]|[_ Closed]]]; congruence.
    + eapply candidate_source_is_rank_predecessor; eassumption.
  - intros [Present Absent]. split.
    + rewrite (candidate_membership_uses_lookup _ _ _ _ Episodes) in Present.
      rewrite (candidate_membership_uses_lookup _ _ _ _ NextEpisodes) in Absent.
      destruct Changes as [Same|[[_ Opens]|[Closes _]]]; congruence.
    + eapply candidate_source_is_rank_predecessor; eassumption.
Qed.

End CandidateStep.
Print Assumptions CandidateStep.accepted_step_exact_candidate_change.
Print Assumptions CandidateStep.published_candidate_change_has_ranked_source.
