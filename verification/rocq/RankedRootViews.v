(** A root's dependency view depends only on declared lower-ranked
    candidates. Keep losing and tied candidates in the projection: changing
    either can alter the unique winner at an intermediate scheduler step. *)
From Stdlib Require Import List Bool PeanoNat Permutation.
Require DirectLifecycle RealmReplay LexicalRealmRank.
Import ListNotations.

Module RootViewRank.
Module D := DirectLifecycle.DirectReplay.
Module Realm := RealmReplay.RealmCheck.
Module Rank := LexicalRealmRank.LexicalRank.

Definition rank_edge table rank :=
  forall source target,
    In source (map fst table) -> In target (map fst table) ->
    Realm.edges table source target = true -> rank source < rank target.

Definition lower_owner s rank limit (row : nat * D.Episode) :=
  match D.instance_of s (snd row) with
  | Some owner => Nat.ltb (rank (D.component owner)) limit
  | None => false
  end.

Definition singleton_candidate s name row :=
  match D.candidate s name row with Some value => [value] | None => [] end.

Definition lower_candidates s rank limit name :=
  flat_map (singleton_candidate s name)
    (filter (lower_owner s rank limit) (D.episodes s)).

Lemma candidate_has_public_export s g episode name value :
  D.candidate s name (g, episode) = Some value ->
  exists owner row priority,
    D.instance_of s episode = Some owner /\
    D.definition_of s owner = Some row /\
    D.get (D.provisions row) name = Some (Some priority) /\
    D.active episode = true /\ value = (g, priority).
Proof.
  unfold D.candidate. destruct (D.active episode && D.member name (D.staged episode)) eqn:Live;
    [|discriminate].
  unfold D.episode_definition, D.instance_of.
  destruct (D.get (D.instances s) (D.owner_instance episode)) as [owner|] eqn:Owner; [|discriminate].
  cbn [D.then_check].
  destruct (D.definition_of s owner) as [row|] eqn:Decl; [|discriminate].
  cbn [D.then_check].
  destruct (D.get (D.provisions row) name) as [[priority|]|] eqn:Export; try discriminate.
  cbn [D.then_check option_map]. intros [= <-].
  apply andb_true_iff in Live as [Active _]. now exists owner, row, priority.
Qed.

Lemma ranked_dependency_candidates_are_lower s rank x target dep g episode value :
  rank_edge (D.declarations s) rank ->
  D.definition_of s x = Some target ->
  In dep (D.requirements target) -> D.local dep = false ->
  D.candidate s (D.service dep) (g, episode) = Some value ->
  lower_owner s rank (rank (D.component x)) (g, episode) = true.
Proof.
  intros Ranked Target Required Global Candidate.
  destruct (candidate_has_public_export _ _ _ _ _ Candidate)
    as (owner & source & priority & Owner & Source & Export & _).
  unfold lower_owner. cbn [snd]. rewrite Owner. apply Nat.ltb_lt.
  unfold D.definition_of in Source, Target.
  apply Ranked.
  - exact (in_map fst _ (D.component owner, source) (D.get_recorded _ _ _ Source)).
  - exact (in_map fst _ (D.component x, target) (D.get_recorded _ _ _ Target)).
  - unfold Realm.edges. rewrite Source, Target. apply orb_true_iff. right.
    apply existsb_exists. exists dep. split; [exact Required|]. now rewrite Global, Export.
Qed.

Lemma flat_map_skips_empty_rows {A B} (select : A -> bool) (output : A -> list B) rows :
  (forall row, select row = false -> output row = []) ->
  flat_map output (filter select rows) = flat_map output rows.
Proof.
  intros Omit. induction rows as [|row rows IH]; [reflexivity|].
  cbn [filter flat_map]. destruct (select row) eqn:Choice.
  - cbn [flat_map]. now rewrite IH.
  - now rewrite IH, (Omit row Choice).
Qed.

Theorem ranked_dependency_candidate_projection s rank x target dep :
  rank_edge (D.declarations s) rank ->
  D.definition_of s x = Some target ->
  In dep (D.requirements target) -> D.local dep = false ->
  lower_candidates s rank (rank (D.component x)) (D.service dep) = D.candidates s (D.service dep).
Proof.
  intros Ranked Target Required Global.
  unfold lower_candidates, D.candidates.
  change (flat_map (singleton_candidate s (D.service dep))
    (filter (lower_owner s rank (rank (D.component x))) (D.episodes s)) =
    flat_map (singleton_candidate s (D.service dep)) (D.episodes s)).
  apply flat_map_skips_empty_rows. intros [g episode] Higher.
  unfold singleton_candidate.
  destruct (D.candidate s (D.service dep) (g, episode)) as [value|] eqn:Found;
    [|reflexivity].
  pose proof (ranked_dependency_candidates_are_lower _ _ _ _ _ _ _ _
    Ranked Target Required Global Found) as Lower. congruence.
Qed.

Lemma present_identifier_looks_up {A} (table : D.Map A) id value :
  NoDup (map fst table) -> In (id, value) table -> D.get table id = Some value.
Proof.
  induction table as [|[g entry] rest IH]; cbn [map In]; [contradiction|].
  intros Unique [At|Later].
  - inversion At; subst g entry.
    unfold D.get. cbn [find fst]. now rewrite Nat.eqb_refl.
  - inversion Unique as [|key keys Fresh NoDupTail]; subst key keys.
    assert (Different : id <> g).
    { intros ->. apply Fresh. exact (in_map fst rest (g, value) Later). }
    unfold D.get. cbn [find fst]. apply Nat.eqb_neq in Different. rewrite Different.
    exact (IH NoDupTail Later).
Qed.

Lemma candidate_selects_an_active_episode s name g :
  NoDup (map fst (D.episodes s)) -> D.select_export s name = Some g ->
  D.active_id s g = true.
Proof.
  intros Unique. unfold D.select_export, ScopedSelection.unique.
  destruct (ScopedSelection.top (D.candidates s name)) as [|[selected priority] [|entry rest]] eqn:Winners;
    try discriminate.
  intros [= <-].
  assert (Winner : In (selected, priority) (ScopedSelection.top (D.candidates s name))).
  { rewrite Winners. now left. }
  unfold ScopedSelection.top, ScopedSelection.top_at in Winner. apply filter_In in Winner as [Candidate _].
  unfold D.candidates in Candidate.
  apply in_flat_map in Candidate as ([key episode] & Listed & Selected).
  destruct (D.candidate s name (key, episode)) as [value|] eqn:Found; [|contradiction].
  destruct Selected as [Same|[]]. subst value.
  destruct (candidate_has_public_export _ _ _ _ _ Found)
    as (owner & row & declared & _ & _ & _ & Active & [= <- _]).
  unfold D.active_id, D.episode_at.
  now rewrite (present_identifier_looks_up _ _ _ Unique Listed).
Qed.

Lemma parentless_requirement_is_export s dep :
  NoDup (map fst (D.episodes s)) ->
  D.find_requirement s None dep = if D.local dep then None else D.select_export s (D.service dep).
Proof.
  intros Unique. unfold D.find_requirement. destruct (D.local dep).
  - now destruct (length (D.instances s)).
  - destruct (D.select_export s (D.service dep)) as [g|] eqn:Export; [|reflexivity].
    unfold D.active_option. now rewrite (candidate_selects_an_active_episode _ _ _ Unique Export).
Qed.

Lemma requirements_preserved_by_resolution left right parent deps :
  (forall dep, In dep deps -> D.find_requirement left parent dep = D.find_requirement right parent dep) ->
  D.resolve_requirements left parent deps = D.resolve_requirements right parent deps.
Proof.
  induction deps as [|dep rest IH]; intros Equal; [reflexivity|].
  cbn [D.resolve_requirements]. rewrite Equal by now left.
  rewrite (IH ltac:(intros child Member; apply Equal; now right)).
  reflexivity.
Qed.

Theorem ranked_root_view_depends_on_lower_candidates_in_catalogs left right x row slot rank :
  rank_edge (D.declarations left) rank -> rank_edge (D.declarations right) rank ->
  D.definition_of left x = Some row -> D.definition_of right x = Some row -> D.placement x = D.AtRoot slot ->
  NoDup (map fst (D.episodes left)) -> NoDup (map fst (D.episodes right)) ->
  (forall dep, In dep (D.requirements row) -> D.local dep = false ->
    Permutation (lower_candidates left rank (rank (D.component x)) (D.service dep))
      (lower_candidates right rank (rank (D.component x)) (D.service dep))) ->
  D.compute_view left x = D.compute_view right x.
Proof.
  intros Ranked RankedRight Declared Right Root UniqueLeft UniqueRight Equal.
  unfold D.compute_view, D.parent_generation. rewrite Declared, Right, Root.
  cbn [D.then_check].
  apply requirements_preserved_by_resolution. intros dep Required.
  rewrite (parentless_requirement_is_export left dep UniqueLeft),
    (parentless_requirement_is_export right dep UniqueRight).
  destruct (D.local dep) eqn:Global; [reflexivity|].
  specialize (Equal dep Required Global).
  rewrite (ranked_dependency_candidate_projection left rank x row dep Ranked Declared Required Global),
    (ranked_dependency_candidate_projection right rank x row dep RankedRight Right Required Global) in Equal.
  exact (proj1 (ScopedSelection.select_tie_permutation _ _ Equal)).
Qed.

Theorem ranked_root_view_depends_on_lower_candidates left right x row slot rank :
  D.declarations left = D.declarations right ->
  rank_edge (D.declarations left) rank ->
  D.definition_of left x = Some row -> D.placement x = D.AtRoot slot ->
  NoDup (map fst (D.episodes left)) -> NoDup (map fst (D.episodes right)) ->
  (forall dep, In dep (D.requirements row) -> D.local dep = false ->
    Permutation (lower_candidates left rank (rank (D.component x)) (D.service dep))
      (lower_candidates right rank (rank (D.component x)) (D.service dep))) ->
  D.compute_view left x = D.compute_view right x.
Proof.
  intros Table Ranked Declared.
  eapply ranked_root_view_depends_on_lower_candidates_in_catalogs; try eassumption.
  - now rewrite <- Table.
  - unfold D.definition_of in *. now rewrite <- Table.
Qed.

Lemma changed_requirements_have_a_differing_resolution left right p deps :
  D.resolve_requirements left p deps <> D.resolve_requirements right p deps ->
  exists dep, In dep deps /\ D.find_requirement left p dep <> D.find_requirement right p dep.
Proof.
  induction deps as [|dep rest IH]; intro Different; [contradiction|].
  assert (Decide : forall a b : option nat, {a = b} + {a <> b}) by
    (decide equality; apply Nat.eq_dec).
  destruct (Decide (D.find_requirement left p dep) (D.find_requirement right p dep)) as [Same|Head].
  - assert (Rest : D.resolve_requirements left p rest <> D.resolve_requirements right p rest).
    { intro Equal. apply Different. cbn [D.resolve_requirements]. now rewrite Same, Equal. }
    destruct (IH Rest) as (found & InRest & Mismatch).
    exists found. split; [now right|exact Mismatch].
  - exists dep. split; [now left|exact Head].
Qed.

Theorem changed_ranked_root_view_identifies_lower_candidate_change left right x row slot rank :
  rank_edge (D.declarations left) rank -> rank_edge (D.declarations right) rank ->
  D.definition_of left x = Some row -> D.definition_of right x = Some row ->
  D.placement x = D.AtRoot slot ->
  NoDup (map fst (D.episodes left)) -> NoDup (map fst (D.episodes right)) ->
  D.compute_view left x <> D.compute_view right x ->
  exists dep, In dep (D.requirements row) /\ D.local dep = false /\
    D.select_export left (D.service dep) <> D.select_export right (D.service dep) /\
    ~ Permutation (lower_candidates left rank (rank (D.component x)) (D.service dep))
        (lower_candidates right rank (rank (D.component x)) (D.service dep)).
Proof.
  intros RankLeft RankRight Left Right Root UniqueLeft UniqueRight Changed.
  unfold D.compute_view, D.parent_generation in Changed. rewrite Left, Right, Root in Changed.
  cbn [D.then_check] in Changed.
  destruct (changed_requirements_have_a_differing_resolution _ _ _ _ Changed)
    as (dep & Required & Different).
  rewrite (parentless_requirement_is_export left dep UniqueLeft),
    (parentless_requirement_is_export right dep UniqueRight) in Different.
  destruct (D.local dep) eqn:Global; [contradiction|].
  exists dep. repeat split; try assumption.
  intro Equal.
  rewrite (ranked_dependency_candidate_projection left rank x row dep RankLeft Left Required Global),
    (ranked_dependency_candidate_projection right rank x row dep RankRight Right Required Global) in Equal.
  exact (Different (proj1 (ScopedSelection.select_tie_permutation _ _ Equal))).
Qed.

Theorem fixed_catalog_supplies_root_view_rank table order :
  Realm.fixed_catalog_order table = Some order ->
  exists rank : nat -> nat, (forall component, rank component <= length order) /\ rank_edge table rank.
Proof.
  intro Order. apply Realm.stable_order_reflects_actual_predecessors in Order.
  exact (Rank.feasible_order_has_bounded_rank _ _ _ Order).
Qed.

End RootViewRank.

Print Assumptions RootViewRank.ranked_dependency_candidate_projection.
Print Assumptions RootViewRank.ranked_root_view_depends_on_lower_candidates_in_catalogs.
Print Assumptions RootViewRank.fixed_catalog_supplies_root_view_rank.
Print Assumptions RootViewRank.changed_ranked_root_view_identifies_lower_candidate_change.
