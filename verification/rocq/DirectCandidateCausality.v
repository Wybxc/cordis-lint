(** A changed exported selection between reachable direct states has an
    actual lower-ranked causal cut in the intervening accepted word. *)
From Stdlib Require Import List Bool PeanoNat Permutation.
Require DirectCandidateStep DirectCatalogRank.
Import ListNotations.

Module CandidateCausality.
Module C := DirectCandidateStep.CandidateStep.
Module D := C.D.
Module K := C.K.
Module O := C.O.
Module R := C.R.

Lemma projected_candidates_unique_generations s name rows :
  NoDup (map fst rows) ->
  NoDup (map fst (flat_map (R.singleton_candidate s name) rows)).
Proof.
  intro Unique. induction rows as [|[g episode] rest IH]; [constructor|].
  cbn [map] in Unique. inversion Unique as [|head keys Fresh Distinct]; subst.
  cbn [flat_map]. unfold R.singleton_candidate at 1.
  destruct (D.candidate s name (g, episode)) as [[provider priority]|] eqn:Candidate;
    [|now apply IH].
  destruct (R.candidate_has_public_export _ _ _ _ _ Candidate)
    as (_ & _ & _ & _ & _ & _ & _ & [= <- _]).
  cbn [app map fst]. constructor; [|now apply IH].
  intro Present. apply in_map_iff in Present as ([listed_provider p] & Equality & Present).
  cbn [fst] in Equality. subst listed_provider.
  apply in_flat_map in Present as ([key e] & Member & Owner).
  unfold R.singleton_candidate in Owner.
  destruct (D.candidate s name (key, e)) as [item|] eqn:Found; [|contradiction].
  destruct Owner as [Same|[]]. subst item.
  destruct (R.candidate_has_public_export _ _ _ _ _ Found)
    as (_ & _ & _ & _ & _ & _ & _ & [= <- _]).
  apply Fresh. exact (in_map fst _ _ Member).
Qed.

Lemma unique_projected_keys_imply_unique_pairs {A B} (key : A -> B) entries :
  NoDup (map key entries) -> NoDup entries.
Proof.
  induction entries as [|entry rest IH]; intro Unique; [constructor|].
  cbn [map] in Unique. inversion Unique as [|head tail Fresh Also]; subst.
  constructor; [intro Present; apply Fresh; now apply in_map|now apply IH].
Qed.

Theorem public_candidates_have_unique_generations s name :
  K.unique_keys (D.episodes s) -> NoDup (map fst (D.candidates s name)).
Proof.
  change (K.unique_keys (D.episodes s) ->
    NoDup (map fst (flat_map (R.singleton_candidate s name) (D.episodes s)))).
  apply projected_candidates_unique_generations.
Qed.

Lemma finite_inclusion_or_missing {A} (equal : forall x y : A, {x = y} + {x <> y}) (left right : list A) :
  incl left right \/ exists entry, In entry left /\ ~ In entry right.
Proof.
  induction left as [|entry rest IH]; [left; intros ? []|].
  destruct (in_dec equal entry right) as [Present|Missing].
  - destruct IH as [Includes|(witness & InRest & NotRight)].
    + left. intros x [<-|Later]; [exact Present|now apply Includes].
    + right. exists witness. auto with datatypes.
  - right. exists entry. auto with datatypes.
Qed.

Definition candidate_eq_dec (left right : nat * nat) : {left = right} + {left <> right}.
Proof. decide equality; apply Nat.eq_dec. Defined.

Lemma different_export_selections_have_candidate_difference left right name :
  K.unique_keys (D.episodes left) -> K.unique_keys (D.episodes right) ->
  D.select_export left name <> D.select_export right name ->
  exists candidate,
    (In candidate (D.candidates right name) /\ ~ In candidate (D.candidates left name)) \/
    (In candidate (D.candidates left name) /\ ~ In candidate (D.candidates right name)).
Proof.
  intros UniqueLeft UniqueRight Different.
  destruct (finite_inclusion_or_missing candidate_eq_dec (D.candidates left name) (D.candidates right name))
    as [IncludesLeft|(candidate & Listed & Missing)]; [|exists candidate; now right].
  destruct (finite_inclusion_or_missing candidate_eq_dec (D.candidates right name) (D.candidates left name))
    as [IncludesRight|(candidate & Listed & Missing)]; [|exists candidate; now left].
  exfalso. apply Different.
  assert (Same : Permutation (D.candidates left name) (D.candidates right name)).
  { apply NoDup_Permutation.
    - apply (unique_projected_keys_imply_unique_pairs fst). now apply public_candidates_have_unique_generations.
    - apply (unique_projected_keys_imply_unique_pairs fst). now apply public_candidates_have_unique_generations.
    - intro key. split; auto. }
  unfold D.select_export. exact (proj1 (ScopedSelection.select_tie_permutation _ _ Same)).
Qed.

Lemma unequal_observation_locates_step {A} (equal : forall x y : A, {x = y} + {x <> y})
  (observe : D.State -> A) from word last :
  D.run_checked from word = Some last ->
  observe from <> observe last ->
  exists prefix command suffix before after,
    word = prefix ++ command :: suffix /\
    D.run_checked from prefix = Some before /\ D.next before command = Some after /\
    D.run_checked after suffix = Some last /\ observe before <> observe after.
Proof.
  revert from. induction word as [|first rest IH]; intros from Run Different; cbn [D.run_checked] in Run.
  - now injection Run as <-.
  - destruct (D.next from first) as [step|] eqn:Step; [|discriminate]. cbn [D.then_check] in Run.
    destruct (equal (observe from) (observe step)) as [Equal|Changed].
    + rewrite Equal in Different.
      destruct (IH _ Run Different) as (prefix & command & suffix & before & after & Word & Prefix & Next & Suffix & Event).
      exists (first :: prefix), command, suffix, before, after.
      repeat split; auto; [now rewrite Word|cbn [D.run_checked]; now rewrite Step].
    + exists [], first, rest, from, step. repeat split; auto.
Qed.

Lemma option_nat_eq_dec (left right : option nat) : {left = right} + {left <> right}.
Proof. decide equality; apply Nat.eq_dec. Defined.

Lemma rank_restricts_along_accepted_suffix from word last table rank :
  D.run_checked from word = Some last ->
  K.unique_keys (D.instances from) -> K.unique_keys (D.episodes from) ->
  K.subtable (D.declarations last) table -> R.rank_edge table rank ->
  R.rank_edge (D.declarations from) rank.
Proof.
  intros Run Instances Episodes Extends Rank.
  eapply DirectCatalogRank.FinalCatalogRank.larger_rank_restricts_to_subtable; [|exact Rank].
  pose proof (proj2 (K.accepted_run_preserves_tables _ _ _ Run Instances Episodes)) as Prefix.
  unfold K.subtable in *. auto.
Qed.

Definition ranked_source state rank consumer generation :=
  exists e owner,
    D.episode_at state generation = Some e /\ D.instance_of state e = Some owner /\
    rank (D.component owner) < rank (D.component consumer).

Definition public_cut_for before command after rank consumer name generation priority :=
  let candidate_at state := In (generation, priority) (D.candidates state name) in
  (~ candidate_at before /\ candidate_at after /\ C.publishes command generation /\
    ranked_source after rank consumer generation) \/
  (candidate_at before /\ ~ candidate_at after /\ C.closes command generation /\
    ranked_source before rank consumer generation).

Theorem changed_export_selection_has_ranked_cut
  initial_prefix from word last table rank consumer declaration dep :
  D.run_checked D.initial initial_prefix = Some from ->
  D.run_checked from word = Some last ->
  K.subtable (D.declarations last) table -> R.rank_edge table rank ->
  D.definition_of from consumer = Some declaration ->
  In dep (D.requirements declaration) -> D.local dep = false ->
  D.select_export from (D.service dep) <> D.select_export last (D.service dep) ->
  exists prefix command suffix before after generation priority,
    word = prefix ++ command :: suffix /\
    D.run_checked from prefix = Some before /\ D.next before command = Some after /\
    D.run_checked after suffix = Some last /\
    public_cut_for before command after rank consumer (D.service dep) generation priority.
Proof.
  intros Reachable Run Table Rank Declared Required Global Diff.
  destruct (unequal_observation_locates_step option_nat_eq_dec
    (fun s => D.select_export s (D.service dep)) _ _ _ Run Diff)
    as (prefix & command & suffix & before & after & Word & Prefix & Step & Suffix & Changed).
  pose proof (O.accepted_run_append _ _ _ _ _ Reachable Prefix) as BeforeReachable.
  pose proof (K.accepted_run_has_unique_keys _ _ BeforeReachable) as [BeforeInstances BeforeEpisodes].
  pose proof (K.accepted_step_preserves_keys _ _ _ Step BeforeInstances BeforeEpisodes)
    as [AfterInstances AfterEpisodes].
  destruct (different_export_selections_have_candidate_difference _ _ _ BeforeEpisodes AfterEpisodes Changed)
    as ([generation priority] & Witness).
  assert (BeforeRank : R.rank_edge (D.declarations before) rank).
  { apply (rank_restricts_along_accepted_suffix before (command :: suffix) last table _); auto.
    cbn [D.run_checked]. now rewrite Step. }
  assert (AfterRank : R.rank_edge (D.declarations after) rank).
  { eapply rank_restricts_along_accepted_suffix; eassumption. }
  assert (BeforeDeclared : D.definition_of before consumer = Some declaration).
  { destruct (K.accepted_run_has_unique_keys _ _ Reachable) as [Instances Episodes].
    pose proof (proj2 (K.accepted_run_preserves_tables _ _ _ Prefix Instances Episodes)) as Monotone.
    unfold D.definition_of in *. now apply Monotone. }
  pose proof (O.accepted_run_has_exact_ownership _ _ BeforeReachable) as BeforeInv.
  pose proof (C.accepted_run_catalog_total _ _ BeforeReachable) as BeforeTotal.
  pose proof (C.published_candidate_change_has_ranked_source _ _ _ _ _ _ _ generation priority
    Step BeforeInv BeforeTotal BeforeInstances BeforeEpisodes BeforeRank AfterRank BeforeDeclared Required Global)
    as [Entered Exited].
  exists prefix, command, suffix, before, after, generation, priority.
  repeat split; try assumption. unfold public_cut_for.
  destruct Witness as [[After Before]|[Before After]].
  - left. repeat split; try assumption; apply (Entered (conj Before After)).
  - right. repeat split; try assumption; apply (Exited (conj Before After)).
Qed.

End CandidateCausality.
Print Assumptions CandidateCausality.public_candidates_have_unique_generations.
Print Assumptions CandidateCausality.changed_export_selection_has_ranked_cut.
