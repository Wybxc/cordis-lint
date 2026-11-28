(** Final ranks are valid for earlier reachable declarations, including
    those preceding late module admission. *)
From Stdlib Require Import List.
Require RankedRootViews JointDirectProjection DirectTableDomain.

Module FinalCatalogRank.
Module P := JointDirectProjection.DirectProjection.
Module F := RankedRootViews.RootViewRank.
Module T := DirectTableDomain.DirectTableKeys.
Module X := P.X.
Module Joined := P.Joined.
Module J := P.J.
Module D := P.D.
Module R := F.Realm.

Lemma larger_rank_restricts_to_subtable old final rank :
  T.subtable old final -> F.rank_edge final rank -> F.rank_edge old rank.
Proof.
  intros Includes Ranked source target _ _ Edge.
  unfold R.edges in Edge.
  destruct (D.get old source) as [p|] eqn:Source, (D.get old target) as [c|] eqn:Target; try discriminate.
  apply Includes in Source, Target. apply Ranked.
  - exact (in_map fst _ (source, p) (D.get_recorded _ _ _ Source)).
  - exact (in_map fst _ (target, c) (D.get_recorded _ _ _ Target)).
  - unfold R.edges. now rewrite Source, Target.
Qed.

Corollary accepted_chronology_has_unique_physical_keys word after :
  X.run Joined.adapter Joined.initial word = Some after ->
  T.unique_keys (D.instances (J.direct (X.base after))) /\
  T.unique_keys (D.episodes (J.direct (X.base after))).
Proof.
  intros Accepted. apply P.accepted_chronology_projects_exact_direct_run in Accepted.
  exact (T.accepted_run_has_unique_keys _ _ Accepted).
Qed.

Theorem completed_catalog_rank_applies_to_reachable_prefixes after sealed :
  X.next Joined.adapter after (X.Lifecycle J.JointComplete) = Some sealed ->
  exists order rank, R.fixed_catalog_order (D.declarations (J.direct (X.base after))) = Some order /\
    (forall component, rank component <= length order) /\
    F.rank_edge (D.declarations (J.direct (X.base after))) rank /\
    (forall before prefix suffix,
      X.run Joined.adapter Joined.initial prefix = Some before ->
      X.run Joined.adapter before suffix = Some after ->
      F.rank_edge (D.declarations (J.direct (X.base before))) rank).
Proof.
  intros Complete.
  destruct (Joined.chronological_complete_has_fixed_catalog_order _ _ Complete) as [order Ranked].
  destruct (F.fixed_catalog_supplies_root_view_rank _ _ Ranked) as (rank & Bound & Edges).
  exists order, rank. repeat split; try assumption.
  intros before prefix suffix Prefix Suffix.
  destruct (accepted_chronology_has_unique_physical_keys _ _ Prefix) as [Instances Episodes].
  pose proof (P.accepted_chronology_projects_exact_direct_run _ _ _ Suffix) as Direct.
  apply larger_rank_restricts_to_subtable with (final := D.declarations (J.direct (X.base after))); [|exact Edges].
  exact (proj2 (T.accepted_run_preserves_tables _ _ _ Direct Instances Episodes)).
Qed.

End FinalCatalogRank.

Print Assumptions FinalCatalogRank.completed_catalog_rank_applies_to_reachable_prefixes.
