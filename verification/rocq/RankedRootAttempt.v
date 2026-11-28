From Stdlib Require Import List.
Require DirectLifecycle DirectOwnership DirectTableDomain RankedRootViews DirectCatalogRank
  RootAttemptCause DirectCandidateCausality.
Import ListNotations.

Module RankedAttempt.
Module D := DirectLifecycle.DirectReplay.
Module O := DirectOwnership.Ownership.
Module F := RankedRootViews.RootViewRank.
Module K := DirectTableDomain.DirectTableKeys.

Lemma immutable_identity_determines_resolution s first last :
  O.immutable_instance first = O.immutable_instance last ->
  D.compute_view s first = D.compute_view s last.
Proof.
  unfold O.immutable_instance. intro Same. injection Same as Component Placement.
  unfold D.compute_view, D.parent_generation, D.definition_of. now rewrite Component, Placement.
Qed.

Theorem successive_ranked_root_begins_charge_a_real_transition
    history s first middle after i root slot old_generation new_generation old_view new_view between table rank :
  D.run_checked D.initial history = Some s ->
  D.get (D.instances s) i = Some root -> D.placement root = D.AtRoot slot ->
  D.next s (D.Begin i old_generation old_view) = Some first ->
  D.run_checked first between = Some middle ->
  Forall (fun command => forall g v, command <> D.Begin i g v) between ->
  D.next middle (D.Begin i new_generation new_view) = Some after ->
  K.subtable (D.declarations middle) table -> F.rank_edge table rank ->
  In (D.Request i D.Restart) between \/
  exists dep declaration past command future before next generation priority,
    D.definition_of s root = Some declaration /\ In dep (D.requirements declaration) /\ D.local dep = false /\
    between = past ++ command :: future /\
    D.run_checked first past = Some before /\ D.next before command = Some next /\
    D.run_checked next future = Some middle /\
    DirectCandidateCausality.CandidateCausality.public_cut_for before command next rank root (D.service dep) generation priority.
Proof.
  intros History Located Root Begin Between NoBegin Again FinalTable FinalRank.
  destruct (RootAttemptCause.RootAttempt.successive_root_begins_charge_restart_or_differing_view _ _ _ _ _ _ _ _ _ _ _ _ _
    History Located Root Begin Between NoBegin Again)
    as [Request|(visited & rest & observed & row & Word & Visited & Row & Metadata & Different)]; [now left|].
  right.
  assert (Middle : D.run_checked s (D.Begin i old_generation old_view :: visited) = Some observed).
  { cbn [D.run_checked]. now rewrite Begin. }
  assert (Rest : D.run_checked observed rest = Some middle).
  { eapply RootAttemptCause.RootAttempt.accepted_run_append_inverse; [exact Visited|]. now rewrite <- Word. }
  pose proof (O.accepted_run_append _ _ _ _ _ History Middle) as Observed.
  destruct (K.accepted_run_has_unique_keys _ _ History) as [Instances Episodes].
  destruct (K.accepted_run_has_unique_keys _ _ Observed) as [NowInstances NowEpisodes].
  pose proof (proj2 (K.accepted_run_preserves_tables _ _ _ Middle Instances Episodes)) as EarlierSubtable.
  pose proof (proj2 (K.accepted_run_preserves_tables _ _ _ Rest NowInstances NowEpisodes)) as LaterSubtable.
  assert (ObservedTable : K.subtable (D.declarations observed) table).
  { intros key row_decl At. exact (FinalTable _ _ (LaterSubtable _ _ At)). }
  assert (RankObserved : F.rank_edge (D.declarations observed) rank).
  { eapply DirectCatalogRank.FinalCatalogRank.larger_rank_restricts_to_subtable; eassumption. }
  assert (RankEarlier : F.rank_edge (D.declarations s) rank).
  { eapply DirectCatalogRank.FinalCatalogRank.larger_rank_restricts_to_subtable; eassumption. }
  destruct (D.accepted_begin _ _ _ _ _ Begin) as (old & declaration & Old & Declared & Captured & _).
  assert (old = root) by congruence. subst old.
  assert (NowDeclared : D.definition_of observed root = Some declaration) by (apply EarlierSubtable; exact Declared).
  assert (Changed : D.compute_view s root <> D.compute_view observed root).
  { rewrite Captured, <- (immutable_identity_determines_resolution observed row root Metadata).
    congruence. }
  destruct (F.changed_ranked_root_view_identifies_lower_candidate_change _ _ _ _ _ _
    RankEarlier RankObserved Declared NowDeclared Root Episodes NowEpisodes Changed)
    as (dep & Required & Global & Selected & _).
  destruct (DirectCandidateCausality.CandidateCausality.changed_export_selection_has_ranked_cut _ _ _ _ _ _ _ _ _
    History Middle ObservedTable FinalRank Declared Required Global Selected)
    as (past & command & future & before & next & generation & priority & Projected & Past & Step & Future & Cut).
  destruct past as [|initial past].
  { cbn [app] in Projected. injection Projected as Head Tail. subst command.
    exfalso. unfold DirectCandidateCausality.CandidateCausality.public_cut_for in Cut.
    destruct Cut as [(_ & _ & Impossible & _)|(_ & _ & Impossible & _)]; exact Impossible. }
  cbn [app] in Projected. injection Projected as <- VisitedWord.
  cbn [D.run_checked] in Past. rewrite Begin in Past. cbn [D.then_check] in Past.
  exists dep, declaration, past, command, (future ++ rest), before, next, generation, priority.
  repeat split; try assumption.
  - rewrite Word, VisitedWord, <- app_assoc. reflexivity.
  - eapply O.accepted_run_append; eassumption.
Qed.

End RankedAttempt.
Print Assumptions RankedAttempt.successive_ranked_root_begins_charge_a_real_transition.
