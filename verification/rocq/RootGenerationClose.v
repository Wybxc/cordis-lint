(** Close reasons for the actual root that owns the generation. A close
    of another tree cannot retire a root through its membership list. *)
From Stdlib Require Import List Bool Permutation.
Require DirectOwnership DirectLifecycle JointDirectProjection RankedRootViews DirectTableDomain.
Import ListNotations.

Module RootClose.
Module O := DirectOwnership.Ownership.
Module D := DirectLifecycle.DirectReplay.
Module P := JointDirectProjection.DirectProjection.
Module Joined := P.Joined.
Module J := P.J.
Module X := P.X.
Module T := DirectTableDomain.DirectTableKeys.
Module F := RankedRootViews.RootViewRank.

Lemma actor_close_needs_reason s after generation members episode :
  D.next s (D.Close generation members) = Some after ->
  D.episode_at s generation = Some episode ->
  D.reason_to_close s episode = true.
Proof.
  cbn [D.next]. destruct (D.active_batch (D.routing_state s)); [discriminate|].
  cbn [D.ordinary_next]. intros Accepted At. rewrite At in Accepted.
  cbn [D.then_check] in Accepted. unfold D.close_generation in Accepted.
  apply D.guarded_accept in Accepted as [Guard _].
  rewrite !andb_true_iff in Guard. tauto.
Qed.

Theorem reachable_root_close_requires_retirement_failure_or_stale_view
    word s after root row slot generation actor members :
  D.run_checked D.initial word = Some s ->
  D.get (D.instances s) root = Some row -> D.placement row = D.AtRoot slot ->
  D.current_generation row = Some generation ->
  D.next s (D.Close actor members) = Some after -> In generation members ->
  exists e, D.episode_at s generation = Some e /\ D.owner_instance e = root /\
    (D.retire e = true \/ D.is_wanted row = false \/ D.failed_view row <> None \/
      D.compute_view s row <> Some (D.view e)).
Proof.
  intros Run Located Placement Pointer Close Member.
  pose proof (O.accepted_run_has_exact_ownership _ _ Run) as Invariant.
  destruct (O.pointer_has_exact_episode _ _ _ _ Invariant Located Pointer) as (e & At & Owner).
  pose proof (O.reachable_root_generation_close_is_its_own_actor
    _ _ _ _ _ _ _ _ _ Run Located Placement Pointer Close Member) as Same.
  subst actor.
  pose proof (actor_close_needs_reason _ _ _ _ _ Close At) as Reason.
  assert (Instance : D.instance_of s e = Some row).
  { unfold D.instance_of. now rewrite Owner. }
  exists e. split; [exact At|]. split; [exact Owner|].
  unfold D.reason_to_close, D.fault_free, D.current, D.same_target, D.no_fault in Reason.
  rewrite Instance in Reason.
  destruct (D.retire e) eqn:Retired; [now left|right].
  destruct (D.is_wanted row) eqn:Wanted; [right|now left].
  destruct (D.failed_view row) as [failed|] eqn:Failure; [left; discriminate|right].
  intro SameView. rewrite SameView in Reason.
  assert (Equal : D.eq_view (D.view e) (D.view e) = true) by (apply D.eq_view_spec; reflexivity).
  now rewrite Equal in Reason.
Qed.

Corollary chronological_root_close_requires_retirement_failure_or_stale_view
    trace s after root row slot generation actor members :
  X.run Joined.adapter Joined.initial trace = Some s ->
  D.get (D.instances (J.direct (X.base s))) root = Some row ->
  D.placement row = D.AtRoot slot -> D.current_generation row = Some generation ->
  X.next Joined.adapter s (X.Lifecycle (J.Lifecycle (D.Close actor members))) = Some after ->
  In generation members ->
  exists e, D.episode_at (J.direct (X.base s)) generation = Some e /\ D.owner_instance e = root /\
    (D.retire e = true \/ D.is_wanted row = false \/ D.failed_view row <> None \/
      D.compute_view (J.direct (X.base s)) row <> Some (D.view e)).
Proof.
  intros Trace Located Placement Pointer Close Member.
  pose proof (P.accepted_chronology_projects_exact_direct_run _ _ _ Trace) as Run.
  pose proof (P.chronological_step_keeps_exact_direct_state _ _ _ Close) as Step.
  change (D.next (J.direct (X.base s)) (D.Close actor members) = Some (J.direct (X.base after))) in Step.
  eapply reachable_root_close_requires_retirement_failure_or_stale_view; eassumption.
Qed.

Theorem stale_root_close_identifies_changed_lower_candidate
    word earlier s after root row decl slot generation actor members e rank :
  D.run_checked D.initial word = Some s ->
  D.get (D.instances s) root = Some row -> D.placement row = D.AtRoot slot ->
  D.current_generation row = Some generation -> D.episode_at s generation = Some e ->
  D.next s (D.Close actor members) = Some after -> In generation members ->
  D.retire e = false -> D.is_wanted row = true -> D.failed_view row = None ->
  D.compute_view earlier row = Some (D.view e) ->
  F.rank_edge (D.declarations earlier) rank -> F.rank_edge (D.declarations s) rank ->
  D.definition_of earlier row = Some decl -> D.definition_of s row = Some decl ->
  NoDup (map fst (D.episodes earlier)) ->
  exists dep, In dep (D.requirements decl) /\ D.local dep = false /\
    D.select_export earlier (D.service dep) <> D.select_export s (D.service dep) /\
    ~ Permutation (F.lower_candidates earlier rank (rank (D.component row)) (D.service dep))
        (F.lower_candidates s rank (rank (D.component row)) (D.service dep)).
Proof.
  intros Run Located Root Pointer Episode Accepted Member Retire Wanted Failure
    Captured RankEarlier RankNow Then Now UniqueEarlier.
  destruct (reachable_root_close_requires_retirement_failure_or_stale_view _ _ _ _ _ _ _ _ _
    Run Located Root Pointer Accepted Member) as (found & At & _ & Reason).
  assert (found = e) by congruence. subst found.
  assert (Different : D.compute_view earlier row <> D.compute_view s row).
  { rewrite Captured. intro Equal. destruct Reason as [Retired|[Removed|[Failed|Stale]]]; congruence. }
  pose proof (T.accepted_run_has_unique_keys _ _ Run) as [_ UniqueNow].
  eapply F.changed_ranked_root_view_identifies_lower_candidate_change; eassumption.
Qed.

End RootClose.

Print Assumptions RootClose.chronological_root_close_requires_retirement_failure_or_stale_view.
Print Assumptions RootClose.stale_root_close_identifies_changed_lower_candidate.
