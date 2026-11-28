(** The root attempt cause is a receipt of the accepted joint chronology. *)
From Stdlib Require Import List Bool.
Require JointDirectProjection DirectCatalogRank RankedRootAttempt DirectCandidateCausality DirectCandidateStep
  DirectOwnership DirectTableDomain RankedRootCatalogBudget.
Import ListNotations.

Module JointRootCause.
Module P := JointDirectProjection.DirectProjection.
Module T := DirectTableDomain.DirectTableKeys.
Module O := DirectOwnership.Ownership.
Module J := P.J.
Module X := P.X.
Module D := P.D.
Module Joined := P.Joined.

Local Abbreviation Command := (@X.Command J.Command).
Local Abbreviation State := (@X.State J.CombinedState).

Definition direct_state (state : State) := J.direct (X.base state).
Definition receipt (action : D.Command) : Command := X.Lifecycle (J.Lifecycle action).
Definition checked := X.run Joined.adapter.
Definition accepted := X.next Joined.adapter.

Lemma direct_cons event word :
  P.only_direct (event :: word) =
    match P.direct_action event with
    | Some action => action :: P.only_direct word
    | None => P.only_direct word
    end.
Proof. unfold P.only_direct. cbn [flat_map]. now destruct (P.direct_action event). Qed.

Lemma projected_occurrence_has_source word before action after :
  P.only_direct word = before ++ action :: after ->
  exists prefix event suffix,
    word = prefix ++ event :: suffix /\
    P.only_direct prefix = before /\ P.direct_action event = Some action /\
    P.only_direct suffix = after.
Proof.
  revert before. induction word as [|head rest IH]; intros before Projection.
  - destruct before; discriminate.
  - rewrite direct_cons in Projection. destruct (P.direct_action head) as [direct|] eqn:At.
    + destruct before as [|first before].
      * cbn [app] in Projection. injection Projection as <- Tail.
        exists [], head, rest. auto.
      * cbn [app] in Projection. injection Projection as Head Tail.
        destruct (IH _ Tail) as (left & event & right & Rest & Left & Label & Right).
        exists (head :: left), event, right. cbn [app]. rewrite <- Rest, direct_cons, At, Left, Head. auto.
    + destruct (IH _ Projection) as (left & event & right & Rest & Left & Label & Right).
      exists (head :: left), event, right. cbn [app]. rewrite <- Rest, direct_cons, At, Left. auto.
Qed.

Lemma accepted_chronology_splits_at_receipt s prefix event suffix last :
  checked s (prefix ++ event :: suffix) = Some last ->
  exists before after,
    checked s prefix = Some before /\ accepted before event = Some after /\ checked after suffix = Some last.
Proof.
  revert s. induction prefix as [|head tail IH]; intros s Run; unfold checked in *; cbn [app X.run] in Run.
  - destruct (X.next Joined.adapter s event) as [after|] eqn:Step; [|discriminate].
    exists s, after. auto.
  - destruct (X.next Joined.adapter s head) as [middle|] eqn:Step; [|discriminate].
    cbn [D.then_check] in Run.
    destruct (IH _ Run) as (before & after & Prefix & Event & Suffix).
    exists before, after. cbn [X.run]. now rewrite Step.
Qed.

Definition literal_lifecycle_action action :=
  match action with D.Begin _ _ _ | D.Request _ _ | D.Publish _ | D.Close _ _ => True | _ => False end.

Lemma literal_lifecycle_action_has_literal_receipt event action :
  literal_lifecycle_action action ->
  P.direct_action event = Some action -> event = receipt action.
Proof.
  destruct event; cbn [P.direct_action P.physical_command]; try discriminate.
  - destruct command; cbn [P.direct_label J.plain_command]; try discriminate;
      try solve [intros Allowed [= <-]; contradiction].
    + now intros _ [= <-].
    + destruct order_key; intros Allowed [= <-]; contradiction.
  - destruct authority as [[alias member]|]; intros Allowed [= <-]; contradiction.
  - intros Allowed [= <-]; contradiction.
Qed.

Lemma projected_begin_absence word id :
  Forall (fun event => forall g v, event <> receipt (D.Begin id g v)) word ->
  Forall (fun action => forall g v, action <> D.Begin id g v) (P.only_direct word).
Proof.
  intros None. apply Forall_forall. intros action.
  unfold P.only_direct. intro InProjection.
  apply in_flat_map in InProjection as (event & InWord & Provides).
  intros g v Equal. subst action. destruct (P.direct_action event) as [direct|] eqn:Found; [|contradiction].
  destruct Provides as [Equal|[]]. subst direct.
  pose proof (literal_lifecycle_action_has_literal_receipt event (D.Begin id g v) I Found) as Raw.
  rewrite Forall_forall in None. exact (None event InWord g v Raw).
Qed.

Lemma projected_restart_is_literal word id :
  In (D.Request id D.Restart) (P.only_direct word) ->
  In (receipt (D.Request id D.Restart)) word.
Proof.
  unfold P.only_direct. intros InProjection.
  apply in_flat_map in InProjection as (event & Present & Command).
  destruct (P.direct_action event) as [direct|] eqn:Found; [|contradiction].
  destruct Command as [Equal|[]]. subst direct.
  now rewrite <- (literal_lifecycle_action_has_literal_receipt _ (D.Request id D.Restart) I Found).
Qed.

Theorem completed_chronology_assigns_root_restart_cause
    history s first middle resumed endpoint sealed id root slot old_generation new_generation
    old_view new_view between tail :
  checked Joined.initial history = Some s ->
  D.get (D.instances (direct_state s)) id = Some root ->
  D.placement root = D.AtRoot slot ->
  accepted s (receipt (D.Begin id old_generation old_view)) = Some first ->
  checked first between = Some middle ->
  Forall (fun event => forall g v, event <> receipt (D.Begin id g v)) between ->
  accepted middle (receipt (D.Begin id new_generation new_view)) = Some resumed ->
  checked resumed tail = Some endpoint ->
  accepted endpoint (X.Lifecycle J.JointComplete) = Some sealed ->
  exists order (rank : nat -> nat),
    DirectCatalogRank.FinalCatalogRank.R.fixed_catalog_order (D.declarations (direct_state endpoint)) = Some order /\
    (forall component, rank component <= length order) /\
    (In (receipt (D.Request id D.Restart)) between \/
      exists dep declaration prefix action suffix before after generation priority,
        D.definition_of (direct_state s) root = Some declaration /\
        In dep (D.requirements declaration) /\ D.local dep = false /\
        between = prefix ++ receipt action :: suffix /\
        checked first prefix = Some before /\
        accepted before (receipt action) = Some after /\
        checked after suffix = Some middle /\
        DirectCandidateCausality.CandidateCausality.public_cut_for (direct_state before) action (direct_state after) rank root (D.service dep) generation priority).
Proof.
  intros History Root Placement Begin Between NoBegin Again Tail Complete.
  destruct (DirectCatalogRank.FinalCatalogRank.completed_catalog_rank_applies_to_reachable_prefixes _ _ Complete)
    as (order & rank & Order & Bounded & FinalRank & _).
  exists order, rank. split; [exact Order|]. split; [exact Bounded|].
  pose proof (P.accepted_chronology_projects_exact_direct_run _ _ _ History) as DHistory.
  pose proof (P.chronological_step_keeps_exact_direct_state _ _ _ Begin) as DBegin.
  pose proof (P.accepted_chronology_projects_exact_direct_run _ _ _ Between) as DBetween.
  pose proof (P.chronological_step_keeps_exact_direct_state _ _ _ Again) as DAgain.
  change (D.run_checked D.initial (P.only_direct history) = Some (direct_state s)) in DHistory.
  change (D.run_checked (direct_state first) (P.only_direct between) = Some (direct_state middle)) in DBetween.
  change (D.next (direct_state s) (D.Begin id old_generation old_view) = Some (direct_state first)) in DBegin.
  change (D.next (direct_state middle) (D.Begin id new_generation new_view) = Some (direct_state resumed)) in DAgain.
  assert (Middle : D.run_checked D.initial (P.only_direct history ++ D.Begin id old_generation old_view :: P.only_direct between) =
    Some (direct_state middle)).
  { eapply O.accepted_run_append; [exact DHistory|].
    cbn [D.run_checked]. rewrite DBegin. exact DBetween. }
  assert (Continuation : checked middle (receipt (D.Begin id new_generation new_view) :: tail) = Some endpoint).
  { unfold checked. cbn [X.run]. unfold accepted in Again. now rewrite Again. }
  pose proof (P.accepted_chronology_projects_exact_direct_run _ _ _ Continuation) as DirectContinuation.
  destruct (T.accepted_run_has_unique_keys _ _ Middle) as [Instances Episodes].
  pose proof (proj2 (T.accepted_run_preserves_tables _ _ _ DirectContinuation Instances Episodes)) as Extends.
  destruct (RankedRootAttempt.RankedAttempt.successive_ranked_root_begins_charge_a_real_transition _ _ _ _ _ _ _ _ _ _ _ _ _ _ _
    DHistory Root Placement DBegin DBetween (projected_begin_absence _ _ NoBegin) DAgain Extends FinalRank)
    as [Restart|(dep & declaration & prefix & action & suffix & before & after & generation & priority &
                Declared & Member & Global & Projection & Prefix & Step & Suffix & Cut)].
  - left. now apply projected_restart_is_literal.
  - right.
    destruct (projected_occurrence_has_source _ _ _ _ Projection)
      as (earlier & event & later & Word & Earlier & Label & Later).
    assert (Literal : literal_lifecycle_action action).
    { unfold DirectCandidateCausality.CandidateCausality.public_cut_for in Cut.
      destruct Cut as [(_ & _ & Cause & _)|(_ & _ & Cause & _)];
        destruct action; cbn [DirectCandidateStep.CandidateStep.publishes DirectCandidateStep.CandidateStep.closes] in Cause; try contradiction; exact I. }
    pose proof (literal_lifecycle_action_has_literal_receipt _ _ Literal Label) as Raw.
    rewrite Word in Between.
    destruct (accepted_chronology_splits_at_receipt _ _ _ _ _ Between)
      as (previous & next & ActualPrefix & ActualStep & ActualSuffix).
    pose proof (P.accepted_chronology_projects_exact_direct_run _ _ _ ActualPrefix) as DirectPrefix.
    change (D.run_checked (direct_state first) (P.only_direct earlier) = Some (direct_state previous)) in DirectPrefix.
    rewrite Earlier, Prefix in DirectPrefix. injection DirectPrefix as Before. subst before.
    pose proof (P.chronological_step_keeps_exact_direct_state _ _ _ ActualStep) as DirectStep.
    unfold P.labeled_step in DirectStep. rewrite Label in DirectStep.
    change (D.next (direct_state previous) action = Some (direct_state next)) in DirectStep.
    rewrite Step in DirectStep. injection DirectStep as After. subst after.
    exists dep, declaration, earlier, action, later, previous, next, generation, priority.
    subst event. repeat split; assumption.
Qed.

Import RankedRootCatalogBudget.CatalogBudget.

Theorem completed_chronology_root_starts_within_ranked_budget word terminal sealed :
  checked Joined.initial word = Some terminal ->
  accepted terminal (X.Lifecycle J.JointComplete) = Some sealed ->
  exists order (rank : nat -> nat),
    DirectCatalogRank.FinalCatalogRank.R.fixed_catalog_order (D.declarations (direct_state terminal)) = Some order /\
    (forall component, rank component <= length order) /\
    root_total (P.only_direct word) <=
      length (root_rows (P.only_direct word)) +
      restarts (P.only_direct word) +
      catalog_visibility_charges rank
        (root_rows (P.only_direct word)) D.initial (P.only_direct word).
Proof.
  intros Run Complete.
  destruct (DirectCatalogRank.FinalCatalogRank.completed_catalog_rank_applies_to_reachable_prefixes _ _ Complete)
    as (order & rank & Catalog & Bound & Ranked & _).
  exists order, rank. split; [exact Catalog|]. split; [exact Bound|].
  eapply accepted_catalog_root_starts_have_ranked_budget
    with (last := direct_state terminal) (table := D.declarations (direct_state terminal)).
  - exact (P.accepted_chronology_projects_exact_direct_run _ _ _ Run).
  - unfold T.subtable. intros component declaration Lookup. exact Lookup.
  - exact Ranked.
Qed.

End JointRootCause.
Print Assumptions JointRootCause.completed_chronology_assigns_root_restart_cause.
Print Assumptions JointRootCause.completed_chronology_root_starts_within_ranked_budget.
