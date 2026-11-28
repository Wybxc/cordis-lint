(** Work bound for a full endpoint accepted by the combined lifecycle replay. *)
From Stdlib Require Import List Bool PeanoNat Lia.
Require JointLifecycle ReactiveCutAutomatic LexicalRealmRank.
Import ListNotations.

Module JointCutBound.
Module B := ReactiveCutAutomatic.AutomaticCutBound.
Module J := JointLifecycle.JointReplay.
Module Joined := JointLifecycle.ChronologicalReplay.
Module X := Joined.X.
Module R := B.R.
Module D := Joined.D.
Module Realm := J.R.
Module Rank := LexicalRealmRank.LexicalRank.

Theorem accepted_joint_endpoint_bounds_grouped_attempts word after sealed watch :
  X.run Joined.adapter Joined.initial word = Some after ->
  X.next Joined.adapter after (X.Lifecycle J.JointComplete) = Some sealed ->
  length (R.attempts_at watch (B.managed_word word)) <= B.actual_end_count word /\
  B.actual_end_count word <= B.actual_sources Joined.adapter word.
Proof.
  intros Run End. pose proof (Joined.chronological_complete_checks_both_quiet_layers _ _ End) as [Idle _].
  split.
  - exact (B.accepted_idle_endpoint_bounds_attempts_by_completed_cuts _ _ _ watch Run Idle).
  - pose proof (B.accepted_word_balances_cut_markers _ _ _ _ Run) as Balance.
    unfold B.open_depth in Balance. rewrite Idle in Balance. cbn [Joined.initial X.initial X.frame Nat.add] in Balance.
    pose proof (B.accepted_cut_markers_are_bounded_by_actual_physical_sources _ _ _ _ Run) as Sources.
    change (B.actual_cut_count word + B.waiting_marker after <= 0 + B.actual_sources Joined.adapter word) in Sources.
    lia.
Qed.

(** Rank the declared spawn and exported provider edges of one fixed
    physical catalog. Optional global dependencies create the same edges
    as required ones. A local dependency is resolved through ancestry;
    its predecessor rank follows the strictly ranked spawn path. *)
Definition fixed_catalog_order := Realm.fixed_catalog_order.

Definition fixed_predecessor table source target : Prop :=
  exists producer consumer,
    D.get table source = Some producer /\ D.get table target = Some consumer /\
    (In target (D.children producer) \/
     exists dep priority, In dep (D.requirements consumer) /\ D.local dep = false /\
       D.get (D.provisions producer) (D.service dep) = Some (Some priority)).

Lemma fixed_predecessor_reflects_realm_edge table source target :
  fixed_predecessor table source target <-> Realm.edges table source target = true.
Proof.
  unfold fixed_predecessor, Realm.edges.
  destruct (D.get table source) as [producer|], (D.get table target) as [consumer|];
    try solve [split; [intros (? & ? & Source & Target & _);
      first [discriminate Source | discriminate Target] | discriminate]].
  rewrite orb_true_iff, D.member_spec, existsb_exists. split.
  - intros (p & c & [= <-] & [= <-] & [Spawn|(dep & priority & Declared & Global & Export)]).
    + now left.
    + right. exists dep. split; [exact Declared|]. now rewrite Global, Export.
  - intros [Spawn|(dep & Declared & Edge)]; exists producer, consumer; repeat split; auto.
    right. apply andb_true_iff in Edge as [Global Export]. apply negb_true_iff in Global.
    destruct (D.get (D.provisions producer) (D.service dep)) as [[priority|]|] eqn:Provision; try discriminate.
    now exists dep, priority.
Qed.

Theorem fixed_catalog_has_bounded_predecessor_rank table order :
  fixed_catalog_order table = Some order ->
  exists rank : nat -> nat, (forall component, rank component <= length order) /\
    forall source target, fixed_predecessor table source target -> rank source < rank target.
Proof.
  unfold fixed_catalog_order, Realm.fixed_catalog_order. intros Accepted.
  apply Realm.stable_order_reflects_actual_predecessors in Accepted.
  destruct (Rank.feasible_order_has_bounded_rank _ _ _ Accepted) as (rank & Bound & Increases).
  exists rank. split; [exact Bound|]. intros source target Edge.
  apply Increases.
  - destruct Edge as (producer & consumer & Source & _). apply D.get_recorded in Source.
    exact (in_map fst table (source, producer) Source).
  - destruct Edge as (producer & consumer & _ & Target & _). apply D.get_recorded in Target.
    exact (in_map fst table (target, consumer) Target).
  - now apply fixed_predecessor_reflects_realm_edge.
Qed.

End JointCutBound.
Print Assumptions JointCutBound.accepted_joint_endpoint_bounds_grouped_attempts.
Print Assumptions JointCutBound.fixed_catalog_has_bounded_predecessor_rank.
