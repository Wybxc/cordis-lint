(** Exact executable physical cleanup across the direct, joint, and
    chronological replay boundaries. *)
From Stdlib Require Import List Bool PeanoNat.
Require JointLifecycle SweptRetirementProgress.
Import ListNotations.
Import JointLifecycle.ChronologicalReplay.
Import SweptRetirementProgress.

Module PhysicalClean.
Local Abbreviation Timeline := (@X.State J.CombinedState).

Definition joint_clean generation := J.Lifecycle (D.Clean generation).
Definition chronological_clean generation := X.Lifecycle (joint_clean generation).

Definition joint_with_direct state direct :=
  J.combined (J.with_base (J.lifecycle state) direct)
    (J.startup_ledger state) (J.reservation_tokens state) (J.pending_ordered state)
    (J.projection_book state) (J.snapshots state) (J.realm_book state).

Lemma joint_clean_is_exact_direct_step state generation :
  J.next state (joint_clean generation) =
  option_map (joint_with_direct state) (D.next (J.direct state) (D.Clean generation)).
Proof.
  unfold joint_clean, J.next, J.lifecycle_projection, J.plain_command, J.next_lifecycle,
    J.lifecycle_next, J.direct.
  destruct (D.next (J.base (J.lifecycle state)) (D.Clean generation)); reflexivity.
Qed.

Theorem direct_clean_iff_ready state generation after :
  D.next state (D.Clean generation) = Some after <->
    D.active_batch (D.routing_state state) = None /\
    exists episode,
      D.episode_at state generation = Some episode /\
      D.clean_ready state generation episode = true /\
      after = D.set_episode state generation (D.set_phase episode D.Cleaning false).
Proof.
  cbn [D.next].
  destruct (D.active_batch (D.routing_state state)) as [batch|] eqn:Batch.
  - split; [discriminate|intros [Impossible _]; discriminate].
  - cbn [D.ordinary_next].
    destruct (D.episode_at state generation) as [episode|] eqn:Located;
      cbn [D.then_check].
    + unfold D.cleanup, D.guarded.
      destruct (D.clean_ready state generation episode) eqn:Guard.
      * split.
        -- intros [= <-]. repeat split. now exists episode.
        -- intros [_ (other & [= <-] & _ & ->)]. reflexivity.
      * split; [discriminate|intros [_ (other & Equal & Impossible & _)]; inversion Equal; congruence].
    + split; [discriminate|intros [_ (other & Impossible & _)]; discriminate].
Qed.

Theorem direct_clean_witnesses_frontier_and_host_readiness state generation after :
  D.next state (D.Clean generation) = Some after ->
  exists episode, RetirementProgress.frontier state generation episode /\
    forall (Outcome : Type) (startup_settled : D.State -> nat -> Prop)
      (cleanup_report : D.State -> nat -> nat -> option Outcome),
      RetirementProgress.host_ready startup_settled cleanup_report state generation episode.
Proof.
  intros Accepted. apply direct_clean_iff_ready in Accepted as (_ & episode & Located & Guard & _).
  unfold D.clean_ready in Guard. rewrite !andb_true_iff, !negb_true_iff in Guard.
  destruct Guard as [[[[[Draining Pending] Claim] Dependents] Invocations] Children].
  exists episode. split.
  - unfold RetirementProgress.frontier.
    split; [exact Located|]. split.
    + unfold RetirementProgress.F.retiring_phase. now rewrite Draining.
    + split; [exact Dependents|].
      intros id child Member. unfold D.nonempty in Children.
      destruct (D.child_instances state generation); contradiction || discriminate.
  - intros Outcome Startup Cleanup. constructor.
    + exact Invocations.
    + congruence.
    + unfold D.no_claim in Claim.
      destruct (D.claimed episode); discriminate.
Qed.

Theorem managed_clean_guard_exact (state : Timeline) generation :
  X.active_watch_drained state generation = true <->
  forall id plan, In (id, plan) (X.intents state) -> X.owner plan = generation ->
    forall watch, D.get (X.managed state) id = Some watch ->
      X.M.closed watch = true /\
      forall draft_id draft, In (draft_id, draft) (X.M.drafts watch) ->
        X.M.phase draft = X.M.Finished.
Proof.
  unfold X.active_watch_drained. rewrite forallb_forall. split.
  - intros Guard id plan Intent Own watch Found.
    specialize (Guard (id, plan) Intent). cbn in Guard. rewrite Own, Nat.eqb_refl, Found in Guard.
    apply andb_true_iff in Guard as [Closed Finished]. split; [exact Closed|].
    rewrite forallb_forall in Finished. intros draft_id draft Entry.
    apply X.M.phase_is_exact. exact (Finished (draft_id, draft) Entry).
  - intros Ready [id plan] Intent.
    destruct (Nat.eqb (X.owner plan) generation) eqn:Own; [|reflexivity].
    destruct (D.get (X.managed state) id) as [watch|] eqn:Found; [|reflexivity].
    apply Nat.eqb_eq in Own.
    destruct (Ready id plan Intent Own watch Found) as [Closed Finished].
    apply andb_true_iff. split; [exact Closed|]. apply forallb_forall.
    intros [draft_id draft] Entry. apply X.M.phase_is_exact.
    exact (Finished draft_id draft Entry).
Qed.

Theorem chronological_clean_exact (state : Timeline) generation after :
  X.next adapter state (chronological_clean generation) = Some after <->
    X.frame state = X.Idle /\
    X.active_watch_drained state generation = true /\
    exists joint, J.next (X.base state) (joint_clean generation) = Some joint /\
      after = X.with_base state joint X.Idle.
Proof.
  unfold chronological_clean, X.next.
  destruct (X.frame state) as [|root rest seen|cut|remaining pending] eqn:Frame.
  - change ((if X.active_watch_drained state generation
             then option_map (fun joint => X.with_base state joint X.Idle)
               (J.next (X.base state) (joint_clean generation))
             else None) = Some after <->
            X.Idle = X.Idle /\ X.active_watch_drained state generation = true /\
            exists joint, J.next (X.base state) (joint_clean generation) = Some joint /\
                    after = X.with_base state joint X.Idle).
    destruct (X.active_watch_drained state generation) eqn:Guard;
      [|split; [discriminate|intros (_ & Impossible & _); discriminate]].
    destruct (J.next (X.base state) (joint_clean generation)) as [joint|] eqn:Joint;
      [|split; [discriminate|intros (_ & _ & ? & Impossible & _); discriminate]].
    split.
    + intros [= <-]. repeat split. now exists joint.
    + intros (_ & _ & other & [= <-] & ->). reflexivity.
  - split; [discriminate|intros (Impossible & _); discriminate].
  - split; [discriminate|intros (Impossible & _); discriminate].
  - destruct remaining, pending as [[watch draft]|].
    all: split; [discriminate|intros (Impossible & _); discriminate].
Qed.

Corollary chronological_clean_keeps_frame_and_managed (state : Timeline) generation after :
  X.next adapter state (chronological_clean generation) = Some after ->
  X.frame after = X.frame state /\ X.managed after = X.managed state /\
  X.intents after = X.intents state /\ X.positions after = X.positions state /\
  X.payloads after = X.payloads state.
Proof.
  intros Accepted. apply chronological_clean_exact in Accepted as (Idle & _ & joint & _ & ->).
  now rewrite Idle.
Qed.

End PhysicalClean.

Print Assumptions PhysicalClean.joint_clean_is_exact_direct_step.
Print Assumptions PhysicalClean.direct_clean_iff_ready.
Print Assumptions PhysicalClean.direct_clean_witnesses_frontier_and_host_readiness.
Print Assumptions PhysicalClean.managed_clean_guard_exact.
Print Assumptions PhysicalClean.chronological_clean_exact.
Print Assumptions PhysicalClean.chronological_clean_keeps_frame_and_managed.

Module ReachableCleanWitness.
Import PhysicalClean.

Definition physical command : @X.Command J.Command := X.Lifecycle (J.Lifecycle command).
Definition local action : @X.Command J.Command := X.Reactive (X.M.DraftEventAt 1 0 action).
Definition awaiting_draft_prefix : list (@X.Command J.Command) :=
  [X.Lifecycle (J.Declare 1 (D.declaration 1 [] [(7, Some 0)] []) []);
   X.Lifecycle (J.Declare 2 (D.declaration 1 [D.dependency 7 false false] [(8, Some 0)] []) []);
   physical (D.Root 10 1 0);
   physical (D.Begin 10 100 []);
   physical (D.Effect 100);
   physical (D.Provide 100 7 false);
   physical (D.EffectEnd 100 true);
   physical (D.Publish 100);
   X.VisibilityBegin (X.Published 100);
   X.VisibilityEnd;
   physical (D.Root 20 2 1);
   physical (D.Begin 20 200 [(7, 100)]);
   physical (D.Effect 200);
   X.DeriveProvide 200 8 1 [(X.source 7 100 0, None)];
   physical (D.EffectEnd 200 true);
   physical (D.Publish 200);
   X.VisibilityBegin (X.Published 200);
   X.Announce (X.Opened 1 200 [(7, 100)] [[]]);
   X.VisibilityEnd;
   X.AttemptInput 1 0 0 [X.Missing];
   local (X.M.Lease 0 X.M.Start);
   physical (D.Request 20 D.Dispose);
   physical (D.Close 200 [200]);
   X.VisibilityBegin (X.Closed [200]);
   X.Announce (X.Retired 1);
   X.VisibilityEnd].

Definition waiting_for_driver :=
  X.run adapter (X.initial adapter) awaiting_draft_prefix.

Definition release_receipts : list (@X.Command J.Command) :=
  [local (X.M.Lease 0 X.M.Acquired);
   local (X.M.EndAttempt false);
   local X.M.Retire;
   local (X.M.Lease 0 X.M.Claim);
   local (X.M.Lease 0 X.M.Released);
   local X.M.Finish].

(** No startup worker, invocation, dependent, or child blocks physical
    cleanup. The chronological guard finds the draft still awaiting a lease. *)
Example physical_ready_while_late_draft_blocks_chronology :
  match waiting_for_driver with
  | None => False
  | Some awaiting =>
      X.frame awaiting = X.Idle /\
      (exists after, J.next (X.base awaiting) (joint_clean 200) = Some after) /\
      X.active_watch_drained awaiting 200 = false /\
      X.next adapter awaiting (chronological_clean 200) = None
  end.
Proof. vm_compute. repeat split. now eexists. Qed.

(** Accepted late-acquire, claim and release observations discharge the
    sole additional obstruction without a physical transition. *)
Example physical_idle_clean_resumes_after_exact_draft_receipts :
  match waiting_for_driver with
  | None => False
  | Some awaiting =>
      match X.run adapter awaiting release_receipts with
      | None => False
      | Some ready =>
          X.frame ready = X.Idle /\
          X.base ready = X.base awaiting /\
          X.active_watch_drained ready 200 = true /\
          exists after, X.next adapter ready (chronological_clean 200) = Some after
      end
  end.
Proof. vm_compute. repeat split. now eexists. Qed.

End ReachableCleanWitness.

Print Assumptions ReachableCleanWitness.physical_ready_while_late_draft_blocks_chronology.
Print Assumptions ReachableCleanWitness.physical_idle_clean_resumes_after_exact_draft_receipts.
