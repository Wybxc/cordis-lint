(** Authenticated startup observations may repeat at one exact physical
    state. Management progress must quotient such observations. *)
From Stdlib Require Import List Bool PeanoNat.
Require JointLifecycle.
Import ListNotations.

Module StartupReadStutter.
Module J := JointLifecycle.JointReplay.
Module D := DirectLifecycle.DirectReplay.
Module X := ChronologicalBucketCut.ChronologicalBucket.

Theorem admitted_read_leaves_full_joint_state_unchanged
    s after generation job provider service member value authority :
  J.next s (J.SnapshotRead generation job provider service member value authority) = Some after ->
  after = s.
Proof.
  unfold J.next, J.lifecycle_projection, J.outside_admission_batch.
  destruct (D.active_batch (D.routing_state (J.direct s))); [discriminate|].
  cbn [D.then_check J.plain_command J.ordered_plan J.projection_plan J.observation_plan].
  destruct (J.B.read (J.snapshots s) (J.projection_book s) (J.direct s)
    generation job provider service member value authority) as [read|] eqn:Reads;
    [|discriminate].
  pose proof (J.B.read_checks_current_scope_and_exact_committed_value _ _ _ _ _ _ _ _ _ _ _ Reads)
    as [-> _].
  cbn [D.then_check J.realm_plan J.startup_plan J.quiet_plan J.execute_startup].
  intros [= <-]. now destruct s.
Qed.

Definition adapter := JointLifecycle.ChronologicalReplay.adapter.

Theorem admitted_read_leaves_full_chronological_state_unchanged
    s after generation job provider service member value authority :
  X.next adapter s (X.Lifecycle (J.SnapshotRead generation job provider service member value authority)) = Some after ->
  after = s.
Proof.
  unfold X.next.
  destruct (X.frame s) as [|root rest seen|cut|pending due] eqn:Frame;
    try discriminate;
    try solve [destruct pending, due as [[watch draft]|]; discriminate].
  change (D.then_check
    (J.next (X.base s) (J.SnapshotRead generation job provider service member value authority))
    (fun next => Some (X.with_base s next X.Idle)) = Some after -> after = s).
  destruct (J.next (X.base s) (J.SnapshotRead generation job provider service member value authority))
    as [next|] eqn:Read; [|discriminate].
  apply admitted_read_leaves_full_joint_state_unchanged in Read as ->.
  cbn [D.then_check]. intros [= <-].
  destruct s. cbn [X.frame] in Frame. now subst.
Qed.

Lemma repeat_accepted_self_loop s command n :
  X.next adapter s command = Some s ->
  X.run adapter s (repeat command n) = Some s.
Proof.
  intros Self. induction n; cbn [repeat X.run]; [reflexivity|].
  now rewrite Self.
Qed.

Definition physical command := X.Lifecycle (J.Lifecycle command).

Definition prefix : list (@X.Command J.Command) :=
  [X.Lifecycle (J.DeclarePublished 1 (D.declaration 1 [] [(7, Some 0)] []) [] None [(7, [9])]);
   X.Lifecycle (J.Declare 2 (D.declaration 1 [D.dependency 7 false false] [] []) []);
   physical (D.Root 10 1 0);
   physical (D.Begin 10 100 []);
   physical (D.Effect 100);
   physical (D.Provide 100 7 false);
   X.Lifecycle (J.SnapshotSeal 100 7 9 [49]);
   physical (D.EffectEnd 100 true);
   physical (D.Publish 100);
   X.VisibilityBegin (X.Published 100);
   X.VisibilityEnd;
   physical (D.Root 20 2 1);
   physical (D.Begin 20 200 [(7, 100)]);
   physical (D.Effect 200);
   physical (D.StartupJob 200 0 true);
   physical (D.EffectEnd 200 true);
   physical (D.StartingEvent 200);
   physical (D.StartupJobStart 200 0)].

Definition exact_read := X.Lifecycle (J.SnapshotRead 200 0 100 7 9 [49] None).

Example real_structured_startup_read_loop_is_reachable :
  exists s,
    X.run adapter (X.initial adapter) prefix = Some s /\
    X.next adapter s exact_read = Some s.
Proof. eexists. vm_compute. split; reflexivity. Qed.

Theorem arbitrarily_many_identical_admitted_reads_after_one_fixed_prefix n :
  exists s,
    X.run adapter (X.initial adapter) prefix = Some s /\
    X.run adapter s (repeat exact_read n) = Some s.
Proof.
  destruct real_structured_startup_read_loop_is_reachable as (s & Prefix & Self).
  exists s. split; [exact Prefix|now apply repeat_accepted_self_loop].
Qed.


Definition keep_receipt (command : @X.Command J.Command) :=
  match command with
  | X.Lifecycle (J.SnapshotRead _ _ _ _ _ _ _) => false
  | _ => true
  end.

Definition erase_startup_observations cmds := filter keep_receipt cmds.
Definition startup_observations cmds := filter (fun cmd => negb (keep_receipt cmd)) cmds.

Lemma removed_receipt_is_a_snapshot_read command :
  keep_receipt command = false ->
  exists generation job provider service member value authority,
    command = X.Lifecycle (J.SnapshotRead generation job provider service member value authority).
Proof.
  destruct command; cbn [keep_receipt]; try discriminate.
  match goal with lifecycle : J.Command |- _ => destruct lifecycle end; cbn [keep_receipt]; try discriminate.
  intro Dropped. repeat eexists.
Qed.

(** Authenticate the original receipt first. The proof preserves the exact
    endpoint only for an already accepted input word. *)
Theorem erasing_observation_receipts_preserves_actual_chronological_endpoint s word after :
  X.run adapter s word = Some after ->
  X.run adapter s (erase_startup_observations word) = Some after.
Proof.
  revert s. induction word as [|command rest IH]; intros s Accepted; [exact Accepted|].
  cbn [X.run] in Accepted.
  destruct (X.next adapter s command) as [middle|] eqn:Admitted; [|discriminate].
  cbn [D.then_check] in Accepted. unfold erase_startup_observations in *. cbn [filter].
  destruct (keep_receipt command) eqn:Keep.
  - cbn [X.run]. rewrite Admitted. exact (IH _ Accepted).
  - apply removed_receipt_is_a_snapshot_read in Keep as (generation & job & provider & service & member & value & authority & ->).
    apply admitted_read_leaves_full_chronological_state_unchanged in Admitted as ->.
    exact (IH _ Accepted).
Qed.

Lemma total_receipts_partition_into_structural_and_snapshot_reads word :
  length word = length (erase_startup_observations word) + length (startup_observations word).
Proof.
  unfold erase_startup_observations, startup_observations.
  induction word as [|command rest IH]; cbn [filter length]; [reflexivity|].
  destruct (keep_receipt command); cbn [negb length]; rewrite IH; [reflexivity|now rewrite Nat.add_succ_r].
Qed.

Example erasure_is_not_a_validator_for_an_unauthorized_original :
  X.run adapter (X.initial adapter) [exact_read] = None /\
  X.run adapter (X.initial adapter) (erase_startup_observations [exact_read]) = Some (X.initial adapter).
Proof. split; reflexivity. Qed.

End StartupReadStutter.
Print Assumptions StartupReadStutter.admitted_read_leaves_full_chronological_state_unchanged.
Print Assumptions StartupReadStutter.arbitrarily_many_identical_admitted_reads_after_one_fixed_prefix.
Print Assumptions StartupReadStutter.erasing_observation_receipts_preserves_actual_chronological_endpoint.
