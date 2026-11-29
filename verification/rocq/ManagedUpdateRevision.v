(** An actual Cordis contribution and exact undo can change a public
    observation without disturbing the captured provision ID. *)
From Stdlib Require Import List PeanoNat Lia Permutation.
From Cordis Require Import Service Calculus Progress Contrib.
From Cordis Require Import Examples.LiveReadSchedules.
Import ListNotations.

Module ManagedUpdateRevision.
Module W := LiveReadSchedules.
Local Abbreviation Sigma := W.live_service.
Local Abbreviation State := (@Calculus.State nat Sigma nat).
Local Abbreviation run := (run_labels Nat.eq_dec Sigma W.components (@Calculus.init nat Sigma nat)).

Definition answer (s : State) :=
  option_map (bst Sigma) (binds Sigma s W.result_key).

Definition same_provider (s : State) :=
  match binds Sigma s W.source_key with
  | Some b => (pid Sigma b, bst Sigma b)
  | None => (0, [])
  end.

Definition reader_capture (s : State) :=
  match fibers Sigma s 3 with Some f => view_of Sigma (life Sigma f) | None => [] end.

Definition before_write := W.startup_prefix ++ [LStep 3; LStep 3; LStep 3].
Definition after_write := before_write ++ [LStep 2; LStep 2].
Definition after_inverse := after_write ++ [ORestart 2; LUndo 2; LUnloaded 2].
Definition observe (s : State) :=
  match binds Sigma s 0 with
  | Some b => Some (resolve nat nat nat Nat.eq_dec Nat.eq_dec Nat.eq_dec W.public_name
                      (fun n => n) (bst Sigma b) 0 0)
  | None => None
  end.
Definition capture_and_target (s : State) :=
  (reader_capture s, target Sigma W.components s 3).
Definition snapshot (labels : list (@Label nat)) :=
  option_map (fun s => (next Sigma s, capture_and_target s, observe s, answer s)) (run labels).

Theorem one_provider_aba_and_global_token_counter_misses_inverse :
  snapshot before_write = Some (6, ([(0, 1)], Some [(0, 1)]), Some RAbsent, Some (W.stored 0)) /\
  snapshot after_write = Some (7, ([(0, 1)], Some [(0, 1)]), Some (ROne 4 7), Some (W.stored 0)) /\
  snapshot after_inverse = Some (7, ([(0, 1)], Some [(0, 1)]), Some RAbsent, Some (W.stored 0)).
Proof. vm_compute. auto. Qed.

Example write_and_inverse_erase_to_the_original_contribution_state :
  option_map (fun s => same_provider s) (run before_write) =
  option_map (fun s => same_provider s) (run after_inverse).
Proof. vm_compute. reflexivity. Qed.

Definition low := (8, 0, 3).
Definition high := W.contribution.
Definition ordering_program (c : nat) : @Component nat Sigma nat :=
  match c with
  | 0 => W.components 0
  | 1 => mkComponent [0] [] (POp (Σ:=Sigma) 0 (Contribute low) (fun _ => PDone)) []
  | _ => W.components 1
  end.
Definition order_prefix : list (@Label nat) :=
  [OInsert 0; LBegin 0; LStep 0; LStep 0; OInsert 1; OInsert 2; LBegin 2; LBegin 3].
Definition order_run := run_labels Nat.eq_dec Sigma ordering_program (@Calculus.init nat Sigma nat).
Definition ordered_state suffix := option_map same_provider (order_run (order_prefix ++ suffix)).
Definition ordered_observe suffix := option_map observe (order_run (order_prefix ++ suffix)).

Definition low_first : list (@Label nat) := [LStep 2; LStep 2; LStep 3; LStep 3].
Definition high_first : list (@Label nat) := [LStep 3; LStep 3; LStep 2; LStep 2].

Theorem two_real_contribution_orders_have_the_same_erased_state_but_different_changes :
  ordered_state low_first = Some (1, [high; low]) /\
  ordered_state high_first = Some (1, [low; high]) /\
  Permutation [high; low] [low; high] /\
  ordered_observe [] = Some (Some RAbsent) /\
  ordered_observe [LStep 2; LStep 2] = Some (Some (ROne 8 3)) /\
  ordered_observe [LStep 3; LStep 3] = Some (Some (ROne 4 7)) /\
  ordered_observe low_first = Some (Some (ROne 4 7)) /\
  ordered_observe high_first = Some (Some (ROne 4 7)).
Proof. repeat split; try apply perm_swap; vm_compute; reflexivity. Qed.

Section LogicalRevisions.
Context {Observation : Type} (equal : forall x y : Observation, {x = y} + {x <> y}).

Definition increment before after stamp := if equal before after then stamp else S stamp.

Fixpoint track_changes stamp before (next : list Observation) : nat :=
  match next with
  | [] => stamp
  | observed :: rest => track_changes (increment before observed stamp) observed rest
  end.

Lemma track_changes_never_decreases trail stamp before :
  stamp <= track_changes stamp before trail.
Proof.
  revert stamp before; induction trail as [|current rest IH]; simpl; intros stamp before; [lia|].
  apply Nat.le_trans with (m := increment before current stamp); [unfold increment; destruct (equal before current); lia|apply IH].
Qed.

Theorem equal_stamps_exclude_observable_aba trail stamp before :
  track_changes stamp before trail = stamp -> Forall (eq before) trail.
Proof.
  revert stamp before; induction trail as [|current rest IH]; intros stamp before At; [constructor|].
  simpl in At. unfold increment in At. destruct (equal before current) as [->|Diff].
  - constructor; [reflexivity|eapply IH; exact At].
  - pose proof (track_changes_never_decreases rest (S stamp) current). lia.
Qed.

Theorem observable_change_invalidates_even_a_restored_value before changed stamp :
  before <> changed ->
  track_changes stamp before [changed; before] = S (S stamp).
Proof. intros Diff. simpl. unfold increment. repeat destruct (equal _ _); try congruence. Qed.

End LogicalRevisions.

Definition answer_eq (x y : Res nat nat) : {x = y} + {x <> y}.
Proof. decide equality; apply Nat.eq_dec. Defined.
Definition observation_eq (x y : option (Res nat nat)) : {x = y} + {x <> y}.
Proof. decide equality; apply answer_eq. Defined.

Fixpoint replay_revision program (s : State) stamp (labels : list (@Label nat)) : option (State * nat) :=
  match labels with
  | [] => Some (s, stamp)
  | label :: rest =>
      match step Nat.eq_dec Sigma program s label with
      | Some next =>
          replay_revision program next
            (increment observation_eq (observe s) (observe next) stamp) rest
      | None => None
      end
  end.

Theorem tracked_logical_revision_erases_to_actual_calculus program s stamp labels :
  option_map fst (replay_revision program s stamp labels) =
  run_labels Nat.eq_dec Sigma program s labels.
Proof.
  revert s stamp; induction labels as [|label rest IH]; intros s stamp;
    cbn [replay_revision run_labels]; [reflexivity|].
  destruct (step Nat.eq_dec Sigma program s label); [apply IH|reflexivity].
Qed.

Definition revision_after prefix_run program tail :=
  match prefix_run with
  | Some initial => option_map snd (replay_revision program initial 0 tail)
  | None => None
  end.

Theorem actual_undo_keeps_history_of_equal_restored_values :
  revision_after (run before_write) W.components [LStep 2; LStep 2] = Some 1 /\
  revision_after (run before_write) W.components [LStep 2; LStep 2; ORestart 2; LUndo 2; LUnloaded 2] = Some 2.
Proof. vm_compute. auto. Qed.

Theorem observable_revisions_across_same_ending_bag_depend_on_history :
  revision_after (order_run order_prefix) ordering_program low_first = Some 2 /\
  revision_after (order_run order_prefix) ordering_program high_first = Some 1.
Proof. vm_compute. auto. Qed.


Fixpoint observation_cuts program (s : State) (labels : list (@Label nat)) :=
  match labels with
  | [] => Some (s, @nil (option (Res nat nat)))
  | label :: rest =>
      match step Nat.eq_dec Sigma program s label with
      | Some next => option_map (fun '(final, trail) => (final, observe next :: trail))
          (observation_cuts program next rest)
      | None => None
      end
  end.

Lemma revision_counts_exact_calculus_observation_cuts program s stamp labels :
  replay_revision program s stamp labels =
  option_map (fun '(final, trail) => (final, track_changes observation_eq stamp (observe s) trail))
    (observation_cuts program s labels).
Proof.
  revert s stamp; induction labels as [|label rest IH]; intros s stamp;
    cbn [replay_revision observation_cuts]; [reflexivity|].
  destruct (step Nat.eq_dec Sigma program s label) as [after|]; [|reflexivity].
  rewrite IH. destruct (observation_cuts program after rest) as [[final trail]|]; reflexivity.
Qed.

Theorem unchanged_revision_certifies_every_actual_observation_cut program s stamp labels after :
  replay_revision program s stamp labels = Some (after, stamp) ->
  exists trail, observation_cuts program s labels = Some (after, trail) /\
    Forall (eq (observe s)) trail.
Proof.
  rewrite revision_counts_exact_calculus_observation_cuts.
  destruct (observation_cuts program s labels) as [[actual trail]|]; [|discriminate].
  cbn [option_map]. intros E. injection E as -> Same.
  exists trail. split; [reflexivity|].
  exact (equal_stamps_exclude_observable_aba observation_eq _ _ _ Same).
Qed.

End ManagedUpdateRevision.

Print Assumptions ManagedUpdateRevision.one_provider_aba_and_global_token_counter_misses_inverse.
Print Assumptions ManagedUpdateRevision.two_real_contribution_orders_have_the_same_erased_state_but_different_changes.
Print Assumptions ManagedUpdateRevision.equal_stamps_exclude_observable_aba.
Print Assumptions ManagedUpdateRevision.observable_change_invalidates_even_a_restored_value.

Print Assumptions ManagedUpdateRevision.tracked_logical_revision_erases_to_actual_calculus.
Print Assumptions ManagedUpdateRevision.actual_undo_keeps_history_of_equal_restored_values.
Print Assumptions ManagedUpdateRevision.observable_revisions_across_same_ending_bag_depend_on_history.

Print Assumptions ManagedUpdateRevision.unchanged_revision_certifies_every_actual_observation_cut.
