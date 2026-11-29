(** All six swept-retirement commands spend physical DirectReplay work.
    The measure has no dependency on host fairness. *)
From Stdlib Require Import List Bool PeanoNat Lia Arith.Wf_nat.
Require DirectLifecycle DirectTableDomain SweptRetirementProgress.
Import ListNotations.

Module RetirementPotential.
Module D := DirectLifecycle.DirectReplay.
Module K := DirectTableDomain.DirectTableKeys.
Module R := SweptRetirementProgress.RetirementProgress.

Definition bit (flag : bool) := if flag then 1 else 0.
Definition claim_credit (token : option nat) := match token with Some _ => 1 | None => 0 end.
Definition episode_credit e :=
  1 + bit (D.draining e) + bit (D.startup_pending e) +
    2 * length (D.journal e) + claim_credit (D.claimed e).
Definition table_credit {A : Type} (credit : A -> nat) (table : D.Map A) :=
  fold_right (fun row remaining => credit (snd row) + remaining) 0 table.
Definition potential s := length (D.instances s) + table_credit episode_credit (D.episodes s).

Lemma table_credit_of_units {A} (table : D.Map A) :
  table_credit (fun _ => 1) table = length table.
Proof.
  induction table as [|[id value] rest IH]; [reflexivity|].
  change (S (table_credit (fun _ => 1) rest) = S (length rest)). now f_equal.
Qed.

Lemma dropping_rows_never_adds_credit {A} (credit : A -> nat) (table : D.Map A) id :
  table_credit credit (D.drop table id) <= table_credit credit table.
Proof.
  induction table as [|[key value] rest IH]; [reflexivity|].
  unfold D.drop at 1. cbn [filter fst].
  destruct (id =? key); cbn [negb].
  - change (table_credit credit (D.drop rest id) <= credit value + table_credit credit rest).
    lia.
  - change (credit value + table_credit credit (D.drop rest id) <= credit value + table_credit credit rest).
    lia.
Qed.

Lemma dropping_known_row_debits_credit {A} (credit : A -> nat) (table : D.Map A) id value :
  D.get table id = Some value ->
  credit value + table_credit credit (D.drop table id) <= table_credit credit table.
Proof.
  induction table as [|[key row] rest IH]; [discriminate|].
  unfold D.get, D.drop at 1. cbn [find filter fst].
  destruct (id =? key) eqn:Same; cbn [option_map snd negb].
  - intros [= <-].
    change (credit row + table_credit credit (D.drop rest id) <= credit row + table_credit credit rest).
    pose proof (dropping_rows_never_adds_credit credit rest id). lia.
  - intro Found. specialize (IH Found).
    change (credit value + (credit row + table_credit credit (D.drop rest id)) <= credit row + table_credit credit rest).
    lia.
Qed.

Lemma replacing_known_episode_with_less_credit_decreases s id old new :
  D.episode_at s id = Some old -> episode_credit new < episode_credit old ->
  potential (D.set_episode s id new) < potential s.
Proof.
  intros At Less.
  change (length (D.instances s) + (episode_credit new + table_credit episode_credit (D.drop (D.episodes s) id)) <
    length (D.instances s) + table_credit episode_credit (D.episodes s)).
  pose proof (dropping_known_row_debits_credit episode_credit _ _ _ At) as Debit. lia.
Qed.

Lemma removing_known_instance_decreases s id row :
  D.get (D.instances s) id = Some row ->
  potential (D.with_instances s (D.drop (D.instances s) id)) < potential s.
Proof.
  intro At. unfold potential. cbn [D.with_instances D.instances D.episodes].
  pose proof (dropping_known_row_debits_credit (fun _ => 1) _ _ _ At) as Debit.
  now rewrite !table_credit_of_units in Debit; lia.
Qed.

Lemma removing_known_episode_and_resetting_owner_decreases s id episode owner row replacement :
  D.episode_at s id = Some episode -> D.get (D.instances s) owner = Some row ->
  potential (D.set_instance (D.with_episodes s (D.drop (D.episodes s) id)) owner replacement) < potential s.
Proof.
  intros At Owner. unfold potential, D.set_instance, D.put.
  cbn [D.with_episodes D.with_instances D.instances D.episodes length].
  pose proof (dropping_known_row_debits_credit (fun _ => 1) _ _ _ Owner) as OwnerDebit.
  rewrite !table_credit_of_units in OwnerDebit.
  pose proof (dropping_known_row_debits_credit episode_credit _ _ _ At) as EpisodeDebit.
  assert (Positive : 0 < episode_credit episode) by (unfold episode_credit; lia).
  lia.
Qed.

Section Cleanup.
  Context {Outcome : Type}.
  Context (startup_settled : D.State -> nat -> Prop).
  Context (cleanup_report : D.State -> nat -> nat -> option Outcome).

  Theorem accepted_retirement_action_strictly_decreases s generation episode command after :
    R.retirement_action startup_settled cleanup_report s generation episode command ->
    D.next s command = Some after -> potential after < potential s.
  Proof.
    intros Action Accepted. destruct Action.
    all: K.expose_direct_write s Accepted.
    - eapply removing_known_instance_decreases. eassumption.
    - eapply replacing_known_episode_with_less_credit_decreases; [eassumption|].
      apply andb_true_iff in Guard as [Pending _].
      unfold episode_credit. cbn [D.set_phase D.draining D.phase D.startup_pending D.journal D.claimed].
      change (D.draining (D.set_phase e (D.phase e) false)) with (D.draining e).
      rewrite Pending. unfold bit. lia.
    - eapply replacing_known_episode_with_less_credit_decreases; [eassumption|].
      unfold D.clean_ready in Guard. rewrite !andb_true_iff, !negb_true_iff in Guard.
      assert (Draining : D.draining e = true) by tauto.
      assert (Pending : D.startup_pending e = false) by tauto.
      unfold episode_credit. cbn [D.set_phase D.startup_pending D.journal D.claimed].
      change (D.draining (D.set_phase e D.Cleaning false)) with false. now rewrite Draining, Pending; cbn [bit]; lia.
    - eapply replacing_known_episode_with_less_credit_decreases; [eassumption|].
      rewrite !andb_true_iff in Guard. destruct Guard as [[_ Unclaimed] _].
      assert (Free : D.claimed e = None) by (unfold D.no_claim in Unclaimed; now destruct (D.claimed e)).
      unfold episode_credit. cbn [D.set_journal D.phase D.startup_pending D.journal D.claimed].
      match goal with |- context [D.draining (D.set_journal ?base ?items ?claim)] =>
        change (D.draining (D.set_journal base items claim)) with (D.draining base)
      end.
      rewrite Free. match goal with Journal : D.journal e = _ |- _ => rewrite Journal end.
      cbn [claim_credit length]. lia.
    - eapply replacing_known_episode_with_less_credit_decreases; [eassumption|].
      unfold episode_credit. cbn [D.set_journal D.phase D.startup_pending D.journal D.claimed].
      match goal with |- context [D.draining (D.set_journal ?base ?items ?claim)] =>
        change (D.draining (D.set_journal base items claim)) with (D.draining base)
      end.
      match goal with Claimed : D.claimed e = _ |- _ => rewrite Claimed end.
      cbn [claim_credit]. lia.
    - eapply removing_known_episode_and_resetting_owner_decreases; eassumption.
  Qed.

  Definition cleanup_transition after before :=
    exists generation episode command,
      R.retirement_action startup_settled cleanup_report before generation episode command /\
      D.next before command = Some after.

  Theorem cleanup_only_continuations_are_well_founded : well_founded cleanup_transition.
  Proof.
    apply (well_founded_lt_compat _ potential).
    intros before after (generation & episode & command & Action & Step).
    exact (accepted_retirement_action_strictly_decreases _ _ _ _ _ Action Step).
  Qed.
  Inductive cleanup_word : D.State -> list D.Command -> D.State -> Prop :=
  | cleanup_empty s : cleanup_word s [] s
  | cleanup_cons s generation episode command middle commands after :
      R.retirement_action startup_settled cleanup_report s generation episode command ->
      D.next s command = Some middle ->
      cleanup_word middle commands after ->
      cleanup_word s (command :: commands) after.

  Theorem finite_cleanup_word_is_accepted_and_within_credit s commands after :
    cleanup_word s commands after ->
    D.run_checked s commands = Some after /\ length commands + potential after <= potential s.
  Proof.
    induction 1 as [s|s generation episode command middle commands after Action Step Tail IH].
    - split; [reflexivity|cbn [length Nat.add]; lia].
    - destruct IH as [Suffix Spent]. split.
      + cbn [D.run_checked]. now rewrite Step.
      + pose proof (accepted_retirement_action_strictly_decreases _ _ _ _ _ Action Step).
        cbn [length]. lia.
  Qed.

  Corollary ready_swept_retirement_has_a_decreasing_actual_step word s :
    D.run_checked D.initial word = Some s ->
    R.S.no_stale s ->
    (forall generation episode, D.episode_at s generation = Some episode -> D.activating episode = false) ->
    D.active_batch (D.routing_state s) = None ->
    (exists generation episode, D.episode_at s generation = Some episode /\ R.F.retiring_phase episode = true) ->
    (forall generation episode, R.frontier s generation episode ->
      R.host_ready startup_settled cleanup_report s generation episode) ->
    exists generation episode command after,
      R.frontier s generation episode /\
      R.retirement_action startup_settled cleanup_report s generation episode command /\
      D.next s command = Some after /\ potential after < potential s.
  Proof.
    intros Run Quiet Outside Idle Nonempty Ready.
    destruct (R.swept_retirement_has_actual_next startup_settled cleanup_report _ _
      Run Quiet Outside Idle Nonempty Ready) as (generation & episode & command & after & Front & Action & Step).
    exists generation, episode, command, after. split; [exact Front|]. split; [exact Action|].
    split; [exact Step|exact (accepted_retirement_action_strictly_decreases _ _ _ _ _ Action Step)].
  Qed.
End Cleanup.

End RetirementPotential.
Print Assumptions RetirementPotential.accepted_retirement_action_strictly_decreases.
Print Assumptions RetirementPotential.cleanup_only_continuations_are_well_founded.
Print Assumptions RetirementPotential.finite_cleanup_word_is_accepted_and_within_credit.
Print Assumptions RetirementPotential.ready_swept_retirement_has_a_decreasing_actual_step.
