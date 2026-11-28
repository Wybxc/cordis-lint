(** Full completion for direct lifecycle replay. Waiting for a required
    provider and suppressing a retry under the same saved failure view are
    stable endpoints. Checking completion does not schedule new work. *)
From Stdlib Require Import List Bool PeanoNat.
Require DirectLifecycle.
Import ListNotations.

Module FinalQuiet.
Module D := DirectLifecycle.DirectReplay.

Definition dormant (s : D.State) x :=
  match D.compute_view s x with
  | None => true
  | Some expected => negb (D.new_attempt x expected)
  end.

Definition instance_active (s : D.State) id generation :=
  match D.episode_at s generation with
  | Some episode =>
      Nat.eqb (D.owner_instance episode) id && D.active episode && D.current s episode &&
      D.fault_free s episode && negb (D.startup_pending episode)
  | None => false
  end.

Definition instance_quiet (s : D.State) '(id, x) :=
  D.is_wanted x &&
  match D.definition_of s x with
  | None => false
  | Some _ =>
      match D.current_generation x with
      | Some g => instance_active s id g
      | None => dormant s x
      end
  end.

Definition episode_linked (s : D.State) '(g, e) :=
  match D.instance_of s e with
  | Some x =>
      match D.current_generation x with
      | Some current => Nat.eqb g current && D.active e && D.current s e &&
        D.fault_free s e && negb (D.startup_pending e)
      | None => false
      end
  | None => false
  end.

Definition complete_base (s : D.State) :=
  forallb (instance_quiet s) (D.instances s) &&
  forallb (episode_linked s) (D.episodes s).

Theorem wanted_inactive_is_dormant_iff_missing_or_same_saved_failure s x :
  D.is_wanted x = true -> D.current_generation x = None ->
  dormant s x = true <->
  D.compute_view s x = None \/
  exists expected failed, D.compute_view s x = Some expected /\
    D.failed_view x = Some failed /\ D.eq_view failed expected = true.
Proof.
  intros Wanted Inactive. unfold dormant.
  destruct (D.compute_view s x) as [expected|] eqn:View; [|firstorder discriminate].
  unfold D.new_attempt. rewrite Wanted, Inactive. cbn [andb].
  destruct (D.failed_view x) as [failed|] eqn:Failure; [|firstorder discriminate].
  rewrite negb_involutive. split.
  - intro Saved. right. exists expected, failed. auto.
  - intros [NoneView|(v & f & E1 & E2 & Saved)]; [discriminate|].
    injection E1 as <-. injection E2 as <-. exact Saved.
Qed.

Theorem quiet_dormant_instance_cannot_take_direct_begin_or_remove s id x generation captured :
  D.get (D.instances s) id = Some x -> D.current_generation x = None ->
  instance_quiet s (id, x) = true ->
  D.next s (D.Begin id generation captured) = None /\ D.next s (D.Remove id) = None.
Proof.
  intros Located Inactive Quiet; unfold instance_quiet in Quiet.
  apply andb_true_iff in Quiet as [Wanted Quiet].
  destruct (D.definition_of s x) as [row|] eqn:Row; [|discriminate].
  rewrite Inactive in Quiet.
  cbn [D.next]. destruct (D.active_batch (D.routing_state s)); [auto|].
  cbn [D.ordinary_next]. unfold D.begin_generation, D.remove. rewrite Located.
  cbn [D.then_check]. rewrite Row. cbn [D.then_check].
  split.
  - unfold dormant in Quiet. destruct (D.compute_view s x) as [expected|]; [|reflexivity].
    apply negb_true_iff in Quiet. cbn [D.then_check]. unfold D.guarded. now rewrite Quiet, andb_false_r.
  - unfold D.guarded. now rewrite Wanted.
Qed.

Theorem final_direct_rejects_any_unsettled_episode s generation episode :
  complete_base s = true -> D.episode_at s generation = Some episode ->
  D.phase episode = D.Active /\ D.current s episode = true /\ D.startup_pending episode = false.
Proof.
  intros Quiet At. unfold complete_base in Quiet. apply andb_true_iff in Quiet as [_ Episodes].
  apply D.get_recorded in At. rewrite forallb_forall in Episodes.
  specialize (Episodes _ At). unfold episode_linked in Episodes; cbn [fst snd] in Episodes.
  destruct (D.instance_of s episode) as [x|]; [|discriminate].
  destruct (D.current_generation x) as [g|]; [|discriminate].
  rewrite !andb_true_iff in Episodes. destruct Episodes as [[[[_ Active] Current] _] Pending].
  apply negb_true_iff in Pending. unfold D.active in Active.
  destruct (D.phase episode); try discriminate; auto.
Qed.

Theorem final_direct_instance_is_quiet s id x :
  complete_base s = true -> D.get (D.instances s) id = Some x ->
  instance_quiet s (id, x) = true.
Proof.
  intros Quiet At. unfold complete_base in Quiet. apply andb_true_iff in Quiet as [Instances _].
  apply D.get_recorded in At. rewrite forallb_forall in Instances. now apply Instances.
Qed.

End FinalQuiet.

Print Assumptions FinalQuiet.wanted_inactive_is_dormant_iff_missing_or_same_saved_failure.
Print Assumptions FinalQuiet.quiet_dormant_instance_cannot_take_direct_begin_or_remove.
Print Assumptions FinalQuiet.final_direct_rejects_any_unsettled_episode.
Print Assumptions FinalQuiet.final_direct_instance_is_quiet.
