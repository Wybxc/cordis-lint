(** A live service can finish draining retirement while serving its current
    publication. This observation never executes a scheduling command. *)
From Stdlib Require Import List Bool.
Require RetirementScheduling ReactiveFinalQuiet.
Import ListNotations.

Module RetirementBarrier.
Import RetirementScheduling.RetirementScheduling.

(** The last good output may still serve calls. Every other draft must be
    finished and each open watch must have settled its current revision. *)
Definition live_watch_drained w :=
  X.M.current_watch_terminal w &&
  forallb (fun '(id, draft) => X.M.phase_is draft X.M.Finished ||
    (negb (X.M.closed w) && X.M.points_to w id && X.M.phase_is draft X.M.Shown)) (X.M.drafts w).

Definition ready s :=
  at_pump_boundary s && negb (D.nonempty (queued s)) &&
  ReactiveFinalQuiet.FinalQuiet.complete_base (P.direct (publication s)) &&
  forallb (fun '(_, watch) => live_watch_drained watch) (X.managed (P.timeline (publication s))).

Definition observe s := D.guarded (ready s) s.
Definition replay_one s := match observe s with Some _ => (true, s) | None => (false, s) end.

Lemma unlocked_pump_boundary s :
  at_pump_boundary s = true <-> X.frame (P.timeline (publication s)) = X.Idle /\
    D.active_batch (D.routing_state (P.direct (publication s))) = None.
Proof.
  unfold at_pump_boundary.
  destruct (X.frame (P.timeline (publication s))); destruct (D.active_batch (D.routing_state (P.direct (publication s))));
    intuition discriminate.
Qed.

Theorem live_watch_drained_exact w : live_watch_drained w = true <->
  X.M.current_watch_terminal w = true /\
  forall id draft, In (id, draft) (X.M.drafts w) ->
    X.M.phase draft = X.M.Finished \/
    (X.M.closed w = false /\ X.M.points_to w id = true /\ X.M.phase draft = X.M.Shown).
Proof.
  unfold live_watch_drained. rewrite andb_true_iff, forallb_forall.
  split; intros [Current Check]; split; [exact Current| |exact Current|].
  - intros id draft Here. specialize (Check (id, draft) Here).
    cbn [fst snd] in Check.
    rewrite orb_true_iff, !andb_true_iff, negb_true_iff, !X.M.phase_is_exact in Check. tauto.
  - intros [id draft] Here. specialize (Check id draft Here).
    rewrite orb_true_iff, !andb_true_iff, negb_true_iff, !X.M.phase_is_exact. tauto.
Qed.

Theorem ready_exact s : ready s = true <->
  X.frame (P.timeline (publication s)) = X.Idle /\
  D.active_batch (D.routing_state (P.direct (publication s))) = None /\
  queued s = [] /\ ReactiveFinalQuiet.FinalQuiet.complete_base (P.direct (publication s)) = true /\
  forall id watch, In (id, watch) (X.managed (P.timeline (publication s))) ->
    live_watch_drained watch = true.
Proof.
  unfold ready. rewrite !andb_true_iff, negb_true_iff, unlocked_pump_boundary, forallb_forall.
  assert (D.nonempty (queued s) = false <-> queued s = []) as Empty by
    (destruct (queued s); intuition discriminate).
  rewrite Empty.
  split.
  - intros ((((Idle & Routing) & Queue) & Direct) & Watches).
    repeat split; try assumption. intros id watch. apply (Watches (id, watch)).
  - intros (Idle & Routing & Queue & Direct & Watches).
    repeat split; try assumption. intros [id watch]. apply (Watches id watch).
Qed.

Theorem accepted_barrier_is_a_checked_stutter s after :
  observe s = Some after <-> after = s /\ ready s = true.
Proof.
  unfold observe. split.
  - intro Accepted. apply D.guarded_accept in Accepted as [Ready ->]. auto.
  - intros [-> Ready]. now unfold D.guarded; rewrite Ready.
Qed.

Inductive Event := Scheduled (command : Command) | Barrier.
Definition step s event := match event with Scheduled command => next s command | Barrier => observe s end.
Definition erase event rest := match event with Scheduled command => command :: rest | Barrier => rest end.

Theorem accepted_observations_erase_to_exact_schedule before events after :
  run step before events = Some after -> run next before (fold_right erase [] events) = Some after.
Proof.
  revert before. induction events as [|[command|] rest IH]; intros before Accepted;
    cbn [run step fold_right erase] in *; [exact Accepted| |].
  - destruct (next before command); cbn [D.then_check] in *; [now apply IH|discriminate].
  - destruct (observe before) as [same|] eqn:Seen; cbn [D.then_check] in Accepted;
      [|discriminate]. apply accepted_barrier_is_a_checked_stutter in Seen as [-> _].
    now apply IH.
Qed.
End RetirementBarrier.

Print Assumptions RetirementBarrier.live_watch_drained_exact.
Print Assumptions RetirementBarrier.ready_exact.
Print Assumptions RetirementBarrier.accepted_barrier_is_a_checked_stutter.
Print Assumptions RetirementBarrier.accepted_observations_erase_to_exact_schedule.
