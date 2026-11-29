(** Enumerate actual direct retirement offers from finite tables and
    reports indexed by the generation and its exact claimed token.
    Enumeration is separate from scheduler choice and host settlement. *)
From Stdlib Require Import List Bool PeanoNat.
Require DirectLifecycle DirectRetirementFrontier SweptRetirementProgress SweptRetirementDrain.
Import ListNotations.

Module PhysicalOffers.
Module D := DirectLifecycle.DirectReplay.
Module R := SweptRetirementProgress.RetirementProgress.
Module F := DirectRetirementFrontier.RetirementFrontier.
Module Sweep := SweptRetirementDrain.SweptDrain.

Record Reports (Outcome : Type) := reports {
  startup_report : nat -> bool;
  cleanup_report : nat -> nat -> option Outcome
}.
Arguments startup_report {Outcome} _ _.
Arguments cleanup_report {Outcome} _ _ _.

Definition seen_startup {Outcome} (observed : Reports Outcome) (_ : D.State) generation :=
  startup_report observed generation = true.
Definition seen_cleanup {Outcome} (observed : Reports Outcome) (_ : D.State) generation token :=
  cleanup_report observed generation token.

Definition dormant row :=
  match D.current_generation row with None => true | Some _ => false end.
Lemma dormant_exact row : dormant row = true <-> D.current_generation row = None.
Proof. unfold dormant. now destruct (D.current_generation row). Qed.

Definition frontierb s g episode :=
  F.retiring_phase episode &&
  negb (D.dependent_held s g) &&
  forallb (fun row => dormant (snd row)) (D.child_instances s g).

Lemma frontierb_exact s g episode :
  D.episode_at s g = Some episode ->
  frontierb s g episode = true <-> R.frontier s g episode.
Proof.
  intro At. unfold frontierb, R.frontier.
  rewrite !andb_true_iff, negb_true_iff, forallb_forall.
  split.
  - intros [[Retiring Held] Children]. repeat split; try assumption.
    intros id child Member. apply dormant_exact. exact (Children (id, child) Member).
  - intros (_ & Retiring & Held & Children). repeat split; try assumption.
    intros [id child] Member. apply dormant_exact. exact (Children id child Member).
Qed.

Definition child_candidates s g :=
  map (fun row => D.Remove (fst row))
    (filter (fun row => negb (D.is_wanted (snd row)) && dormant (snd row))
      (D.child_instances s g)).

Definition startup_candidates {Outcome} (observed : Reports Outcome) g episode :=
  if D.draining episode && D.startup_pending episode && startup_report observed g
  then [D.StartupDone g] else [].

Definition claim_candidates g episode :=
  match D.journal episode with (token, _) :: _ => [D.Claim g token] | [] => [] end.

Definition undo_candidates {Outcome} (observed : Reports Outcome) g episode :=
  match D.claimed episode with
  | Some token =>
      match cleanup_report observed g token with Some _ => [D.Undo g token] | None => [] end
  | None => []
  end.

Definition raw_candidates {Outcome} (observed : Reports Outcome) s g episode :=
  child_candidates s g ++ startup_candidates observed g episode ++
  [D.Clean g] ++ undo_candidates observed g episode ++ claim_candidates g episode ++ [D.Finish g].

Lemma raw_candidates_exact {Outcome} (observed : Reports Outcome) s g episode command :
  In command (raw_candidates observed s g episode) <->
  R.retirement_action (seen_startup observed) (seen_cleanup observed) s g episode command.
Proof.
  unfold raw_candidates. repeat rewrite in_app_iff.
  split.
  - intros [Child|[Startup|[Clean|[Undo|[Claim|Finish]]]]].
    + unfold child_candidates in Child. apply in_map_iff in Child as ([id row] & <- & Recorded).
      apply filter_In in Recorded as (At & Guards). cbn [fst snd] in *.
      apply andb_true_iff in Guards as [Unwanted Dormant].
      apply negb_true_iff in Unwanted. apply dormant_exact in Dormant.
      eapply R.remove_child; eassumption.
    + unfold startup_candidates in Startup.
      destruct (D.draining episode && D.startup_pending episode && startup_report observed g)
        eqn:Guards; [|contradiction].
      destruct Startup as [<-|Impossible]; [|contradiction].
      repeat rewrite andb_true_iff in Guards. destruct Guards as [[Phase Pending] Ready].
      unfold D.draining in Phase.
      assert (Draining : D.phase episode = D.Draining) by (destruct (D.phase episode); congruence).
      now apply R.finish_startup.
    + destruct Clean as [<-|Impossible]; [constructor|contradiction].
    + unfold undo_candidates in Undo.
      destruct (D.claimed episode) as [token|] eqn:Claimed; [|contradiction].
      destruct (cleanup_report observed g token) as [outcome|] eqn:Seen; [|contradiction].
      destruct Undo as [<-|Impossible]; [|contradiction]. eapply R.record_undo; eassumption.
    + unfold claim_candidates in Claim.
      destruct (D.journal episode) as [|[token owned] rest] eqn:Journal; [contradiction|].
      destruct Claim as [<-|Impossible]; [|contradiction]. eapply R.claim_head; eassumption.
    + destruct Finish as [<-|Impossible]; [constructor|contradiction].
  - intro Action. destruct Action as [id child Child Unwanted Dormant |
      Phase Pending Seen | | token owned rest At | token outcome Claimed Seen | ].
    + left. unfold child_candidates. apply in_map_iff. exists (id, child).
      split; [reflexivity|]. apply filter_In. split; [exact Child|].
      cbn [snd]. rewrite Unwanted. now apply dormant_exact.
    + right. left. unfold startup_candidates, D.draining.
      unfold seen_startup in Seen. rewrite Phase, Pending, Seen. now left.
    + right. right. left. now left.
    + right. right. right. right. left. unfold claim_candidates. rewrite At. now left.
    + right. right. right. left. unfold undo_candidates, seen_cleanup in *.
      rewrite Claimed, Seen. now left.
    + right. right. right. right. right. now left.
Qed.

Definition admits s command :=
  match D.next s command with Some _ => true | None => false end.

Definition episode_offers {Outcome} (observed : Reports Outcome) s g :=
  match D.episode_at s g with
  | Some episode =>
      if frontierb s g episode && negb (D.invocation_held s g)
      then filter (admits s) (raw_candidates observed s g episode)
      else []
  | None => []
  end.

Definition offers {Outcome} (observed : Reports Outcome) s :=
  flat_map (fun row => episode_offers observed s (fst row)) (D.episodes s).

Definition is_offer {Outcome} (observed : Reports Outcome) s g command :=
  exists episode after, R.frontier s g episode /\ D.invocation_held s g = false /\
    R.retirement_action (seen_startup observed) (seen_cleanup observed) s g episode command /\
    D.next s command = Some after.

Theorem episode_offers_exact {Outcome} (observed : Reports Outcome) s g command :
  In command (episode_offers observed s g) <-> is_offer observed s g command.
Proof.
  unfold episode_offers, is_offer.
  split.
  - destruct (D.episode_at s g) as [episode|] eqn:At; [|contradiction].
    destruct (frontierb s g episode && negb (D.invocation_held s g)) eqn:Guards; [|contradiction].
    apply andb_true_iff in Guards as [Front Unheld]. apply negb_true_iff in Unheld.
    intros Member. apply filter_In in Member as [Possible Accepted].
    apply (raw_candidates_exact _ _ _ _ _) in Possible.
    apply (frontierb_exact _ _ _ At) in Front.
    unfold admits in Accepted. destruct (D.next s command) as [after|] eqn:Next; [|discriminate].
    exists episode, after. exact (conj Front (conj Unheld (conj Possible eq_refl))).
  - intros (episode & after & Frontier & Unheld & Authorized & Accepted).
    pose proof (proj1 Frontier) as At. rewrite At, Unheld.
    apply (frontierb_exact _ _ _ At) in Frontier. rewrite Frontier.
    apply filter_In. split.
    + now apply raw_candidates_exact.
    + unfold admits. now rewrite Accepted.
Qed.

Theorem offers_exact {Outcome} (observed : Reports Outcome) s command :
  In command (offers observed s) <-> exists g, is_offer observed s g command.
Proof.
  unfold offers. rewrite in_flat_map. split.
  - intros ([g episode] & _ & Found). exists g. now apply episode_offers_exact.
  - intros (g & Offered).
    destruct Offered as (episode & after & Frontier & Unheld & Authorized & Accepted).
    exists (g, episode). split.
    + apply D.get_recorded. exact (proj1 Frontier).
    + apply episode_offers_exact. exists episode, after.
      exact (conj Frontier (conj Unheld (conj Authorized Accepted))).
Qed.

Inductive Wait :=
| InvocationHeld (generation : nat)
| StartupUnreported (generation : nat)
| StartupNotTerminal (generation : nat)
| UndoUnreported (generation token : nat).

Definition local_wait {Outcome} (observed : Reports Outcome) s g episode :=
  if D.invocation_held s g then Some (InvocationHeld g)
  else if D.startup_pending episode && negb (startup_report observed g) then Some (StartupUnreported g)
  else if D.startup_pending episode && negb (D.can_finish_startup s episode)
       then Some (StartupNotTerminal g)
  else match D.claimed episode with
       | None => None
       | Some token =>
           match cleanup_report observed g token with
           | None => Some (UndoUnreported g token)
           | Some _ => None
           end
       end.

Theorem local_wait_none_exact {Outcome} (observed : Reports Outcome) s g episode :
  local_wait observed s g episode = None <->
  R.host_ready (seen_startup observed) (seen_cleanup observed) s g episode.
Proof.
  unfold local_wait.
  destruct (D.invocation_held s g) eqn:Held.
  { split; [discriminate|intro Ready; destruct Ready as [NoHolds _ _]; congruence]. }
  assert (Pending :
    (D.startup_pending episode = true ->
      seen_startup observed s g /\ D.can_finish_startup s episode = true) <->
    ((D.startup_pending episode && negb (startup_report observed g)) = false /\
      (D.startup_pending episode && negb (D.can_finish_startup s episode)) = false)).
  { unfold seen_startup. destruct (D.startup_pending episode), (startup_report observed g),
      (D.can_finish_startup s episode); cbn; intuition discriminate. }
  destruct (D.startup_pending episode && negb (startup_report observed g)) eqn:Startup.
  { split; [discriminate|].
    intros [_ Settled _]. apply Pending in Settled as [Contradiction _]. discriminate. }
  destruct (D.startup_pending episode && negb (D.can_finish_startup s episode)) eqn:Terminal.
  { split; [discriminate|].
    intros [_ Settled _]. apply Pending in Settled as [_ Contradiction]. discriminate. }
  destruct (D.claimed episode) as [token|] eqn:Claimed.
  - destruct (cleanup_report observed g token) as [outcome|] eqn:Report.
    + split; [|reflexivity]. intros _. constructor; [exact Held|now apply Pending|].
      intros other Account. rewrite Claimed in Account. injection Account as Equal. subst other. now exists outcome.
    + split; [discriminate|]. intros [_ _ Undo].
      destruct (Undo token Claimed) as (outcome & Seen). unfold seen_cleanup in Seen. congruence.
  - split; [|reflexivity]. intros _. constructor; [exact Held|now apply Pending|].
    intros token At. congruence.
Qed.

Theorem reported_wait_identifies_exact_blocker
    {Outcome} (observed : Reports Outcome) s g episode waiting :
  local_wait observed s g episode = Some waiting ->
  match waiting with
  | InvocationHeld owner => owner = g /\ D.invocation_held s g = true
  | StartupUnreported owner =>
      owner = g /\ D.startup_pending episode = true /\ startup_report observed g = false
  | StartupNotTerminal owner =>
      owner = g /\ D.startup_pending episode = true /\ D.can_finish_startup s episode = false
  | UndoUnreported owner token =>
      owner = g /\ D.claimed episode = Some token /\ cleanup_report observed g token = None
  end.
Proof.
  unfold local_wait.
  destruct (D.invocation_held s g) eqn:Held.
  { intros [= <-]; now split. }
  destruct (D.startup_pending episode && negb (startup_report observed g)) eqn:Startup.
  { intros [= <-]. apply andb_true_iff in Startup as [Pending Report].
    apply negb_true_iff in Report. now repeat split. }
  destruct (D.startup_pending episode && negb (D.can_finish_startup s episode)) eqn:Worker.
  { intros [= <-]. apply andb_true_iff in Worker as [Pending Terminal].
    apply negb_true_iff in Terminal. now repeat split. }
  destruct (D.claimed episode) as [token|] eqn:Claimed; [|discriminate].
  destruct (cleanup_report observed g token) eqn:Report; [discriminate|].
  intros [= <-]. now repeat split.
Qed.

Theorem swept_nonempty_retirement_has_offer_or_local_wait
    {Outcome} (observed : Reports Outcome) word s :
  D.run_checked D.initial word = Some s ->
  Sweep.boundary s -> Sweep.has_retiring_episode s ->
  (exists command, In command (offers observed s)) \/
  exists g episode waiting,
    R.frontier s g episode /\ local_wait observed s g episode = Some waiting.
Proof.
  intros Run (NoStale & NoActivation & Routing) Pending.
  destruct (R.swept_prefix_has_structural_retirement_frontier _ _ Run NoStale NoActivation Pending)
    as (g & episode & Frontier).
  destruct (local_wait observed s g episode) as [waiting|] eqn:WaitAt.
  - right. now exists g, episode, waiting.
  - apply local_wait_none_exact in WaitAt.
    destruct (R.ready_structural_frontier_has_actual_next _ _ _ _ _ _ Run Routing Frontier WaitAt)
      as (command & after & Action & Accepted).
    left. exists command. apply offers_exact. exists g, episode, after.
    destruct WaitAt as [NoHolds _ _]. exact (conj Frontier (conj NoHolds (conj Action Accepted))).
Qed.
Module ClaimWitness.
Definition before_claim :=
  [D.Declare 1 (D.declaration 1 [] [] []);
   D.Root 2 1 0; D.Begin 2 5 [];
   D.Effect 5; D.Own 5 9 (D.owned D.Synchronous None None None); D.EffectEnd 5 true;
   D.Publish 5; D.Request 2 D.Dispose; D.Close 5 [5]; D.Clean 5].

Definition seen_at generation token : Reports unit :=
  reports unit (fun _ => false)
    (fun g t => if Nat.eqb generation g && Nat.eqb token t then Some tt else None).

Example real_claim_waits_for_exact_cleanup_report :
  match D.run_checked D.initial before_claim with
  | None => False
  | Some claimable =>
      offers (seen_at 5 9) claimable = [D.Claim 5 9] /\
      match D.next claimable (D.Claim 5 9) with
      | None => False
      | Some claimed =>
          offers (seen_at 6 9) claimed = [] /\
          offers (seen_at 5 8) claimed = [] /\
          offers (seen_at 5 9) claimed = [D.Undo 5 9] /\
          match D.next claimed (D.Undo 5 9) with
          | None => False
          | Some undone => offers (seen_at 5 9) undone = [D.Finish 5]
          end
      end
  end.
Proof. vm_compute. auto. Qed.
End ClaimWitness.

End PhysicalOffers.

Print Assumptions PhysicalOffers.frontierb_exact.
Print Assumptions PhysicalOffers.raw_candidates_exact.
Print Assumptions PhysicalOffers.episode_offers_exact.
Print Assumptions PhysicalOffers.offers_exact.
Print Assumptions PhysicalOffers.local_wait_none_exact.
Print Assumptions PhysicalOffers.swept_nonempty_retirement_has_offer_or_local_wait.
Print Assumptions PhysicalOffers.reported_wait_identifies_exact_blocker.
Print Assumptions PhysicalOffers.ClaimWitness.real_claim_waits_for_exact_cleanup_report.
