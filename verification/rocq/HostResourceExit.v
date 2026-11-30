(** An optional check on successful release of a managed native resource.
    Numbers for native objects and event positions come from one host
    observation session. The host authenticates the lease-to-object link and
    the observed native exit. The check compares those observations and
    delegates the resource transition to the existing Joint checker. *)
From Stdlib Require Import List Bool PeanoNat.
Require JointLifecycle InvocationResourceTrace.

Module ExactResourceExit.
Module J := JointLifecycle.JointReplay.
Module R := InvocationResourceTrace.ScopedResourceTrace.
Module I := J.I.

Definition matching_exit owner ticket acquired_owner acquired_ticket
    acquired_resource exited_resource exit_at finish_at : bool :=
  (owner =? acquired_owner) && (ticket =? acquired_ticket) &&
  (acquired_resource =? exited_resource) && (exit_at <? finish_at).

Lemma matching_exit_spec owner ticket acquired_owner acquired_ticket
    acquired_resource exited_resource exit_at finish_at :
  matching_exit owner ticket acquired_owner acquired_ticket
    acquired_resource exited_resource exit_at finish_at = true <->
  owner = acquired_owner /\ ticket = acquired_ticket /\
  acquired_resource = exited_resource /\ exit_at < finish_at.
Proof.
  unfold matching_exit. rewrite !andb_true_iff, !Nat.eqb_eq, Nat.ltb_lt. tauto.
Qed.

Definition check_release s command owner ticket acquired_owner acquired_ticket
    acquired_resource exited_resource exit_at finish_at : bool :=
  matching_exit owner ticket acquired_owner acquired_ticket
    acquired_resource exited_resource exit_at finish_at &&
  match J.next s command with Some _ => true | None => false end.

Definition check_invocation_release s call ticket acquired_call acquired_ticket
    acquired_resource exited_resource exit_at finish_at : bool :=
  check_release s (J.Local call (I.FinishCleanup ticket false))
    call ticket acquired_call acquired_ticket acquired_resource exited_resource exit_at finish_at.

Definition check_startup_release s generation ticket acquired_generation acquired_ticket
    acquired_resource exited_resource exit_at finish_at : bool :=
  check_release s (J.StartupEvent generation ticket J.TicketReleased)
    generation ticket acquired_generation acquired_ticket acquired_resource exited_resource exit_at finish_at.

Lemma check_release_spec s command owner ticket acquired_owner acquired_ticket
    acquired_resource exited_resource exit_at finish_at :
  check_release s command owner ticket acquired_owner acquired_ticket
    acquired_resource exited_resource exit_at finish_at = true <->
  matching_exit owner ticket acquired_owner acquired_ticket
    acquired_resource exited_resource exit_at finish_at = true /\
  exists after, J.next s command = Some after.
Proof.
  unfold check_release. rewrite andb_true_iff.
  destruct (J.next s command) as [after|]; split.
  - intros [Match _]. split; [exact Match|now exists after].
  - intros [Match _]. auto.
  - intros [_ Impossible]. discriminate.
  - intros [_ [after Impossible]]. discriminate.
Qed.

(** This is conditional on authenticated host observations. In particular, a
    request to terminate, an error, or a launch notification cannot supply the
    observed-exit premise. The transition may also be checked without this
    sidecar for resources with a different release contract. *)
Theorem checked_invocation_release_observes_owned_exit
    (owns : nat -> nat -> nat -> Prop) (physical_exit : nat -> nat -> Prop)
    s call ticket acquired_call acquired_ticket acquired_resource exited_resource
    exit_at finish_at :
  owns acquired_call acquired_ticket acquired_resource ->
  physical_exit exited_resource exit_at ->
  check_invocation_release s call ticket acquired_call acquired_ticket
    acquired_resource exited_resource exit_at finish_at = true ->
  owns call ticket acquired_resource /\
  physical_exit acquired_resource exit_at /\ exit_at < finish_at /\
  exists after,
    J.next s (J.Local call (I.FinishCleanup ticket false)) = Some after /\
    forall view status, R.scope_at (J.lifecycle s) call = Some (view, status) ->
      exists released, R.scope_at (J.lifecycle after) call = Some (view, released) /\
        nth_error (I.resources released) ticket = Some I.Released.
Proof.
  intros Owned Exited Checked.
  apply check_release_spec in Checked as (Match & after & Step).
  apply matching_exit_spec in Match as (SameCall & SameTicket & SameResource & Before).
  subst acquired_call acquired_ticket exited_resource.
  repeat split; try assumption. exists after. split; [exact Step|].
  intros view status Scope.
  destruct (R.accepted_selected_local_receipt _ _ _ _ _ _ Scope Step)
    as (released & Located & _ & Reported).
  exists released. split; [exact Located|].
  inversion Reported; subst; eapply I.replace_at_same; eassumption.
Qed.

Theorem checked_startup_release_uses_exact_undo_claim
    s generation ticket acquired_generation acquired_ticket acquired_resource exited_resource
    exit_at finish_at :
  check_startup_release s generation ticket acquired_generation acquired_ticket
    acquired_resource exited_resource exit_at finish_at = true ->
  generation = acquired_generation /\ ticket = acquired_ticket /\
  acquired_resource = exited_resource /\ exit_at < finish_at /\
  exists after episode token,
    J.next s (J.StartupEvent generation ticket J.TicketReleased) = Some after /\
    J.D.episode_at (J.direct s) generation = Some episode /\
    J.D.phase episode = J.D.Cleaning /\
    J.ticket_token s generation ticket = Some token /\ J.D.claimed episode = Some token.
Proof.
  intros Checked.
  apply check_release_spec in Checked as (Match & after & Step).
  apply matching_exit_spec in Match as (SameGeneration & SameTicket & SameResource & Before).
  repeat split; try assumption.
  destruct (J.ticket_cleanup_uses_exact_claimed_undo_token
    _ _ _ _ _ (or_intror (or_introl eq_refl)) Step)
    as (episode & token & Episode & Cleaning & Token & Claimed).
  exists after, episode, token. auto.
Qed.

End ExactResourceExit.

Print Assumptions ExactResourceExit.checked_invocation_release_observes_owned_exit.
Print Assumptions ExactResourceExit.checked_startup_release_uses_exact_undo_claim.
