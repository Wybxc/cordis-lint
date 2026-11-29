(** Projection of a joined receipt word onto one already admitted invocation.
    Invocation identity is physical: different calls may reuse local ticket
    numbers, but neither reservation nor cleanup is shared across them. *)
From Stdlib Require Import List Bool PeanoNat Lia.
Require JointLifecycle.
Import ListNotations.

Module ScopedResourceTrace.
Module J := JointLifecycle.JointReplay.
Module D := J.D.
Module I := J.I.
Module C := J.C.

Definition scope_at (s : J.State) call := I.invocations (C.model (J.invocation s)) call.
Definition change (view : I.Snapshot) before event after :=
  match event with
  | Some action => I.live before /\ I.local_step view before action after
  | None => after = before
  end.

Definition on_call selected actor action : option I.LocalAction :=
  if Nat.eqb selected actor then Some action else None.

Lemma checked_generation_keeps_scopes resolve ready s action after :
  (exists g, action = I.PublishGeneration g \/ action = I.CloseGeneration g \/
    action = I.DisposeGeneration g) ->
  C.next resolve ready s action = Some after ->
  I.invocations (C.model after) = I.invocations (C.model s).
Proof.
  intros (g & [-> | [-> | ->]]) Step;
    cbn [C.next] in Step; apply C.when_spec in Step as [_ ->]; reflexivity.
Qed.

Lemma checked_admission_keeps_prior_scope resolve ready s candidate request after call view status :
  I.invocations (C.model s) call = Some (view, status) ->
  C.next resolve ready s (I.Admit candidate request) = Some after ->
  I.invocations (C.model after) call = Some (view, status).
Proof.
  intros At Step. cbn [C.next] in Step.
  destruct (I.invocations (C.model s) candidate) as [[captured current]|] eqn:Fresh;
    [discriminate|].
  destruct (resolve (C.model s) request); [|discriminate].
  apply C.when_spec in Step as [_ ->].
  cbn [C.model]. rewrite J.fork_lookup_other by congruence. exact At.
Qed.

Lemma checked_local_projects resolve ready s actor action after call view status :
  I.invocations (C.model s) call = Some (view, status) ->
  C.next resolve ready s (I.Perform actor action) = Some after ->
  exists current, I.invocations (C.model after) call = Some (view, current) /\
    change view status (on_call call actor action) current.
Proof.
  intros At Step. cbn [C.next] in Step.
  destruct (I.invocations (C.model s) actor) as [[captured before]|] eqn:Actor;
    try discriminate.
  destruct (C.liveb before) eqn:Live; [|discriminate].
  destruct (C.local_next captured before action) as [updated|] eqn:Local; [|discriminate].
  cbn [option_map] in Step. injection Step as <-.
  cbn [C.model]. unfold on_call. destruct (call =? actor) eqn:Same.
  - apply Nat.eqb_eq in Same as ->. rewrite At in Actor. injection Actor as <- <-.
    exists updated. split; [apply J.fork_lookup_same|].
    split; [now apply C.liveb_spec|now apply C.local_next_sound in Local].
  - apply Nat.eqb_neq in Same. exists status.
    rewrite J.fork_lookup_other by exact Same. split; [exact At|reflexivity].
Qed.

Lemma accepted_local_projects s actor action after call view status :
  scope_at s call = Some (view, status) ->
  J.local_next s actor action = Some after ->
  exists current, scope_at after call = Some (view, current) /\
    change view status (on_call call actor action) current.
Proof.
  intros At. unfold J.local_next.
  destruct (D.active_batch (D.routing_state (J.base s))); [discriminate|].
  destruct (D.has (D.calls (J.base s)) actor); [|discriminate].
  destruct (J.local_authority s actor action); [|discriminate].
  destruct (J.advance_work (J.linkage s) actor action); [|discriminate].
  cbn [D.then_check].
  destruct (J.checked (J.base s) (J.invocation s) (I.Perform actor action))
    as [checked|] eqn:Local; [|discriminate].
  cbn [D.then_check]. intros [= <-]. unfold scope_at in *. cbn [J.invocation].
  exact (checked_local_projects J.no_dispatch (J.base_readyb (J.base s)) _ _ _ _ _ _ _ At Local).
Qed.

Lemma checked_close_batch_keeps_scopes d generations before after :
  J.close_published d generations before = Some after ->
  I.invocations (C.model after) = I.invocations (C.model before).
Proof.
  revert before. induction generations as [|g rest IH]; intros before Step;
    cbn [J.close_published] in Step.
  - now injection Step as <-.
  - destruct (D.active_id d g).
    + destruct (J.checked d before (I.CloseGeneration g)) as [closing|] eqn:Close;
        [|discriminate].
      cbn [D.then_check] in Step. rewrite (IH _ Step).
      eapply (checked_generation_keeps_scopes J.no_dispatch (J.base_readyb d));
        [exists g; now right; left|exact Close].
    + destruct (J.phase_is before g I.Unpublished); [apply IH, Step|discriminate].
Qed.

Lemma checked_finish_keeps_scopes d g before after :
  J.finish_published d g before = Some after ->
  I.invocations (C.model after) = I.invocations (C.model before).
Proof.
  unfold J.finish_published. destruct (I.generation_phase (C.model before) g);
    intros Step; try discriminate.
  - now injection Step as <-.
  - eapply (checked_generation_keeps_scopes J.no_dispatch (J.base_readyb d));
      [exists g; now right; right|exact Step].
Qed.

Lemma checked_routed_admission_keeps_prior_scope s d req candidate after call view status :
  scope_at s call = Some (view, status) ->
  J.admit s d req candidate = Some after ->
  scope_at after call = Some (view, status).
Proof.
  intros At. unfold J.admit.
  destruct (D.get (D.calls d) candidate); [|discriminate].
  cbn [D.then_check]. destruct (J.snapshot s c); [|discriminate].
  cbn [D.then_check].
  destruct (C.next _ _ _ (I.Admit candidate req)) as [i|] eqn:Admit; [|discriminate].
  cbn [D.then_check]. intros [= <-]. unfold scope_at in *. cbn [J.invocation].
  eapply checked_admission_keeps_prior_scope; eassumption.
Qed.

Lemma checked_provider_admission_keeps_prior_scope s d requester ticket candidate name provider
    after call view status :
  scope_at s call = Some (view, status) ->
  J.admit_provider s d requester ticket candidate name provider = Some after ->
  scope_at after call = Some (view, status).
Proof.
  intros At. unfold J.admit_provider.
  destruct (J.authorize_provider_work s requester ticket candidate name provider); [|discriminate].
  cbn [D.then_check]. destruct (D.get (D.calls d) candidate); [|discriminate].
  cbn [D.then_check]. destruct (J.snapshot s c); [|discriminate].
  cbn [D.then_check].
  destruct (C.next _ _ _ (I.Admit candidate candidate)) as [i|] eqn:Admit; [|discriminate].
  cbn [D.then_check]. intros [= <-]. unfold scope_at in *. cbn [J.invocation].
  eapply checked_admission_keeps_prior_scope; eassumption.
Qed.

Lemma checked_fork_projects s parent ticket child after call view status :
  scope_at s call = Some (view, status) ->
  J.next_lifecycle s (J.Lifecycle (D.LocalScope parent ticket child)) = Some after ->
  exists current, scope_at after call = Some (view, current) /\
    change view status (on_call call parent (I.StartTracked ticket)) current.
Proof.
  intros At Step.
  apply J.accepted_local_scope_projects_atomic_fork in Step as (_ & _ & Fork & _).
  apply J.fork_invocation_witness in Fork as (captured & prior & started & Parent & Fresh & Tracked & Fork).
  unfold scope_at in *. rewrite Fork. cbn [C.model].
  rewrite J.fork_lookup_other by congruence.
  unfold on_call. destruct (call =? parent) eqn:Same.
  - apply Nat.eqb_eq in Same as ->. rewrite At in Parent. injection Parent as <- <-.
    exists started. split; [apply J.fork_lookup_same|].
    pose proof (J.start_scope_work_retains_parent _ _ _ _ Tracked) as (_ & Live & _).
    now split.
  - apply Nat.eqb_neq in Same. rewrite J.fork_lookup_other by exact Same.
    exists status. split; [exact At|reflexivity].
Qed.

Definition selected_lifecycle call action :=
  match action with
  | D.LocalScope parent work _ => on_call call parent (I.StartTracked work)
  | _ => None
  end.

Lemma plain_lifecycle_projects s command after call view status :
  scope_at s call = Some (view, status) ->
  J.lifecycle_next s command = Some after ->
  exists current, scope_at after call = Some (view, current) /\
    change view status (selected_lifecycle call command) current.
Proof.
  intros At Step. destruct command.
  all: try solve [eapply checked_fork_projects; [exact At|exact Step]].
  all: cbn [J.lifecycle_next selected_lifecycle] in Step |- *; try discriminate.
  all: match type of Step with
  | context [D.next ?base ?event] =>
    destruct (D.next base event) as [base_after|]; [cbn [D.then_check] in Step|discriminate]
  end.
  all: try solve [injection Step as <-; exists status; split; [exact At|reflexivity]].
  all: try solve [apply D.guarded_accept in Step as [_ ->];
    exists status; split; [exact At|reflexivity]].
  all: try solve [exists status; split; [eapply checked_provider_admission_keeps_prior_scope;
    eassumption|reflexivity]].
  all: try solve [exists status; split; [eapply checked_routed_admission_keeps_prior_scope;
    eassumption|reflexivity]].
  - match type of Step with context [J.checked ?base ?inv ?action] =>
      destruct (J.checked base inv action) eqn:Published; [|discriminate]
    end.
    cbn [D.then_check] in Step. injection Step as <-.
    exists status. split; [|reflexivity]. unfold scope_at in *. cbn [J.with_invocation J.invocation].
    erewrite (checked_generation_keeps_scopes J.no_dispatch (J.base_readyb (J.base s)));
      [exact At|eexists; now left|exact Published].
  - match type of Step with context [J.close_published ?base ?generations ?inv] =>
      destruct (J.close_published base generations inv)
        eqn:Closed; [|discriminate]
    end.
    cbn [D.then_check] in Step. injection Step as <-.
    exists status. split; [|reflexivity]. unfold scope_at in *. cbn [J.with_invocation J.invocation].
    erewrite checked_close_batch_keeps_scopes; eassumption.
  - match type of Step with context [J.finish_published ?base ?generation ?inv] =>
      destruct (J.finish_published base generation inv)
        eqn:Finished; [|discriminate]
    end.
    cbn [D.then_check] in Step. injection Step as <-.
    exists status. split; [|reflexivity]. unfold scope_at in *. cbn [J.with_invocation J.invocation].
    erewrite checked_finish_keeps_scopes; eassumption.
Qed.

Definition select_action call command : option I.LocalAction :=
  match command with
  | J.Lifecycle event => selected_lifecycle call event
  | J.Local actor event => on_call call actor event
  | J.ProjectedStartCall actor service provider ticket _ _ =>
      on_call call actor (I.StartCall service provider ticket)
  | J.OrderedNext _ _ actor ticket => on_call call actor (I.StartTracked ticket)
  | _ => None
  end.

Lemma accepted_joined_step_projects_selected_scope s command after call view status :
  scope_at (J.lifecycle s) call = Some (view, status) ->
  J.next s command = Some after ->
  exists current, scope_at (J.lifecycle after) call = Some (view, current) /\
    change view status (select_action call command) current.
Proof.
  intros At Accepted. apply J.accepted_ordered_projection in Accepted as [Step _].
  destruct command; cbn [J.lifecycle_projection J.plain_command J.next_lifecycle select_action] in *.
  all: try solve [eapply accepted_local_projects; eassumption].
  all: try solve [eapply plain_lifecycle_projects; eassumption].
  all: try solve [injection Step as <-; exists status; split; [exact At|reflexivity]].
  all: try solve [unfold J.outside_admission_batch in Step;
    destruct (D.active_batch (D.routing_state (J.direct s))); [discriminate|];
    injection Step as <-; exists status; split; [exact At|reflexivity]].
  all: try solve [unfold J.declare in Step;
    destruct (D.next _ (D.Declare _ _)); cbn [D.then_check] in Step; [|discriminate];
    apply D.guarded_accept in Step as [_ ->];
    exists status; split; [exact At|reflexivity]].
  all: try solve [unfold J.start_route in Step;
    destruct (D.next _ (D.Route _ _ _ _ _ _)); cbn [D.then_check] in Step; [|discriminate];
    destruct (J.bind_route _ _ _ _ _ _); cbn [D.then_check] in Step; [|discriminate];
    injection Step as <-; exists status; split; [exact At|reflexivity]].
  - unfold J.complete in Step. destruct (D.next _ D.RoutingComplete);
      cbn [D.then_check] in Step; [|discriminate].
    apply D.guarded_accept in Step as [_ ->]. exists status. split; [exact At|reflexivity].
  - destruct order_key; cbn [J.projected_owned_event] in Step;
      (exact (plain_lifecycle_projects _ _ _ _ _ _ At Step)).
  - exact (plain_lifecycle_projects _ _ _ _ _ _ At Step).
Qed.

Definition selected_actions call word :=
  flat_map (fun command =>
    match select_action call command with Some event => [event] | None => [] end) word.

Theorem accepted_joined_word_projects_selected_invocation before word after call view status :
  J.AcceptedTrace before word after ->
  scope_at (J.lifecycle before) call = Some (view, status) ->
  exists current, scope_at (J.lifecycle after) call = Some (view, current) /\
    I.local_run view status (selected_actions call word) current.
Proof.
  intros Trace. revert status.
  induction Trace as [before|before command rest mid after Step Trace IH]; intros status At.
  - exists status. split; [exact At|constructor].
  - destruct (accepted_joined_step_projects_selected_scope _ _ _ _ _ _ At Step)
      as (changed & Located & Change).
    destruct (IH changed Located) as (final & Found & Run).
    exists final. split; [exact Found|].
    cbn [selected_actions flat_map]. destruct (select_action call command) as [event|];
      cbn [change] in Change.
    + destruct Change as [_ Local]. cbn [app]. eapply I.local_run_next; eassumption.
    + subst changed. exact Run.
Qed.


Theorem accepted_reservation_uses_named_authority before after call driver ticket view status :
  scope_at (J.lifecycle before) call = Some (view, status) ->
  J.next before (J.Local call (I.ReserveResource driver ticket)) = Some after ->
  I.may_enter status /\ In driver (I.permitted_resources view) /\
  nth_error (I.resources status) ticket = None /\
  exists reserved, scope_at (J.lifecycle after) call = Some (view, reserved) /\
    nth_error (I.resources reserved) ticket = Some I.Awaiting.
Proof.
  intros At Accepted.
  destruct (accepted_joined_step_projects_selected_scope _ _ _ _ _ _ At Accepted)
    as (reserved & Reserved & Step).
  cbn [select_action] in Step. unfold on_call in Step. rewrite Nat.eqb_refl in Step.
  cbn [change] in Step. destruct Step as [_ Step].
  pose proof (I.reserve_before_await _ _ _ _ _ Step) as [Fresh Pending].
  assert (Entry : I.may_enter status) by (inversion Step; subst; assumption).
  assert (Allowed : In driver (I.permitted_resources view)) by (inversion Step; subst; assumption).
  split; [exact Entry|]. split; [exact Allowed|]. split; [exact Fresh|].
  exists reserved. auto.
Qed.

Definition claims ticket action :=
  match action with I.ClaimCleanup slot _ => Nat.b2n (Nat.eqb slot ticket) | _ => 0 end.

Definition finishes ticket action :=
  match action with I.FinishCleanup slot _ => Nat.b2n (Nat.eqb slot ticket) | _ => 0 end.

Definition claimed_credit phase := Nat.b2n (Nat.leb 3 (I.resource_rank phase)).
Definition finished_credit phase := Nat.b2n (Nat.leb 4 (I.resource_rank phase)).

Lemma one_slot_receipt_accounting view before action after ticket phase :
  I.local_step view before action after ->
  nth_error (I.resources before) ticket = Some phase ->
  2 <= I.resource_rank phase ->
  exists current, nth_error (I.resources after) ticket = Some current /\
    I.resource_rank phase <= I.resource_rank current /\
    claims ticket action + claimed_credit phase = claimed_credit current /\
    finishes ticket action + finished_credit phase = finished_credit current.
Proof.
  intros Step At Acquired. destruct Step as
    [s name g Entry Provider|s Entry|s work Busy|s driver Entry Allowed|
      s slot Pending|s slot Pending|s slot reason Reason Owned|
      s slot leak Releasing|s|s Running|s Finishing Drained];
    cbn [claims finishes I.with_work I.with_resources I.with_phase I.resources].
  all: try solve [exists phase; auto].
  - exists phase. repeat split; try reflexivity.
    rewrite nth_error_app1; [exact At|apply nth_error_Some; congruence].
  - destruct (Nat.eq_dec slot ticket) as [->|Other].
    + assert (phase = I.Awaiting) by congruence. subst. cbn [I.resource_rank] in Acquired. lia.
    + exists phase. rewrite I.replace_at_other by exact Other. auto.
  - destruct (Nat.eq_dec slot ticket) as [->|Other].
    + assert (phase = I.Awaiting) by congruence. subst. cbn [I.resource_rank] in Acquired. lia.
    + exists phase. rewrite I.replace_at_other by exact Other. auto.
  - destruct (Nat.eq_dec slot ticket) as [->|Other].
    + assert (phase = I.Owned) by congruence. subst.
      exists I.Releasing. split; [eapply I.replace_at_same; exact Owned|].
      rewrite Nat.eqb_refl. repeat split; try reflexivity; cbn [I.resource_rank]; lia.
    + exists phase. rewrite I.replace_at_other by exact Other.
      apply Nat.eqb_neq in Other. rewrite Other. auto.
  - destruct (Nat.eq_dec slot ticket) as [->|Other].
    + assert (phase = I.Releasing) by congruence. subst. destruct leak.
      * exists I.Leaked. split; [eapply I.replace_at_same; exact Releasing|].
        rewrite Nat.eqb_refl. repeat split; try reflexivity; cbn [I.resource_rank]; lia.
      * exists I.Released. split; [eapply I.replace_at_same; exact Releasing|].
        rewrite Nat.eqb_refl. repeat split; try reflexivity; cbn [I.resource_rank]; lia.
    + exists phase. rewrite I.replace_at_other by exact Other.
      apply Nat.eqb_neq in Other. rewrite Other. auto.
Qed.

Definition receipts (count : I.LocalAction -> nat) events :=
  fold_right (fun event total => count event + total) 0 events.

Lemma local_word_receipt_accounting view before word after ticket phase :
  I.local_run view before word after ->
  nth_error (I.resources before) ticket = Some phase ->
  2 <= I.resource_rank phase ->
  exists current, nth_error (I.resources after) ticket = Some current /\
    I.resource_rank phase <= I.resource_rank current /\
    receipts (claims ticket) word + claimed_credit phase = claimed_credit current /\
    receipts (finishes ticket) word + finished_credit phase = finished_credit current.
Proof.
  intros Run. revert phase.
  induction Run as [state|before middle after action rest Step Run IH]; intros phase At Acquired.
  - exists phase. auto.
  - destruct (one_slot_receipt_accounting _ _ _ _ _ _ Step At Acquired)
      as (changed & Changed & Rank & Claimed & Finished).
    destruct (IH changed Changed ltac:(lia))
      as (final & Final & RankFinal & ClaimedFinal & FinishedFinal).
    exists final. cbn [receipts]. repeat split; try assumption; unfold receipts in *; cbn [fold_right]; lia.
Qed.


Lemma local_step_extends_acknowledged_drain view before action after :
  I.local_step view before action after ->
  (I.phase before = I.Acknowledged -> I.drained before) ->
  I.phase after = I.Acknowledged -> I.drained after.
Proof.
  intros Step. destruct Step as
    [s name g Entry Provider|s Entry|s work Busy|s driver Entry Allowed|
      s slot Pending|s slot Pending|s slot reason Reason Owned|
      s slot leak Releasing|s|s Running|s Finishing Drained];
    cbn [I.with_work I.with_resources I.with_phase I.phase];
    intros Prior Acknowledged.
  all: try solve [destruct Entry as [Running _]; congruence].
  all: try discriminate.
  all: try solve [unfold I.drained; cbn; apply Prior; assumption].
  all: try exact Drained.
  all: try solve [
    destruct (Prior Acknowledged) as [_ Resources]; rewrite Forall_forall in Resources;
    match goal with
    | At : nth_error (I.resources _) _ = Some ?value |- _ =>
        apply nth_error_In in At; specialize (Resources value At)
    end;
    unfold I.terminal_resource in Resources; intuition discriminate].
  destruct (Prior Acknowledged) as [Work _].
  apply nth_error_In in Busy. rewrite Forall_forall in Work. specialize (Work true Busy).
  discriminate.
Qed.

Lemma local_word_extends_acknowledged_drain view before word after :
  I.local_run view before word after ->
  (I.phase before = I.Acknowledged -> I.drained before) ->
  I.phase after = I.Acknowledged -> I.drained after.
Proof.
  induction 1; intros Prior Ack; [now apply Prior|].
  apply IHlocal_run; [eapply local_step_extends_acknowledged_drain; eassumption|exact Ack].
Qed.

(** This uses the actual test for outer Ack in the combined checker. A cleanup
    receipt for another invocation, even with an equal ticket, contributes
    zero to the selected word. Released records host-reported success, and
    Leaked records host-reported failure. *)
Theorem owned_resource_has_exact_claim_and_outcome_before_outer_ack
    before word ready after call ticket view status :
  scope_at (J.lifecycle before) call = Some (view, status) ->
  nth_error (I.resources status) ticket = Some I.Owned ->
  I.phase status <> I.Acknowledged ->
  J.AcceptedTrace before word ready ->
  J.next ready (J.Lifecycle (D.Ack call)) = Some after ->
  (exists acknowledged,
    scope_at (J.lifecycle ready) call = Some (view, acknowledged) /\
    (nth_error (I.resources acknowledged) ticket = Some I.Released \/
     nth_error (I.resources acknowledged) ticket = Some I.Leaked)) /\
  receipts (claims ticket) (selected_actions call word) = 1 /\
  receipts (finishes ticket) (selected_actions call word) = 1.
Proof.
  intros At Owned Live Trace OuterAck.
  destruct (accepted_joined_word_projects_selected_invocation _ _ _ _ _ _ Trace At)
    as (status_ready & Located & Run).
  apply J.accepted_ordered_projection in OuterAck as [OuterAck _].
  cbn [J.lifecycle_projection J.plain_command] in OuterAck.
  apply J.outer_ack_requires_local_scope_closed in OuterAck
    as (captured & closed & Closed & Acknowledged & _).
  change (scope_at (J.lifecycle ready) call = Some (captured, closed)) in Closed.
  assert (closed = status_ready) by congruence. subst closed.
  destruct (local_word_receipt_accounting _ _ _ _ _ _ Run Owned ltac:(reflexivity))
    as (phase & PhaseAt & Rank & Claims & Outcomes).
  assert (Drained : I.drained status_ready).
  { eapply local_word_extends_acknowledged_drain;
      [exact Run|intros Bad; contradiction|exact Acknowledged]. }
  assert (Outcome : phase = I.Released \/ phase = I.Leaked).
  { destruct Drained as [_ Terminal]. rewrite Forall_forall in Terminal.
    apply nth_error_In in PhaseAt. specialize (Terminal phase PhaseAt).
    unfold I.terminal_resource in Terminal. destruct Terminal as [->|Done]; [|exact Done].
    cbn [I.resource_rank] in Rank. lia. }
  split.
  - exists status_ready. split; [exact Located|].
    destruct Outcome as [-> | ->]; auto.
  - destruct Outcome as [-> | ->]; unfold claimed_credit, finished_credit in *;
      cbn [I.resource_rank Nat.leb Nat.b2n] in Claims, Outcomes; lia.
Qed.


(** Composition across arbitrary accepted interleavings. [driver] is the
    physical resource declaration ordinal, and [ticket] is scoped by [call].
    The source/host adapter still has to identify the resource declaration
    referred to by the actual call and justify that its observed cleanup
    callback used the object originally acquired for that slot. *)
Theorem accepted_named_resource_from_reservation_to_outer_ack
    before reserved waiting acquired ready after call driver ticket view status wait cleanup :
  scope_at (J.lifecycle before) call = Some (view, status) ->
  J.next before (J.Local call (I.ReserveResource driver ticket)) = Some reserved ->
  J.AcceptedTrace reserved wait waiting ->
  J.next waiting (J.Local call (I.AcquisitionSucceeded ticket)) = Some acquired ->
  J.AcceptedTrace acquired cleanup ready ->
  J.next ready (J.Lifecycle (D.Ack call)) = Some after ->
  In driver (I.permitted_resources view) /\
  (exists before_acquire successful acknowledged,
    scope_at (J.lifecycle waiting) call = Some (view, before_acquire) /\
    nth_error (I.resources before_acquire) ticket = Some I.Awaiting /\
    scope_at (J.lifecycle acquired) call = Some (view, successful) /\
    nth_error (I.resources successful) ticket = Some I.Owned /\
    scope_at (J.lifecycle ready) call = Some (view, acknowledged) /\
    (nth_error (I.resources acknowledged) ticket = Some I.Released \/
     nth_error (I.resources acknowledged) ticket = Some I.Leaked)) /\
  receipts (claims ticket) (selected_actions call cleanup) = 1 /\
  receipts (finishes ticket) (selected_actions call cleanup) = 1.
Proof.
  intros At Reserve Wait Acquire Cleanup Ack.
  destruct (accepted_reservation_uses_named_authority _ _ _ _ _ _ _ At Reserve)
    as (_ & Declared & _ & pending_scope & Pending & SlotPending).
  destruct (accepted_joined_word_projects_selected_invocation _ _ _ _ _ _ Wait Pending)
    as (before_acquire & Before & _).
  destruct (accepted_joined_step_projects_selected_scope _ _ _ _ _ _ Before Acquire)
    as (success & Acquired & Step).
  cbn [select_action] in Step. unfold on_call in Step. rewrite Nat.eqb_refl in Step.
  cbn [change] in Step. destruct Step as [Live AcquiredStep].
  pose proof (I.success_uses_reserved_ticket _ _ _ _ AcquiredStep) as [Awaiting Owned].
  assert (PostLive : I.live success).
  { inversion AcquiredStep; subst. exact Live. }
  destruct (owned_resource_has_exact_claim_and_outcome_before_outer_ack
    _ _ _ _ _ _ _ _ Acquired Owned PostLive Cleanup Ack)
    as ((acknowledged & SameView & Terminal) & Claimed & Outcome).
  split; [exact Declared|]. split; [|now split].
  exists before_acquire, success, acknowledged. now repeat split.
Qed.


Theorem accepted_routed_resource_uses_its_owner_declaration
    before admitted ready reserved prefix request call owner registry registration pins driver ticket :
  C.covers (J.invocation (J.lifecycle before)) ->
  J.next before (J.Lifecycle (D.CallEvent request call owner registry registration pins))
    = Some admitted ->
  J.AcceptedTrace admitted prefix ready ->
  J.next ready (J.Local call (I.ReserveResource driver ticket)) = Some reserved ->
  exists allowed view local,
    J.authority (J.lifecycle before) owner = Some allowed /\
    In driver allowed /\
    I.owner_generation view = owner /\ I.registry_generation view = registry /\
    I.permitted_resources view = allowed /\
    scope_at (J.lifecycle reserved) call = Some (view, local) /\
    nth_error (I.resources local) ticket = Some I.Awaiting.
Proof.
  intros Cover Admit Prefix Reserve.
  apply J.accepted_ordered_projection in Admit as [Admit _].
  cbn [J.lifecycle_projection J.plain_command] in Admit.
  apply (J.joint_admit_derives_exact_snapshot _ _ _ _ _ _ _ _ Cover) in Admit
    as (episode & allowed & view & Episode & Declared & Owner & Registry & Captured & Resources
      & Pins & Step).
  assert (Opened : scope_at (J.lifecycle admitted) call = Some (view, I.running)).
  { unfold scope_at. inversion Step; subst.
    match goal with
    | Selected : J.resolve _ _ _ _ = Some _ |- _ =>
        unfold J.resolve in Selected; rewrite Nat.eqb_refl in Selected;
        injection Selected as <-
    end.
    apply J.fork_lookup_same. }
  destruct (accepted_joined_word_projects_selected_invocation _ _ _ _ _ _ Prefix Opened)
    as (running & Running & _).
  destruct (accepted_reservation_uses_named_authority _ _ _ _ _ _ _ Running Reserve)
    as (_ & Authorized & _ & pending & Pending & Ticket).
  exists allowed, view, pending. rewrite Resources in Authorized. tauto.
Qed.


(** Resource actions are matched by both call (in [selected_actions]) and
    its local ticket. The post-reservation receipt word distinguishes an
    unsuccessful handoff from transfer to the invocation's cleanup ledger. *)
Definition uses_resource_ticket ticket action :=
  match action with
  | I.ReserveResource _ slot | I.AcquisitionSucceeded slot
  | I.AcquisitionRefused slot | I.ClaimCleanup slot _ | I.FinishCleanup slot _ =>
      Nat.eqb slot ticket
  | _ => false
  end.

Definition ticket_actions call ticket word :=
  filter (uses_resource_ticket ticket) (selected_actions call word).

Definition transferred_cleanup ticket reason leaked :=
  [I.AcquisitionSucceeded ticket; I.ClaimCleanup ticket reason; I.FinishCleanup ticket leaked].

Definition ticket_history ticket (observed : list I.LocalAction) phase : Prop :=
  match phase with
  | I.Awaiting => observed = []
  | I.Owned => observed = [I.AcquisitionSucceeded ticket]
  | I.Releasing => exists reason,
      observed = [I.AcquisitionSucceeded ticket; I.ClaimCleanup ticket reason]
  | I.Refused => observed = [I.AcquisitionRefused ticket]
  | I.Released => exists reason, observed = transferred_cleanup ticket reason false
  | I.Leaked => exists reason, observed = transferred_cleanup ticket reason true
  end.

Lemma present_slot_appended_resource resources ticket (phase : I.ResourcePhase) :
  nth_error resources ticket = Some phase ->
  (length resources =? ticket) = false /\
  nth_error (resources ++ [I.Awaiting]) ticket = Some phase.
Proof.
  intros Present.
  assert (Earlier : ticket < length resources) by (apply nth_error_Some; congruence).
  split; [apply Nat.eqb_neq; lia|now rewrite nth_error_app1].
Qed.

Lemma foreign_ticket_update_frame resources slot ticket (before after : I.ResourcePhase) :
  slot <> ticket ->
  nth_error resources ticket = Some before ->
  (slot =? ticket) = false /\
  nth_error (I.replace_at slot after resources) ticket = Some before.
Proof.
  intros Other Present. split; [now apply Nat.eqb_neq|now rewrite I.replace_at_other].
Qed.

Lemma local_step_extends_exact_ticket_history view before event after ticket phase observed :
  I.local_step view before event after ->
  nth_error (I.resources before) ticket = Some phase ->
  ticket_history ticket observed phase ->
  exists current, nth_error (I.resources after) ticket = Some current /\
    ticket_history ticket (observed ++ filter (uses_resource_ticket ticket) [event]) current.
Proof.
  intros Step At History. destruct Step as
    [s name g Entry Provider|s Entry|s work Busy|s driver Entry Allowed|
      s slot Pending|s slot Pending|s slot reason Reason Owned|
      s slot leaked Releasing|s|s Running|s Finishing Drained];
    cbn [uses_resource_ticket filter I.with_work I.with_resources I.with_phase I.resources].
  all: try solve [exists phase; now rewrite app_nil_r].
  - destruct (present_slot_appended_resource _ _ _ At) as [Fresh Retained].
    rewrite Fresh, app_nil_r. exists phase. auto.
  - destruct (Nat.eq_dec slot ticket) as [->|Other].
    + assert (phase = I.Awaiting) by congruence. subst phase.
      cbn [ticket_history] in History. subst observed. rewrite Nat.eqb_refl.
      exists I.Owned. split; [eapply I.replace_at_same; exact Pending|reflexivity].
    + exists phase.
      destruct (foreign_ticket_update_frame _ _ _ _ I.Owned Other At) as [NotSelected Present].
      now rewrite NotSelected, app_nil_r.
  - destruct (Nat.eq_dec slot ticket) as [->|Other].
    + assert (phase = I.Awaiting) by congruence. subst phase.
      cbn [ticket_history] in History. subst observed. rewrite Nat.eqb_refl.
      exists I.Refused. split; [eapply I.replace_at_same; exact Pending|reflexivity].
    + exists phase.
      destruct (foreign_ticket_update_frame _ _ _ _ I.Refused Other At) as [NotSelected Present].
      now rewrite NotSelected, app_nil_r.
  - destruct (Nat.eq_dec slot ticket) as [->|Other].
    + assert (phase = I.Owned) by congruence. subst phase.
      cbn [ticket_history] in History. subst observed. rewrite Nat.eqb_refl.
      exists I.Releasing. split; [eapply I.replace_at_same; exact Owned|].
      now exists reason.
    + exists phase.
      destruct (foreign_ticket_update_frame _ _ _ _ I.Releasing Other At) as [NotSelected Present].
      now rewrite NotSelected, app_nil_r.
  - destruct (Nat.eq_dec slot ticket) as [->|Other].
    + assert (phase = I.Releasing) by congruence. subst phase.
      cbn [ticket_history] in History. destruct History as [reason ->]. rewrite Nat.eqb_refl.
      destruct leaked.
      * exists I.Leaked. split; [eapply I.replace_at_same; exact Releasing|now exists reason].
      * exists I.Released. split; [eapply I.replace_at_same; exact Releasing|now exists reason].
    + exists phase.
      destruct (foreign_ticket_update_frame _ _ _ _ (if leaked then I.Leaked else I.Released)
        Other At) as [NotSelected Present].
      now rewrite NotSelected, app_nil_r.
Qed.

Lemma local_run_extends_exact_ticket_history view before events after ticket phase observed :
  I.local_run view before events after ->
  nth_error (I.resources before) ticket = Some phase ->
  ticket_history ticket observed phase ->
  exists current, nth_error (I.resources after) ticket = Some current /\
    ticket_history ticket (observed ++ filter (uses_resource_ticket ticket) events) current.
Proof.
  intros Run. revert phase observed.
  induction Run as [s|s middle last event rest Step Run IH]; intros phase observed At History.
  - exists phase. cbn [filter]. now rewrite app_nil_r.
  - destruct (local_step_extends_exact_ticket_history _ _ _ _ _ _ _ Step At History)
      as (mid & Mid & MidHistory).
    destruct (IH mid _ Mid MidHistory) as (final & Final & FinalHistory).
    exists final. split; [exact Final|].
    rewrite <- app_assoc in FinalHistory.
    change (event :: rest) with ([event] ++ rest). now rewrite filter_app.
Qed.

(** At physical acknowledgment the observed ticket is terminal. A refused
    acquisition never handed a payload to the invocation; any native handle
    obtained before that refusal is still the acquisition driver's obligation.
    [leaked] is the reported cleanup outcome, independent of OS disposition. *)
Theorem accepted_resource_handoff_partitions_exact_ticket_receipts
    before reserved word ready after call driver ticket view status :
  scope_at (J.lifecycle before) call = Some (view, status) ->
  J.next before (J.Local call (I.ReserveResource driver ticket)) = Some reserved ->
  J.AcceptedTrace reserved word ready ->
  J.next ready (J.Lifecycle (D.Ack call)) = Some after ->
  In driver (I.permitted_resources view) /\
  exists acknowledged,
    scope_at (J.lifecycle ready) call = Some (view, acknowledged) /\
    ((nth_error (I.resources acknowledged) ticket = Some I.Refused /\
      ticket_actions call ticket word = [I.AcquisitionRefused ticket]) \/
    (exists reason (leaked : bool),
      nth_error (I.resources acknowledged) ticket =
        Some (if leaked then I.Leaked else I.Released) /\
      ticket_actions call ticket word = transferred_cleanup ticket reason leaked)).
Proof.
  intros Scoped Reserve Word OuterAck.
  destruct (accepted_joined_step_projects_selected_scope _ _ _ _ _ _ Scoped Reserve)
    as (waiting & Where & Enter).
  cbn [select_action] in Enter. unfold on_call in Enter. rewrite Nat.eqb_refl in Enter.
  cbn [change] in Enter. destruct Enter as [_ Allocated].
  assert (Allowed : In driver (I.permitted_resources view)).
  { inversion Allocated; subst; assumption. }
  assert (Pending : nth_error (I.resources waiting) ticket = Some I.Awaiting).
  { exact (proj2 (I.reserve_before_await _ _ _ _ _ Allocated)). }
  assert (Live : I.live waiting).
  { inversion Allocated; subst.
    match goal with
    | Entry : I.may_enter _ |- _ => destruct Entry as [Running _];
        unfold I.live; cbn [I.with_resources I.phase]; congruence
    end. }
  destruct (accepted_joined_word_projects_selected_invocation _ _ _ _ _ _ Word Where)
    as (ready_scope & Ready & Run).
  apply J.accepted_ordered_projection in OuterAck as [OuterAck _].
  cbn [J.lifecycle_projection J.plain_command] in OuterAck.
  apply J.outer_ack_requires_local_scope_closed in OuterAck
    as (captured & closed & Closed & Acknowledged & _).
  change (scope_at (J.lifecycle ready) call = Some (captured, closed)) in Closed.
  assert (closed = ready_scope) by congruence. subst closed.
  pose proof (local_word_extends_acknowledged_drain _ _ _ _ Run
    (fun impossible => False_rect _ (Live impossible)) Acknowledged)
    as [_ Terminal].
  destruct (local_run_extends_exact_ticket_history _ _ _ _ _ _ _ Run Pending
    ltac:(reflexivity)) as (final & Final & History).
  assert (Outcome : I.terminal_resource final).
  { rewrite Forall_forall in Terminal. apply Terminal. eapply nth_error_In. exact Final. }
  split; [exact Allowed|]. exists ready_scope. split; [exact Ready|].
  cbn [app] in History. unfold ticket_actions.
  destruct Outcome as [-> | [-> | ->]].
  - left. auto.
  - right. destruct History as (reason & Released). exists reason, false. auto.
  - right. destruct History as (reason & Leaked). exists reason, true. auto.
Qed.

End ScopedResourceTrace.

Print Assumptions ScopedResourceTrace.accepted_joined_step_projects_selected_scope.
Print Assumptions ScopedResourceTrace.accepted_joined_word_projects_selected_invocation.
Print Assumptions ScopedResourceTrace.accepted_reservation_uses_named_authority.
Print Assumptions ScopedResourceTrace.owned_resource_has_exact_claim_and_outcome_before_outer_ack.
Print Assumptions ScopedResourceTrace.accepted_named_resource_from_reservation_to_outer_ack.
Print Assumptions ScopedResourceTrace.accepted_routed_resource_uses_its_owner_declaration.
Print Assumptions ScopedResourceTrace.local_run_extends_exact_ticket_history.
Print Assumptions ScopedResourceTrace.accepted_resource_handoff_partitions_exact_ticket_receipts.
