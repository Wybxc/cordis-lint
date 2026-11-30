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


(** Successful transfer and cleanup only update the already-admitted
    invocation. These receipts share the same routing and ordered-body
    guards, so a successful transfer leaves an immediate claim possible. *)
Definition settles_resource action : Prop :=
  match action with
  | I.AcquisitionSucceeded _ | I.AcquisitionRefused _ | I.ClaimCleanup _ _
  | I.FinishCleanup _ _ => True
  | _ => False
  end.

Lemma resource_receipt_local_step s call action :
  settles_resource action ->
  J.local_next s call action =
    match D.active_batch (D.routing_state (J.base s)) with
    | Some _ => None
    | None => if D.has (D.calls (J.base s)) call then
        option_map (J.with_invocation s (J.base s))
          (J.checked (J.base s) (J.invocation s) (I.Perform call action))
      else None
    end.
Proof.
  destruct action; cbn [settles_resource]; intros Event; try contradiction.
  all: unfold J.local_next.
  all: destruct (D.active_batch (D.routing_state (J.base s))),
      (D.has (D.calls (J.base s)) call); try reflexivity;
    destruct (J.checked (J.base s) (J.invocation s) _); reflexivity.
Qed.

Lemma resource_receipt_joint_step s call action :
  settles_resource action ->
  J.next s (J.Local call action) =
    match J.local_next (J.lifecycle s) call action with
    | Some updated =>
        D.guarded (J.ordered_local_allowed (J.lifecycle s) (J.pending_ordered s) call action)
          (J.combined updated (J.startup_ledger s) (J.reservation_tokens s)
            (J.pending_ordered s) (J.projection_book s) (J.snapshots s) (J.realm_book s))
    | None => None
    end.
Proof.
  destruct action; cbn [settles_resource]; intros Event; try contradiction.
  all: unfold J.next; cbn [J.lifecycle_projection J.plain_command J.next_lifecycle].
  all: destruct (J.local_next _ _ _); [|reflexivity].
  all: cbn [D.then_check J.ordered_plan]; unfold D.guarded;
    destruct (J.ordered_local_allowed _ _ _ _); reflexivity.
Qed.

Lemma acquisition_and_claim_agree_on_ordered_guard before after book call ticket reason :
  J.ordered_local_allowed after book call (I.ClaimCleanup ticket reason) =
  J.ordered_local_allowed before book call (I.AcquisitionSucceeded ticket).
Proof.
  unfold J.ordered_local_allowed.
  destruct (D.get (J.ordered_location book) call); [|reflexivity].
  destruct (J.slot_for_call book call) as [[index [chain receipt]]|]; [|reflexivity].
  destruct (J.body_phase receipt); reflexivity.
Qed.

Lemma accepted_selected_local_receipt s after call action view status :
  scope_at (J.lifecycle s) call = Some (view, status) ->
  J.next s (J.Local call action) = Some after ->
  exists updated,
    scope_at (J.lifecycle after) call = Some (view, updated) /\
    I.live status /\ I.local_step view status action updated.
Proof.
  intros At Accepted.
  destruct (accepted_joined_step_projects_selected_scope _ _ _ _ _ _ At Accepted)
    as (local & Local & Step).
  cbn [select_action] in Step. unfold on_call in Step. rewrite Nat.eqb_refl in Step.
  now exists local.
Qed.

Lemma accepted_transfer_context before acquired call ticket :
  J.next before (J.Local call (I.AcquisitionSucceeded ticket)) = Some acquired ->
  exists view status,
    scope_at (J.lifecycle acquired) call = Some (view, status) /\
    I.live status /\ nth_error (I.resources status) ticket = Some I.Owned /\
    D.active_batch (D.routing_state (J.direct acquired)) = None /\
    D.has (D.calls (J.direct acquired)) call = true /\
    forall reason,
      J.ordered_local_allowed (J.lifecycle acquired) (J.pending_ordered acquired)
        call (I.ClaimCleanup ticket reason) = true.
Proof.
  rewrite resource_receipt_joint_step by exact I.
  destruct (J.local_next (J.lifecycle before) call (I.AcquisitionSucceeded ticket))
    as [local|] eqn:Local; [|discriminate].
  intros Accepted. apply D.guarded_accept in Accepted as [Ordered ->].
  rewrite resource_receipt_local_step in Local by exact I.
  destruct (D.active_batch (D.routing_state (J.base (J.lifecycle before)))) eqn:Batch in Local;
    [discriminate|].
  destruct (D.has (D.calls (J.base (J.lifecycle before))) call) eqn:Call in Local; [|discriminate].
  unfold J.checked in Local. cbn [C.next] in Local.
  destruct (I.invocations (C.model (J.invocation (J.lifecycle before))) call)
    as [[view status]|] eqn:At in Local; [|discriminate].
  destruct (C.liveb status) eqn:Live in Local; [|discriminate].
  destruct (C.local_next view status (I.AcquisitionSucceeded ticket))
    as [updated|] eqn:Step in Local; [|discriminate].
  cbn [option_map] in Local. injection Local as <-.
  apply C.liveb_spec in Live. apply C.local_next_sound in Step.
  exists view, updated.
  unfold scope_at, J.direct in *. cbn [J.with_invocation J.lifecycle J.base
    J.invocation J.pending_ordered C.model].
  repeat split; try assumption.
  - apply J.fork_lookup_same.
  - inversion Step; subst. exact Live.
  - apply (proj2 (I.success_uses_reserved_ticket _ _ _ _ Step)).
  - intros reason. rewrite (acquisition_and_claim_agree_on_ordered_guard (J.lifecycle before)). exact Ordered.
Qed.

Theorem accepted_transfer_enables_exact_cleanup_claim before acquired call ticket :
  J.next before (J.Local call (I.AcquisitionSucceeded ticket)) = Some acquired ->
  exists view status,
    scope_at (J.lifecycle acquired) call = Some (view, status) /\
    I.live status /\ nth_error (I.resources status) ticket = Some I.Owned /\
    (forall reason,
      (exists claimed, J.next acquired (J.Local call (I.ClaimCleanup ticket reason)) = Some claimed)
      <-> I.cleanup_allowed status reason) /\
    (forall reason claimed,
      J.next acquired (J.Local call (I.ClaimCleanup ticket reason)) = Some claimed ->
      exists next_status, scope_at (J.lifecycle claimed) call = Some (view, next_status) /\
        nth_error (I.resources next_status) ticket = Some I.Releasing).
Proof.
  intros Transferred.
  destruct (accepted_transfer_context _ _ _ _ Transferred)
    as (view & status & At & Alive & Owned & Batch & Present & Ordered).
  exists view, status. split; [exact At|]. split; [exact Alive|]. split; [exact Owned|].
  split.
  - intros reason. split.
    + intros (claimed & Claim).
      destruct (accepted_selected_local_receipt _ _ _ _ _ _ At Claim) as (updated & _ & _ & Step).
      inversion Step; subst; assumption.
    + intros Allowed.
      set (next_status := I.with_resources status (I.replace_at ticket I.Releasing (I.resources status))).
      assert (Step : I.local_step view status (I.ClaimCleanup ticket reason) next_status)
        by now apply I.act_claim.
      pose proof (C.local_next_complete _ _ _ _ Step) as Local.
      assert (Checked :
          J.checked (J.direct acquired) (J.invocation (J.lifecycle acquired))
            (I.Perform call (I.ClaimCleanup ticket reason)) =
          Some (C.checked (I.at_invocation (C.model (J.invocation (J.lifecycle acquired)))
            call view next_status) (C.admitted (J.invocation (J.lifecycle acquired))))).
      { unfold J.checked. cbn [C.next]. unfold scope_at in At.
        apply C.liveb_spec in Alive. now rewrite At, Alive, Local. }
      rewrite resource_receipt_joint_step by exact I.
      rewrite resource_receipt_local_step by exact I.
      unfold J.direct in *.
      rewrite Batch, Present, Checked. cbn [option_map].
      rewrite (Ordered reason). eexists; reflexivity.
  - intros reason claimed Claim.
    destruct (accepted_selected_local_receipt _ _ _ _ _ _ At Claim)
      as (next_status & Claimed & _ & Step).
    exists next_status. split; [exact Claimed|].
    inversion Step; subst. eapply I.replace_at_same; eassumption.
Qed.


Theorem accepted_transfer_never_accepts_refusal before acquired word later call ticket :
  J.next before (J.Local call (I.AcquisitionSucceeded ticket)) = Some acquired ->
  J.AcceptedTrace acquired word later ->
  J.next later (J.Local call (I.AcquisitionRefused ticket)) = None.
Proof.
  intros Transferred Trace.
  destruct (accepted_transfer_context _ _ _ _ Transferred)
    as (view & status & At & _ & Owned & _).
  destruct (accepted_joined_word_projects_selected_invocation _ _ _ _ _ _ Trace At)
    as (current & Current & Run).
  destruct (I.local_run_preserves_resource_rank _ _ _ _ _ _ Run Owned)
    as (slot & Located & Rank).
  destruct (J.next later (J.Local call (I.AcquisitionRefused ticket)))
    as [refused|] eqn:Refused; [|reflexivity].
  destruct (accepted_selected_local_receipt _ _ _ _ _ _ Current Refused)
    as (updated & _ & _ & Step).
  inversion Step; subst.
  assert (slot = I.Awaiting) by congruence. subst slot.
  cbn [I.resource_rank] in Rank. lia.
Qed.

(** The post-handoff exception handler tests revocation before draining.
    This is the reason to expect from a trusted observation of that handler,
    separate from ordinary body cleanup or an unobserved projection. *)
Definition failed_delivery_reason status :=
  if I.revoked status then I.SignalRevoked
  else match I.phase status with I.Finishing => I.BodyEnded | _ => I.ProjectionRefused end.

Lemma failed_delivery_reason_allowed status : I.cleanup_allowed status (failed_delivery_reason status).
Proof.
  unfold failed_delivery_reason. destruct (I.revoked status) eqn:Revoked; [exact Revoked|].
  destruct (I.phase status) eqn:Phase; [exact I|exact Phase|exact I].
Qed.

Lemma in_flight_cleanup_blocks_scope_close s call view status ticket :
  scope_at (J.lifecycle s) call = Some (view, status) ->
  nth_error (I.resources status) ticket = Some I.Releasing ->
  J.next s (J.Local call I.Acknowledge) = None.
Proof.
  intros At Pending.
  destruct (J.next s (J.Local call I.Acknowledge)) as [closed|] eqn:Closed; [|reflexivity].
  destruct (accepted_selected_local_receipt _ _ _ _ _ _ At Closed)
    as (updated & _ & _ & Step).
  exfalso. eapply I.pending_resource_blocks_ack; [exact Pending| |exact Step].
  unfold I.terminal_resource. intuition discriminate.
Qed.

Lemma selected_finish_occurs_in_exact_call call ticket leaked word :
  In (I.FinishCleanup ticket leaked) (selected_actions call word) ->
  In (J.Local call (I.FinishCleanup ticket leaked)) word.
Proof.
  unfold selected_actions. rewrite in_flat_map.
  intros (command & Listed & Found).
  assert (Selected : select_action call command = Some (I.FinishCleanup ticket leaked)).
  { destruct (select_action call command) as [action|]; [|contradiction].
    cbn in Found. destruct Found as [Equal|[]]. now subst action. }
  destruct command; cbn [select_action] in Selected; try discriminate.
  - destruct command; cbn [selected_lifecycle] in Selected; try discriminate.
    unfold on_call in Selected. destruct (Nat.eqb _ _); discriminate.
  - unfold on_call in Selected.
    destruct (call =? call0) eqn:Owner; [|discriminate].
    apply Nat.eqb_eq in Owner. injection Selected as <-. now subst call0.
  - unfold on_call in Selected. destruct (Nat.eqb _ _); discriminate.
  - unfold on_call in Selected. destruct (Nat.eqb _ _); discriminate.
Qed.

Lemma local_run_keeps_pending_cleanup_without_finish view before word after ticket :
  I.local_run view before word after ->
  nth_error (I.resources before) ticket = Some I.Releasing ->
  (forall leaked, ~ In (I.FinishCleanup ticket leaked) word) ->
  nth_error (I.resources after) ticket = Some I.Releasing.
Proof.
  intros Run Pending NoFinish.
  assert (Prefix : ticket_history ticket
      [I.AcquisitionSucceeded ticket; I.ClaimCleanup ticket I.BodyEnded] I.Releasing)
    by now exists I.BodyEnded.
  destruct (local_run_extends_exact_ticket_history _ _ _ _ _ _ _ Run Pending Prefix)
    as (phase & At & History).
  destruct phase; cbn [ticket_history transferred_cleanup app] in History;
    try discriminate; try exact At.
  all: destruct History as (reason & Receipts).
  all: apply (f_equal (skipn 2)) in Receipts; cbn [skipn] in Receipts.
  - exfalso. apply (NoFinish false).
    assert (Member : In (I.FinishCleanup ticket false)
        (filter (uses_resource_ticket ticket) word)) by (rewrite Receipts; now left).
    now apply filter_In in Member as [Present _].
  - exfalso. apply (NoFinish true).
    assert (Member : In (I.FinishCleanup ticket true)
        (filter (uses_resource_ticket ticket) word)) by (rewrite Receipts; now left).
    now apply filter_In in Member as [Present _].
Qed.

(** An asynchronous driver may be joining a host obligation after the claim.
    Until this exact physical call and ticket reports an outcome, other
    transitions cannot remove its invocation-overlay holds or make either
    acknowledgment admissible. The checker
    does not observe the host obligation itself. *)
Theorem accepted_cleanup_without_exact_finish_blocks_both_acks
    before claimed word later call ticket reason view status :
  scope_at (J.lifecycle before) call = Some (view, status) ->
  J.next before (J.Local call (I.ClaimCleanup ticket reason)) = Some claimed ->
  J.AcceptedTrace claimed word later ->
  (forall leaked, ~ In (J.Local call (I.FinishCleanup ticket leaked)) word) ->
  exists current,
    scope_at (J.lifecycle later) call = Some (view, current) /\
    nth_error (I.resources current) ticket = Some I.Releasing /\
    (forall g, In g (I.pins view) ->
      I.held (C.model (J.invocation (J.lifecycle later))) g) /\
    J.next later (J.Local call I.Acknowledge) = None /\
    J.next later (J.Lifecycle (D.Ack call)) = None.
Proof.
  intros At Claim Word NoFinish.
  destruct (accepted_selected_local_receipt _ _ _ _ _ _ At Claim)
    as (releasing & Claimed & LiveBefore & ClaimStep).
  assert (Live : I.live releasing) by (inversion ClaimStep; subst; exact LiveBefore).
  assert (Pending : nth_error (I.resources releasing) ticket = Some I.Releasing).
  { inversion ClaimStep; subst; eapply I.replace_at_same; eassumption. }
  destruct (accepted_joined_word_projects_selected_invocation _ _ _ _ _ _ Word Claimed)
    as (current & Current & Run).
  assert (StillPending : nth_error (I.resources current) ticket = Some I.Releasing).
  { eapply local_run_keeps_pending_cleanup_without_finish; [exact Run|exact Pending|].
    intros leaked Found. apply (NoFinish leaked).
    now apply selected_finish_occurs_in_exact_call. }
  assert (StillLive : I.live current).
  { intros Acknowledged.
    pose proof (local_word_extends_acknowledged_drain _ _ _ _ Run
      (fun impossible => False_rect _ (Live impossible)) Acknowledged) as [_ Terminal].
    rewrite Forall_forall in Terminal. apply nth_error_In in StillPending.
    specialize (Terminal _ StillPending). unfold I.terminal_resource in Terminal.
    intuition discriminate. }
  exists current. split; [exact Current|]. split; [exact StillPending|]. split.
  - intros g Pinned. exists call, view, current. auto.
  - split.
    + eapply in_flight_cleanup_blocks_scope_close; eassumption.
    + destruct (J.next later (J.Lifecycle (D.Ack call))) as [acknowledged|] eqn:Ack; [|reflexivity].
      apply J.accepted_ordered_projection in Ack as [OuterAck _].
      cbn [J.lifecycle_projection J.plain_command] in OuterAck.
      apply J.outer_ack_requires_local_scope_closed in OuterAck
        as (captured & closed & Closed & Acknowledged & _).
      change (scope_at (J.lifecycle later) call = Some (captured, closed)) in Closed.
      assert (closed = current) by congruence. subst closed. contradiction.
Qed.

Theorem accepted_transfer_allows_compensation_for_failed_delivery before acquired call ticket :
  J.next before (J.Local call (I.AcquisitionSucceeded ticket)) = Some acquired ->
  exists view status claimed releasing,
    scope_at (J.lifecycle acquired) call = Some (view, status) /\
    J.next acquired (J.Local call (I.ClaimCleanup ticket (failed_delivery_reason status)))
      = Some claimed /\
    scope_at (J.lifecycle claimed) call = Some (view, releasing) /\
    nth_error (I.resources releasing) ticket = Some I.Releasing /\
    J.next claimed (J.Local call I.Acknowledge) = None.
Proof.
  intro Transferred.
  destruct (accepted_transfer_enables_exact_cleanup_claim _ _ _ _ Transferred)
    as (view & status & At & _ & _ & Claim & Releasing).
  destruct ((proj2 (Claim (failed_delivery_reason status))) (failed_delivery_reason_allowed status))
    as (claimed & Claimed).
  destruct (Releasing _ _ Claimed) as (releasing & Located & Pending).
  exists view, status, claimed, releasing. repeat split; try assumption.
  eapply in_flight_cleanup_blocks_scope_close; eassumption.
Qed.

(** A matching reason from the source's immediate catch is stronger than
    replay acceptance. A revoked scope can also accept a projection-labelled
    claim because the model has no observation of projection evaluation. *)
Corollary revoked_transfer_permits_projection_receipt before acquired call ticket view status :
  J.next before (J.Local call (I.AcquisitionSucceeded ticket)) = Some acquired ->
  scope_at (J.lifecycle acquired) call = Some (view, status) ->
  I.revoked status = true ->
  failed_delivery_reason status = I.SignalRevoked /\
  exists claimed, J.next acquired (J.Local call (I.ClaimCleanup ticket I.ProjectionRefused))
    = Some claimed.
Proof.
  intros Transferred At Revoked. split; [unfold failed_delivery_reason; now rewrite Revoked|].
  destruct (accepted_transfer_enables_exact_cleanup_claim _ _ _ _ Transferred)
    as (captured & current & Current & _ & _ & Claim & _).
  assert (current = status) by congruence. subst current.
  exact ((proj2 (Claim I.ProjectionRefused)) I).
Qed.


Theorem accepted_post_transfer_claim_has_exact_outcome
    before acquired claimed word ready after call ticket reason :
  J.next before (J.Local call (I.AcquisitionSucceeded ticket)) = Some acquired ->
  J.next acquired (J.Local call (I.ClaimCleanup ticket reason)) = Some claimed ->
  J.AcceptedTrace claimed word ready ->
  J.next ready (J.Lifecycle (D.Ack call)) = Some after ->
  exists view acknowledged (leaked : bool),
    scope_at (J.lifecycle ready) call = Some (view, acknowledged) /\
    nth_error (I.resources acknowledged) ticket =
      Some (if leaked then I.Leaked else I.Released) /\
    ticket_actions call ticket word = [I.FinishCleanup ticket leaked].
Proof.
  intros Transferred Claimed Word OuterAck.
  destruct (accepted_transfer_context _ _ _ _ Transferred)
    as (view & acquired_status & At & _ & _).
  destruct (accepted_selected_local_receipt _ _ _ _ _ _ At Claimed)
    as (claim_status & Claim & LiveBefore & ClaimStep).
  assert (Live : I.live claim_status).
  { inversion ClaimStep; subst; exact LiveBefore. }
  assert (Pending : nth_error (I.resources claim_status) ticket = Some I.Releasing).
  { inversion ClaimStep; subst; eapply I.replace_at_same; eassumption. }
  destruct (accepted_joined_word_projects_selected_invocation _ _ _ _ _ _ Word Claim)
    as (status & Ready & Run).
  apply J.accepted_ordered_projection in OuterAck as [OuterAck _].
  cbn [J.lifecycle_projection J.plain_command] in OuterAck.
  apply J.outer_ack_requires_local_scope_closed in OuterAck
    as (captured & closed & Closed & Acknowledged & _).
  change (scope_at (J.lifecycle ready) call = Some (captured, closed)) in Closed.
  assert (closed = status) by congruence. subst closed.
  pose proof (local_word_extends_acknowledged_drain _ _ _ _ Run
    (fun impossible => False_rect _ (Live impossible)) Acknowledged)
    as [_ Terminal].
  assert (Prefix : ticket_history ticket
      [I.AcquisitionSucceeded ticket; I.ClaimCleanup ticket reason] I.Releasing)
    by now exists reason.
  destruct (local_run_extends_exact_ticket_history _ _ _ _ _ _ _ Run Pending Prefix)
    as (phase & Phase & History).
  assert (Outcome : I.terminal_resource phase).
  { rewrite Forall_forall in Terminal. apply Terminal. eapply nth_error_In. exact Phase. }
  destruct Outcome as [-> | [-> | ->]]; cbn [ticket_history transferred_cleanup app] in History.
  - discriminate.
  - destruct History as (claimed_reason & Receipt). injection Receipt as _ Receipt.
    exists view, status, false. auto.
  - destruct History as (claimed_reason & Receipt). injection Receipt as _ Receipt.
    exists view, status, true. auto.
Qed.

Lemma local_run_keeps_reported_cleanup view before word after ticket (leaked : bool) :
  I.local_run view before word after ->
  nth_error (I.resources before) ticket =
    Some (if leaked then I.Leaked else I.Released) ->
  nth_error (I.resources after) ticket =
    Some (if leaked then I.Leaked else I.Released) /\
  filter (uses_resource_ticket ticket) word = [].
Proof.
  intros Run Reported.
  assert (History : ticket_history ticket (transferred_cleanup ticket I.BodyEnded leaked)
      (if leaked then I.Leaked else I.Released)).
  { destruct leaked; now exists I.BodyEnded. }
  destruct (local_run_extends_exact_ticket_history _ _ _ _ _ _ _ Run Reported History)
    as (phase & At & Receipt).
  destruct leaked, phase; cbn [ticket_history transferred_cleanup app] in Receipt;
    try discriminate;
    destruct Receipt as (reason & Action); inversion Action; subst; auto.
Qed.

(** Completion records the driver's exact reported outcome. Other accepted
    transitions cannot relabel it or complete the same physical ticket again. *)
Theorem accepted_cleanup_outcome_is_final
    before finished word later call ticket leaked view status :
  scope_at (J.lifecycle before) call = Some (view, status) ->
  J.next before (J.Local call (I.FinishCleanup ticket leaked)) = Some finished ->
  J.AcceptedTrace finished word later ->
  exists current,
    scope_at (J.lifecycle later) call = Some (view, current) /\
    nth_error (I.resources current) ticket = Some (if leaked then I.Leaked else I.Released) /\
    ticket_actions call ticket word = [] /\
    forall replacement,
      J.next later (J.Local call (I.FinishCleanup ticket replacement)) = None.
Proof.
  intros At Finish Word.
  destruct (accepted_selected_local_receipt _ _ _ _ _ _ At Finish)
    as (completed & Completed & _ & Step).
  assert (Reported : nth_error (I.resources completed) ticket =
      Some (if leaked then I.Leaked else I.Released)).
  { inversion Step; subst; eapply I.replace_at_same; eassumption. }
  destruct (accepted_joined_word_projects_selected_invocation _ _ _ _ _ _ Word Completed)
    as (current & Current & Run).
  destruct (local_run_keeps_reported_cleanup _ _ _ _ _ _ Run Reported) as (Outcome & Exact).
  exists current; split; [exact Current|]. split; [exact Outcome|]. split; [exact Exact|].
  intros replacement.
  destruct (J.next later (J.Local call (I.FinishCleanup ticket replacement)))
    as [overwritten|] eqn:Replay; [|reflexivity].
  destruct (accepted_selected_local_receipt _ _ _ _ _ _ Current Replay)
    as (updated & _ & _ & Transition).
  inversion Transition; subst. destruct leaked; congruence.
Qed.

Lemma revoked_local_step_preserves_closed_ingress view before event after :
  I.local_step view before event after ->
  I.revoked before = true ->
  I.revoked after = true /\ ~ I.starts_work event /\
  forall ticket,
    nth_error (I.resources after) ticket = Some I.Awaiting ->
    nth_error (I.resources before) ticket = Some I.Awaiting.
Proof.
  intros Step Revoked.
  assert (NoStart : ~ I.starts_work event).
  { intros Starts. exact (I.revoked_scope_cannot_start _ _ _ _ Revoked Starts Step). }
  split.
  { destruct Step; cbn [I.with_work I.with_resources I.with_phase I.revoked] in *; auto. }
  split; [exact NoStart|].
  intros ticket Awaiting.
  destruct Step as
    [s name g Entry Provider|s Entry|s work Busy|s driver Entry Allowed|
      s slot Pending|s slot Pending|s slot reason Reason Owned|
      s slot leak Releasing|s|s Running|s Finishing Drained];
    cbn [I.starts_work I.with_work I.with_resources I.with_phase I.resources] in *;
    try exact Awaiting; try contradiction.
  all: destruct (Nat.eq_dec slot ticket) as [->|Other];
    [erewrite I.replace_at_same in Awaiting by eassumption|
     now rewrite I.replace_at_other in Awaiting by exact Other].
  all: try discriminate. now destruct leak.
Qed.

Lemma revoked_local_run_preserves_closed_ingress view before word after :
  I.local_run view before word after ->
  I.revoked before = true ->
  I.revoked after = true /\
  Forall (fun event => ~ I.starts_work event) word /\
  (forall ticket, In (I.AcquisitionSucceeded ticket) word ->
    nth_error (I.resources before) ticket = Some I.Awaiting).
Proof.
  intros Run. induction Run as [state|before middle after action rest Step Run IH];
    intros Revoked.
  - split; [exact Revoked|]. split; [constructor|]. intros ticket Absent. inversion Absent.
  - destruct (revoked_local_step_preserves_closed_ingress _ _ _ _ Step Revoked)
      as (StillRevoked & NoStart & WasAwaiting).
    destruct (IH StillRevoked) as (FinalRevoked & NoLaterStart & PriorReservation).
    split; [exact FinalRevoked|]. split; [now constructor|].
    intros ticket [Here|Later].
    + subst action. exact (proj1 (I.success_uses_reserved_ticket _ _ _ _ Step)).
    + apply WasAwaiting, PriorReservation, Later.
Qed.

(** Revocation closes work and resource reservation for this exact call.
    An acquisition reported after the signal must complete a reservation
    already pending at that boundary. The host must still report its outcome. *)
Theorem accepted_signal_forbids_new_work_and_requires_prior_reservation
    before signalled word later call view status :
  scope_at (J.lifecycle before) call = Some (view, status) ->
  J.next before (J.Local call I.Signal) = Some signalled ->
  J.AcceptedTrace signalled word later ->
  exists current,
    scope_at (J.lifecycle later) call = Some (view, current) /\
    I.revoked current = true /\
    Forall (fun event => ~ I.starts_work event) (selected_actions call word) /\
    (forall ticket, In (I.AcquisitionSucceeded ticket) (selected_actions call word) ->
      nth_error (I.resources status) ticket = Some I.Awaiting).
Proof.
  intros At Signal Word.
  destruct (accepted_selected_local_receipt _ _ _ _ _ _ At Signal)
    as (revoked & Revoked & _ & Step).
  destruct (I.signal_preserves_local_holdership _ _ _ Step) as (_ & Closed & _ & Pending).
  destruct (accepted_joined_word_projects_selected_invocation _ _ _ _ _ _ Word Revoked)
    as (current & Current & Run).
  destruct (revoked_local_run_preserves_closed_ingress _ _ _ _ Run Closed)
    as (CurrentRevoked & NoStart & PriorReservation).
  exists current. split; [exact Current|]. split; [exact CurrentRevoked|].
  split; [exact NoStart|]. now rewrite <- Pending.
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
Print Assumptions ScopedResourceTrace.accepted_transfer_enables_exact_cleanup_claim.
Print Assumptions ScopedResourceTrace.accepted_transfer_never_accepts_refusal.
Print Assumptions ScopedResourceTrace.accepted_transfer_allows_compensation_for_failed_delivery.
Print Assumptions ScopedResourceTrace.revoked_transfer_permits_projection_receipt.
Print Assumptions ScopedResourceTrace.accepted_post_transfer_claim_has_exact_outcome.
Print Assumptions ScopedResourceTrace.accepted_cleanup_without_exact_finish_blocks_both_acks.
Print Assumptions ScopedResourceTrace.accepted_cleanup_outcome_is_final.
Print Assumptions ScopedResourceTrace.accepted_signal_forbids_new_work_and_requires_prior_reservation.
