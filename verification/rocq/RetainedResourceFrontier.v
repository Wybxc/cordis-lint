(** Resource settlement for a signalled invocation, including late transfer
    of an earlier reservation. The invocation checker supplies ownership and
    cleanup order. An independent observer authenticates physical settlement
    for resources whose driver has such a contract. *)
From Stdlib Require Import List Bool PeanoNat Lia.
Require HostResourceExit InvocationResourceTrace.
Import ListNotations.

Module RetainedFrontier.
Module H := HostResourceExit.ExactResourceExit.
Module R := H.R.
Module J := H.J.
Module I := J.I.
Module D := J.D.

Definition retained call (status : I.Local) word ticket :=
  nth_error (I.resources status) ticket = Some I.Owned \/
  In (I.AcquisitionSucceeded ticket) (R.selected_actions call word).

Local Lemma terminal_history_at_ack before word ready after call ticket view status phase history :
  R.scope_at (J.lifecycle before) call = Some (view, status) ->
  I.live status ->
  nth_error (I.resources status) ticket = Some phase ->
  R.ticket_history ticket history phase ->
  J.AcceptedTrace before word ready ->
  J.next ready (J.Lifecycle (D.Ack call)) = Some after ->
  exists current terminal,
    R.scope_at (J.lifecycle ready) call = Some (view, current) /\
    nth_error (I.resources current) ticket = Some terminal /\
    I.terminal_resource terminal /\
    R.ticket_history ticket (history ++ R.ticket_actions call ticket word) terminal.
Proof.
  intros At Live Present History Trace Ack.
  destruct (R.accepted_joined_word_projects_selected_invocation _ _ _ _ _ _ Trace At)
    as (current & Current & Local).
  apply J.accepted_ordered_projection in Ack as [Outer _].
  cbn [J.lifecycle_projection J.plain_command] in Outer.
  apply J.outer_ack_requires_local_scope_closed in Outer
    as (captured & closed & Closed & Acknowledged & _).
  change (R.scope_at (J.lifecycle ready) call = Some (captured, closed)) in Closed.
  assert (closed = current) by congruence. subst closed.
  pose proof (R.local_word_extends_acknowledged_drain _ _ _ _ Local
    (fun impossible => False_rect _ (Live impossible)) Acknowledged) as [_ Terminal].
  destruct (R.local_run_extends_exact_ticket_history _ _ _ _ _ _ _ Local Present History)
    as (final & Final & ExactHistory).
  exists current, final. repeat split; try assumption.
  rewrite Forall_forall in Terminal. apply Terminal. eapply nth_error_In. exact Final.
Qed.

(** In the successful case the selected ticket has exactly one claim and
    exactly one successful finish. A transfer after the signal is accounted
    for only if the exact ticket was already reserved at the cut. *)
Theorem signalled_retained_ticket_has_exact_success
    before signalled word ready after call view status ticket :
  R.scope_at (J.lifecycle before) call = Some (view, status) ->
  J.next before (J.Local call I.Signal) = Some signalled ->
  J.AcceptedTrace signalled word ready ->
  J.next ready (J.Lifecycle (D.Ack call)) = Some after ->
  ~ In (J.Local call (I.FinishCleanup ticket true)) word ->
  retained call status word ticket ->
  exists current reason,
    R.scope_at (J.lifecycle ready) call = Some (view, current) /\
    nth_error (I.resources current) ticket = Some I.Released /\
    ((nth_error (I.resources status) ticket = Some I.Owned /\
      R.ticket_actions call ticket word =
        [I.ClaimCleanup ticket reason; I.FinishCleanup ticket false]) \/
     (nth_error (I.resources status) ticket = Some I.Awaiting /\
      R.ticket_actions call ticket word = R.transferred_cleanup ticket reason false)).
Proof.
  intros At Signal Word Ack NoLeak Member.
  destruct (R.accepted_selected_local_receipt _ _ _ _ _ _ At Signal)
    as (revoked & Revoked & Live & SignalStep).
  assert (Resources : I.resources revoked = I.resources status).
  { inversion SignalStep; reflexivity. }
  assert (StillLive : I.live revoked).
  { inversion SignalStep; subst; exact Live. }
  assert (History : exists phase prefix,
    nth_error (I.resources status) ticket = Some phase /\
    R.ticket_history ticket prefix phase /\
    ((phase = I.Owned /\ prefix = [I.AcquisitionSucceeded ticket]) \/
     (phase = I.Awaiting /\ prefix = [] /\
       In (I.AcquisitionSucceeded ticket) (R.ticket_actions call ticket word)))).
  { destruct Member as [Owned|Transferred].
    - exists I.Owned, [I.AcquisitionSucceeded ticket].
      split; [exact Owned|]. split; [reflexivity|]. now left.
    - pose proof (R.accepted_signal_forbids_new_work_and_requires_prior_reservation
        _ _ _ _ _ _ _ At Signal Word) as (_ & _ & _ & Prior).
      exists I.Awaiting, []. repeat split; try reflexivity; [now apply Prior|].
      right. repeat split; try reflexivity.
      apply filter_In. split; [exact Transferred|apply Nat.eqb_refl]. }
  destruct History as (phase & prefix & Before & Seed & Case).
  assert (RevokedTicket : nth_error (I.resources revoked) ticket = Some phase)
    by now rewrite Resources.
  destruct (terminal_history_at_ack _ _ _ _ _ _ _ _ _ _
      Revoked StillLive RevokedTicket Seed Word Ack)
    as (current & terminal & Current & Final & Terminal & Completed).
  assert (NoReportedLeak : ~ In (I.FinishCleanup ticket true) (R.ticket_actions call ticket word)).
  { intros Use. apply filter_In in Use as [Selected _].
    apply NoLeak. now apply R.selected_finish_occurs_in_exact_call. }
  destruct Case as [[-> ->]|[-> [-> Transferred]]];
    destruct Terminal as [-> | [-> | ->]];
    cbn [R.ticket_history app] in Completed; try discriminate.
  - destruct Completed as (reason & Equal).
    injection Equal as Exact. exists current, reason. auto.
  - destruct Completed as (reason & Equal).
    injection Equal as Exact. exfalso. apply NoReportedLeak. rewrite Exact. now right; left.
  - rewrite Completed in Transferred. cbn in Transferred.
    destruct Transferred as [Wrong|[]]. discriminate.
  - destruct Completed as (reason & Exact). exists current, reason. auto.
  - destruct Completed as (reason & Exact). exfalso. apply NoReportedLeak.
    rewrite Exact. now right; right; left.
Qed.

Local Lemma accepted_occurrence_has_prefix before word after command :
  J.AcceptedTrace before word after ->
  In command word ->
  exists prefix rest at_state next_state,
    word = prefix ++ command :: rest /\
    J.AcceptedTrace before prefix at_state /\
    J.next at_state command = Some next_state.
Proof.
  induction 1 as [s|s label word middle after Step Trace IH]; cbn; intros Occurs.
  - contradiction.
  - destruct Occurs as [<-|Later].
    + exists [], word, s, middle. repeat split; try constructor; assumption.
    + destruct (IH Later) as (prefix & rest & at_state & next_state & Shape & Prefix & Accepted).
      exists (label :: prefix), rest, at_state, next_state.
      split; [now rewrite Shape|]. split; [econstructor; eassumption|exact Accepted].
Qed.

(** Native observations are indexed by the corresponding Joint event.
    A single-valued lookup makes an event's observation unique. The driver
    supplies the meaning of [settled], such as Worker exit or a process
    exit with closed pipes. The observation clock orders these host and
    Joint events in the same run. *)
Record Settlement := settlement {
  observed_call : nat;
  observed_ticket : nat;
  acquired_object : nat;
  settled_object : nat;
  settled_at : nat
}.

Theorem retained_children_settle_before_successful_ack
    (owns : nat -> nat -> nat -> Prop) (settled : nat -> nat -> Prop)
    (observe : nat -> option Settlement) (clock : nat -> nat)
    before signalled word ready after call view status :
  R.scope_at (J.lifecycle before) call = Some (view, status) ->
  J.next before (J.Local call I.Signal) = Some signalled ->
  J.AcceptedTrace signalled word ready ->
  J.next ready (J.Lifecycle (D.Ack call)) = Some after ->
  (forall earlier later, earlier < later -> clock earlier < clock later) ->
  (forall ticket, retained call status word ticket ->
    ~ In (J.Local call (I.FinishCleanup ticket true)) word) ->
  (forall ticket prefix rest at_state,
    retained call status word ticket ->
    word = prefix ++ J.Local call (I.FinishCleanup ticket false) :: rest ->
    J.AcceptedTrace signalled prefix at_state ->
    exists mark, observe (length prefix) = Some mark /\
      owns (observed_call mark) (observed_ticket mark) (acquired_object mark) /\
      settled (settled_object mark) (settled_at mark) /\
      H.check_invocation_release at_state call ticket (observed_call mark)
        (observed_ticket mark) (acquired_object mark) (settled_object mark)
        (settled_at mark) (clock (length prefix)) = true) ->
  forall ticket, retained call status word ticket ->
  exists current prefix rest mark,
    R.scope_at (J.lifecycle ready) call = Some (view, current) /\
    nth_error (I.resources current) ticket = Some I.Released /\
    word = prefix ++ J.Local call (I.FinishCleanup ticket false) :: rest /\
    observe (length prefix) = Some mark /\
    owns call ticket (acquired_object mark) /\
    settled (acquired_object mark) (settled_at mark) /\
    settled_at mark < clock (length prefix) /\
    clock (length prefix) < clock (length word).
Proof.
  intros At Signal Word Ack Clock NoLeak Observations ticket Member.
  destruct (signalled_retained_ticket_has_exact_success _ _ _ _ _ _ _ _ _
      At Signal Word Ack (NoLeak ticket Member) Member)
    as (current & reason & Current & Released & History).
  assert (Exact : In (J.Local call (I.FinishCleanup ticket false)) word).
  { apply R.selected_finish_occurs_in_exact_call.
    assert (Listed : In (I.FinishCleanup ticket false) (R.ticket_actions call ticket word)).
    { destruct History as [[_ ->]|[_ ->]]; cbn [R.transferred_cleanup In]; tauto. }
    now apply filter_In in Listed as [Listed _]. }
  destruct (accepted_occurrence_has_prefix _ _ _ _ Word Exact)
    as (prefix & rest & at_state & next_state & Shape & Prefix & _).
  destruct (Observations _ _ _ _ Member Shape Prefix) as (mark & Found & Owned & Settled & Checked).
  destruct (H.checked_invocation_release_observes_owned_exit _ _ _ _ _ _ _ _ _ _ _
    Owned Settled Checked) as (ExactOwner & Physical & Causal & _).
  exists current, prefix, rest, mark. repeat split; try assumption.
  apply Clock. rewrite Shape, length_app. cbn [length]. lia.
Qed.

End RetainedFrontier.

Print Assumptions RetainedFrontier.signalled_retained_ticket_has_exact_success.
Print Assumptions RetainedFrontier.retained_children_settle_before_successful_ack.
