(** Managed membership revisions and draft publication. Token membership
    and host outcomes are supplied observations. This checker derives
    revision changes, current publication, the routable pointer and
    draining obligations. Lease effects reuse Startup.local_step. *)
From Stdlib Require Import List Bool PeanoNat Lia Permutation.
Require StartupLifetime InvocationLifetime DirectLifecycle PublishedObservation.
Import ListNotations.

Module ManagedUpdate.
Module S := StartupLifetime.Startup.
Module I := InvocationLifetime.Invocation.
Module D := DirectLifecycle.DirectReplay.
Module B := PublishedObservation.SealedReads.

Local Notation "'let?' x ':=' value 'in' body" :=
  (D.then_check value (fun x => body))
  (at level 10, x name, value at level 100, body at level 200).

Inductive Phase := Running | Ready | Rejected | Shown | Retired | Finished.
Definition phase_eq (a b : Phase) : {a = b} + {a <> b}.
Proof. decide equality. Defined.

Record Draft := draft {
  captured_revision : nat;
  captured_tokens : list nat;
  phase : Phase;
  lease : option S.Attempt;
  calls : list nat
}.
Definition phase_is a p := if phase_eq (phase a) p then true else false.
Lemma phase_is_exact a p : phase_is a p = true <-> phase a = p.
Proof. unfold phase_is. destruct (phase_eq (phase a) p); intuition congruence. Qed.
Definition with_phase a p := draft (captured_revision a) (captured_tokens a) p (lease a) (calls a).
Definition with_lease a l := draft (captured_revision a) (captured_tokens a) (phase a) l (calls a).
Definition with_calls a c := draft (captured_revision a) (captured_tokens a) (phase a) (lease a) c.

Record Watch := watch {
  owner_generation : nat;
  provider_generation : nat;
  revision : nat;
  tokens : list nat;
  closed : bool;
  published : option nat;
  drafts : D.Map Draft;
  used_calls : list nat
}.
Definition with_revision w rev ts :=
  watch (owner_generation w) (provider_generation w) rev ts (closed w) (published w) (drafts w) (used_calls w).
Definition with_drafts w items :=
  watch (owner_generation w) (provider_generation w) (revision w) (tokens w) (closed w)
    (published w) items (used_calls w).
Definition remember w id a := with_drafts w (D.put (drafts w) id a).
Definition with_pointer w pointer :=
  watch (owner_generation w) (provider_generation w) (revision w) (tokens w) (closed w)
    pointer (drafts w) (used_calls w).
Definition with_used_call w call :=
  watch (owner_generation w) (provider_generation w) (revision w) (tokens w) (closed w)
    (published w) (drafts w) (call :: used_calls w).
Definition close_watch w :=
  watch (owner_generation w) (provider_generation w) (revision w) (tokens w) true
    (published w) (drafts w) (used_calls w).
Definition current w a := negb (closed w) && Nat.eqb (captured_revision a) (revision w) &&
  D.equal_set (captured_tokens a) (tokens w).
Definition points_to w id :=
  match published w with Some known => Nat.eqb known id | None => false end.

Inductive LeaseEvent := Start | Acquired | Refused | Prepared | Claim | Released | Leaked.
Definition lease_action event : S.Action :=
  match event with
  | Start => S.Start 0
  | Acquired => S.Acquired 0
  | Refused => S.Refused 0
  | Prepared => S.Prepare 0
  | Claim => S.Claim 0
  | Released => S.CompleteCleanup 0 false
  | Leaked => S.CompleteCleanup 0 true
  end.

Definition start_ledger w := S.attempt [provider_generation w] S.Reserving [S.Reserved].
Definition update_lease a prior event :=
  option_map (fun l => with_lease a (Some l)) (S.local_next prior (lease_action event)).
Definition idle a := negb (D.nonempty (calls a)).
Definition lease_step w a event :=
  match event, lease a with
  | Start, None =>
      if phase_is a Running && current w a then update_lease a (start_ledger w) event else None
  | (Acquired | Refused), Some prior =>
      if phase_is a Running then update_lease a prior event else None
  | Prepared, Some prior =>
      if phase_is a Running && current w a then update_lease a prior event else None
  | (Claim | Released | Leaked), Some prior =>
      if phase_is a Retired && idle a then update_lease a prior event else None
  | _, _ => None
  end.

Definition when_has_lease a (event : S.Action) :=
  match lease a with
  | None => Some a
  | Some prior => option_map (fun l => with_lease a (Some l)) (S.local_next prior event)
  end.
Definition lease_prepared a :=
  match lease a with
  | None => true
  | Some l => S.ticket_is l 0 S.Prepared
  end.
Definition lease_settled a :=
  match lease a with
  | None => true
  | Some l => negb (S.ticket_is l 0 (S.ResourceTicket I.Awaiting))
  end.

Inductive DraftEvent :=
| Lease (event : LeaseEvent)
| EndAttempt (successful : bool)
| Show (rev : nat)
| Retire
| Call (id : nat)
| Ack (id : nat)
| Finish.

Definition draft_step w id a (event : DraftEvent) :=
  match event with
  | Lease event => option_map (remember w id) (lease_step w a event)
  | EndAttempt successful =>
      D.guarded (phase_is a Running && lease_settled a &&
        (negb successful || (current w a && lease_prepared a)))
        (remember w id (with_phase a (if successful then Ready else Rejected)))
  | Show rev =>
      if phase_is a Ready && current w a && Nat.eqb rev (revision w) then
        let? shown := (when_has_lease a S.Publish) in
        Some (with_pointer (remember w id (with_phase shown Shown)) (Some id))
      else None
  | Retire =>
      if phase_is a Rejected ||
        (phase_is a Ready && negb (current w a)) ||
        (phase_is a Shown && (closed w || negb (points_to w id))) then
        let? a := (when_has_lease a S.Close) in
        let next := remember w id (with_phase a Retired) in
        Some (if points_to w id then with_pointer next None else next)
      else None
  | Call call =>
      D.guarded (negb (closed w) && points_to w id && phase_is a Shown && negb (D.member call (used_calls w)))
        (with_used_call (remember w id (with_calls a (call :: calls a))) call)
  | Ack call =>
      D.guarded (D.member call (calls a))
        (remember w id (with_calls a (remove Nat.eq_dec call (calls a))))
  | Finish =>
      if phase_is a Retired && idle a then
        let? finished := (when_has_lease a S.Dispose) in
        Some (remember w id (with_phase finished Finished))
      else None
  end.

Definition State := D.Map Watch.
Definition initial : State := [].

Inductive Command :=
| Register (id owner provider : nat) (tokens : list nat)
| Revision (id revision : nat) (tokens : list nat)
| Attempt (id revision draft : nat)
| DraftEventAt (id draft : nat) (event : DraftEvent)
| Close (id : nat)
| Complete.

Definition modify (s : State) id f :=
  let? w := (D.get s id) in
  let? later := (f w) in
  Some (D.put s id later).

Definition watch_settled w :=
  forallb (fun '(id, a) => phase_is a Finished ||
    (negb (closed w) && points_to w id && phase_is a Shown && idle a)) (drafts w).
Definition settled (s : State) := forallb (fun '(_, w) => watch_settled w) s.

Definition next (s : State) command :=
  match command with
  | Register id owner provider tokens =>
      D.guarded (negb (D.has s id) && D.unique_ids tokens)
        (D.put s id (watch owner provider 0 tokens false None [] []))
  | Revision id rev new_tokens => modify s id (fun w =>
      D.guarded (negb (closed w) && Nat.eqb rev (S (revision w)) &&
        D.unique_ids new_tokens && negb (D.equal_set (tokens w) new_tokens))
        (with_revision w rev new_tokens))
  | Attempt id rev draft_id => modify s id (fun w =>
      D.guarded (negb (closed w) && Nat.eqb rev (revision w) && negb (D.has (drafts w) draft_id) &&
        negb (existsb (fun '(_, a) => Nat.eqb (captured_revision a) rev) (drafts w)))
        (remember w draft_id (draft rev (tokens w) Running None [])))
  | DraftEventAt id slot event => modify s id (fun w =>
      let? a := (D.get (drafts w) slot) in draft_step w slot a event)
  | Close id => modify s id (fun w => D.guarded (negb (closed w)) (close_watch w))
  | Complete => D.guarded (settled s) s
  end.

Definition replay_one s command :=
  match next s command with Some after => (true, after) | None => (false, s) end.

Lemma phase_test a p : phase_is a p = true -> phase a = p.
Proof. apply phase_is_exact. Qed.

Theorem current_is_exact_membership_and_revision w a :
  current w a = true <->
  closed w = false /\ captured_revision a = revision w /\ NoDup (captured_tokens a) /\
  NoDup (tokens w) /\ (forall token, In token (captured_tokens a) <-> In token (tokens w)).
Proof.
  unfold current. rewrite !andb_true_iff, negb_true_iff, Nat.eqb_eq, D.equal_set_spec.
  split.
  - intros [[Open Stamp] (Captures & Live & Same)]. do 4 (split; [assumption|]).
    intro token. split.
    + intro InCapture; exact (Permutation_in token Same InCapture).
    + intro InLive; exact (Permutation_in token (Permutation_sym Same) InLive).
  - intros (Open & Stamp & First & Second & Members). repeat split; try assumption.
    now apply NoDup_Permutation.
Qed.

Theorem revision_is_fresh_and_frames_provider state id rev observed after :
  next state (Revision id rev observed) = Some after ->
  exists prior current,
    D.get state id = Some prior /\ D.get after id = Some current /\
    rev = S (revision prior) /\ revision current = rev /\
    owner_generation current = owner_generation prior /\ provider_generation current = provider_generation prior /\
    tokens current = observed /\ D.equal_set (tokens prior) observed = false /\
    drafts current = drafts prior /\ published current = published prior.
Proof.
  cbn [next]. unfold modify.
  destruct (D.get state id) as [prior|] eqn:Earlier; [|discriminate].
  cbn [D.then_check]. unfold D.guarded.
  destruct (negb (closed prior) && (rev =? S (revision prior)) &&
    D.unique_ids observed && negb (D.equal_set (tokens prior) observed)) eqn:Guard; [|discriminate].
  cbn [D.then_check]. intros [= <-]. rewrite !andb_true_iff in Guard.
  destruct Guard as [[[_ Rev] _] Changed]. apply Nat.eqb_eq in Rev. apply negb_true_iff in Changed.
  exists prior, (with_revision prior rev observed). rewrite D.get_put_same.
  repeat split; assumption || reflexivity.
Qed.

Lemma update_lease_projects a prior event after :
  update_lease a prior event = Some after ->
  exists later, lease after = Some later /\ S.local_step prior (lease_action event) later.
Proof.
  unfold update_lease. destruct (S.local_next prior (lease_action event)) eqn:Step; [|discriminate].
  intros [= <-]. exists a0. split; [reflexivity|now apply S.local_next_sound].
Qed.

Lemma optional_lease_projects a prior action after :
  lease a = Some prior -> when_has_lease a action = Some after ->
  exists later, lease after = Some later /\ S.local_step prior action later.
Proof.
  intros At. unfold when_has_lease. rewrite At.
  destruct (S.local_next prior action) eqn:Step; [|discriminate].
  intros [= <-]. exists a0. split; [reflexivity|now apply S.local_next_sound].
Qed.

Lemma show_checks_readiness w id a rev later :
  draft_step w id a (Show rev) = Some later ->
  phase a = Ready /\ current w a = true /\ rev = revision w /\ published later = Some id /\
  exists shown, D.get (drafts later) id = Some shown /\ phase shown = Shown /\
    (forall prior, lease a = Some prior ->
      exists after, lease shown = Some after /\ S.local_step prior S.Publish after).
Proof.
  cbn [draft_step]. destruct (phase_is a Ready && current w a && (rev =? revision w)) eqn:Checks;
    [|discriminate].
  destruct (when_has_lease a S.Publish) as [prepared|] eqn:Step; [|discriminate].
  cbn [D.then_check]. intros [= <-].
  rewrite !andb_true_iff in Checks. destruct Checks as [[ReadyState Current] Rev].
  apply phase_test in ReadyState. apply Nat.eqb_eq in Rev.
  repeat split; try assumption; try reflexivity. exists (with_phase prepared Shown).
  cbn [with_phase with_pointer remember with_drafts drafts lease phase]. rewrite D.get_put_same.
  repeat split; try reflexivity. intros prior Before. eapply optional_lease_projects; eassumption.
Qed.

Theorem publish_uses_current_fixed_capture_and_switches_pointer w id a rev later :
  draft_step w id a (Show rev) = Some later ->
  phase a = Ready /\ closed w = false /\ captured_revision a = rev /\ rev = revision w /\
  published later = Some id /\
  (forall token, In token (captured_tokens a) <-> In token (tokens w)).
Proof.
  intros H. apply show_checks_readiness in H as (ReadyState & Current & Rev & Pointer & _).
  apply current_is_exact_membership_and_revision in Current as (Open & Stamp & _ & _ & Current).
  do 5 (split; [try assumption; congruence|]). exact Current.
Qed.

Theorem same_membership_does_not_revalidate_a_stale_revision w id a rev :
  captured_revision a <> revision w -> draft_step w id a (Show rev) = None.
Proof.
  intros Stale.
  destruct (draft_step w id a (Show rev)) as [later|] eqn:Step; [|reflexivity].
  apply publish_uses_current_fixed_capture_and_switches_pointer in Step as (_ & _ & C & R & _).
  congruence.
Qed.

Theorem accepted_call_pins_only_the_open_current_pointer w id a call after :
  draft_step w id a (Call call) = Some after ->
  closed w = false /\ published w = Some id /\ phase a = Shown /\
  exists d, D.get (drafts after) id = Some d /\ In call (calls d).
Proof.
  cbn [draft_step]. intros Accepted. apply D.guarded_accept in Accepted as [Guard ->].
  rewrite !andb_true_iff, negb_true_iff in Guard. destruct Guard as [[[Open Pointer] ShownState] _].
  unfold points_to in Pointer. destruct (published w) as [known|]; [|discriminate].
  apply Nat.eqb_eq in Pointer. apply phase_test in ShownState.
  repeat split; auto. exists (with_calls a (call :: calls a)).
  cbn [with_used_call remember with_drafts drafts with_calls calls]. rewrite D.get_put_same.
  split; [reflexivity|now left].
Qed.

Theorem admitted_call_blocks_claim_and_finish w id a call :
  In call (calls a) ->
  draft_step w id a (Lease Claim) = None /\ draft_step w id a Finish = None.
Proof.
  intros Held. assert (idle a = false) as Busy.
  { unfold idle. destruct (calls a); [contradiction|reflexivity]. }
  split.
  - cbn [draft_step lease_step]. destruct (lease a); [|reflexivity].
    now rewrite Busy, andb_false_r.
  - cbn [draft_step]. now rewrite Busy, andb_false_r.
Qed.

Theorem lease_cannot_prepare_after_watch_revoked w a :
  closed w = true -> lease_step w a Prepared = None.
Proof.
  intros Closed. unfold lease_step, current. rewrite Closed.
  destruct (lease a), (phase_is a Running); reflexivity.
Qed.

Theorem late_acquisition_preserves_exact_compensator w a before :
  phase a = Running -> lease a = Some before ->
  S.phase before = S.Starting ->
  nth_error (S.tickets before) 0 = Some (S.ResourceTicket I.Awaiting) ->
  exists after, lease_step w a Acquired = Some after /\
    exists ledger, lease after = Some ledger /\
      nth_error (S.tickets ledger) 0 = Some (S.ResourceTicket I.Owned).
Proof.
  intros RunningState Prior StartingState Awaiting.
  apply phase_is_exact in RunningState. unfold lease_step. rewrite Prior, RunningState.
  assert (S.settling before) as Settles by (left; exact StartingState).
  pose proof (S.acquired before 0 Settles Awaiting) as AcquiredStep.
  apply S.local_next_complete in AcquiredStep. unfold update_lease. cbn [lease_action]. rewrite AcquiredStep.
  eexists. split; [reflexivity|]. eexists. split; [reflexivity|].
  eapply I.replace_at_same. exact Awaiting.
Qed.


Definition edit_action event : option S.Action :=
  match event with
  | Lease event => Some (lease_action event)
  | Show _ => Some S.Publish
  | Retire => Some S.Close
  | Finish => Some S.Dispose
  | _ => None
  end.

Definition lease_delta prior after (action : option S.Action) :=
  match action with Some event => S.local_step prior event after | None => prior = after end.

Lemma existing_lease_event_projection w a e after prior :
  lease a = Some prior -> lease_step w a e = Some after ->
  exists later, lease after = Some later /\ S.local_step prior (lease_action e) later.
Proof.
  intros At. unfold lease_step. rewrite At.
  destruct e; try discriminate;
    repeat (match goal with |- context [if ?guard then _ else _] => destruct guard end);
    try discriminate; apply update_lease_projects.
Qed.

Lemma draft_step_records_exact_ledger_edit w id a event later :
  draft_step w id a event = Some later ->
  exists after, drafts later = D.put (drafts w) id after /\
    forall prior, lease a = Some prior ->
    exists current, lease after = Some current /\ lease_delta prior current (edit_action event).
Proof.
  destruct event as [ev|successful|rev| |call|call|]; cbn [draft_step].
  - destruct (lease_step w a ev) as [changed|] eqn:Lease; [|discriminate].
    cbn [option_map]. intros [= <-]. exists changed. split; [reflexivity|].
    intros prior Before. exact (existing_lease_event_projection _ _ _ _ _ Before Lease).
  - intros Done. apply D.guarded_accept in Done as [_ ->].
    eexists. split; [reflexivity|]. intros prior At. exists prior. exact (conj At eq_refl).
  - destruct (phase_is a Ready && current w a && (rev =? revision w)); [|discriminate].
    destruct (when_has_lease a S.Publish) as [shown|] eqn:Show; [|discriminate].
    cbn [D.then_check]. intros [= <-]. eexists. split; [reflexivity|].
    intros prior Before. exact (optional_lease_projects _ _ _ _ Before Show).
  - destruct (phase_is a Rejected || (phase_is a Ready && negb (current w a)) ||
      (phase_is a Shown && (closed w || negb (points_to w id)))); [|discriminate].
    destruct (when_has_lease a S.Close) as [retired|] eqn:Retire; [|discriminate].
    cbn [D.then_check]. destruct (points_to w id); intros [= <-]; eexists; split; try reflexivity;
      intros prior Before; exact (optional_lease_projects _ _ _ _ Before Retire).
  - intros Called. apply D.guarded_accept in Called as [_ ->].
    eexists. split; [reflexivity|]. intros prior At. exists prior. exact (conj At eq_refl).
  - intros Acknowledged. apply D.guarded_accept in Acknowledged as [_ ->].
    eexists. split; [reflexivity|]. intros prior At. exists prior. exact (conj At eq_refl).
  - destruct (phase_is a Retired && idle a); [|discriminate].
    destruct (when_has_lease a S.Dispose) as [finished|] eqn:Finish; [|discriminate].
    cbn [D.then_check]. intros [= <-]. eexists. split; [reflexivity|].
    intros prior Before. exact (optional_lease_projects _ _ _ _ Before Finish).
Qed.

Definition ledger_of s watch id :=
  let? known := (D.get s watch) in
  let? a := (D.get (drafts known) id) in
  lease a.
Definition command_action subject slot command :=
  match command with
  | DraftEventAt target target_slot event =>
      if Nat.eqb subject target && Nat.eqb slot target_slot then edit_action event else None
  | _ => None
  end.

Lemma ledger_draft_step w id a event later slot prior :
  D.get (drafts w) id = Some a ->
  (let? d := (D.get (drafts w) slot) in lease d) = Some prior ->
  draft_step w id a event = Some later ->
  exists current, (let? d := (D.get (drafts later) slot) in lease d) = Some current /\
    lease_delta prior current (if Nat.eqb slot id then edit_action event else None).
Proof.
  intros At Prior Step. destruct (draft_step_records_exact_ledger_edit _ _ _ _ _ Step) as (d & Drafts & Project).
  rewrite Drafts. destruct (Nat.eq_dec slot id) as [->|Other].
  - rewrite Nat.eqb_refl, At in *. rewrite D.get_put_same. cbn [D.then_check] in Prior |- *.
    now apply Project.
  - apply Nat.eqb_neq in Other as Different. rewrite Different.
    rewrite B.get_put_other by congruence.
    exists prior; exact (conj Prior eq_refl).
Qed.


Definition draft_ledger (w : Watch) id :=
  let? a := (D.get (drafts w) id) in lease a.

Lemma ledger_of_recorded s subject slot w :
  D.get s subject = Some w -> ledger_of s subject slot = draft_ledger w slot.
Proof. intro At. unfold ledger_of, draft_ledger. now rewrite At. Qed.

Lemma modify_checks_watch s id f after :
  modify s id f = Some after ->
  exists prior later, D.get s id = Some prior /\ f prior = Some later /\ after = D.put s id later.
Proof.
  unfold modify. destruct (D.get s id) as [prior|] eqn:At; [|discriminate].
  cbn [D.then_check]. destruct (f prior) as [later|] eqn:Checked; [|discriminate].
  cbn [D.then_check]. intros [= <-]. now exists prior, later.
Qed.

Lemma ledger_of_updated_watch s subject slot w :
  ledger_of (D.put s subject w) subject slot = draft_ledger w slot.
Proof. apply ledger_of_recorded, D.get_put_same. Qed.

Lemma ledger_of_other_watch s subject slot target w :
  subject <> target -> ledger_of (D.put s target w) subject slot = ledger_of s subject slot.
Proof. intro Other. unfold ledger_of. now rewrite B.get_put_other by congruence. Qed.

Theorem accepted_step_projects_existing_lease s command after subject slot prior :
  ledger_of s subject slot = Some prior ->
  next s command = Some after ->
  exists current, ledger_of after subject slot = Some current /\
    lease_delta prior current (command_action subject slot command).
Proof.
  intros At Accepted.
  destruct (D.get s subject) as [w|] eqn:Subject.
  2:{ unfold ledger_of in At. now rewrite Subject in At. }
  pose proof At as Slot. rewrite (ledger_of_recorded _ _ _ _ Subject) in Slot.
  destruct command as [target owner provider provided|target rev observed|target rev id|target id event|target|];
    cbn [next command_action] in Accepted |- *.
  - apply D.guarded_accept in Accepted as [Guard ->].
    destruct (Nat.eq_dec subject target) as [->|Other].
    + unfold D.has in Guard. now rewrite Subject in Guard.
    + rewrite ledger_of_other_watch by exact Other. now exists prior.
  - apply modify_checks_watch in Accepted as (known & later & Known & Edit & ->).
    destruct (Nat.eq_dec subject target) as [->|Other].
    + rewrite Subject in Known. injection Known as <-.
      apply D.guarded_accept in Edit as [_ ->].
      rewrite ledger_of_updated_watch. now exists prior.
    + rewrite ledger_of_other_watch by exact Other. now exists prior.
  - apply modify_checks_watch in Accepted as (known & later & Known & Edit & ->).
    destruct (Nat.eq_dec subject target) as [->|Other].
    + rewrite Subject in Known. injection Known as <-.
      apply D.guarded_accept in Edit as [Guard ->]. rewrite !andb_true_iff in Guard.
      destruct Guard as [[[_ _] Fresh] _].
      rewrite ledger_of_updated_watch. unfold draft_ledger, remember, with_drafts; cbn [drafts].
      destruct (Nat.eq_dec slot id) as [->|Other].
      * unfold draft_ledger in Slot. unfold D.has in Fresh.
        now destruct (D.get (drafts w) id).
      * rewrite B.get_put_other by congruence. now exists prior.
    + rewrite ledger_of_other_watch by exact Other. now exists prior.
  - apply modify_checks_watch in Accepted as (known & later & Known & Edit & ->).
    destruct (Nat.eq_dec subject target) as [->|Other].
    + rewrite Subject in Known. injection Known as <-.
      destruct (D.get (drafts w) id) as [entry|] eqn:Entry; [|discriminate].
      rewrite ledger_of_updated_watch, Nat.eqb_refl. cbn [andb D.then_check] in Edit |- *.
      exact (ledger_draft_step w id entry event later slot prior Entry Slot Edit).
    + apply Nat.eqb_neq in Other as Different. rewrite Different, ledger_of_other_watch by exact Other.
      now exists prior.
  - apply modify_checks_watch in Accepted as (known & later & Known & Edit & ->).
    destruct (Nat.eq_dec subject target) as [->|Other].
    + rewrite Subject in Known. injection Known as <-.
      apply D.guarded_accept in Edit as [_ ->].
      rewrite ledger_of_updated_watch. now exists prior.
    + rewrite ledger_of_other_watch by exact Other. now exists prior.
  - apply D.guarded_accept in Accepted as [_ ->]. now exists prior.
Qed.

Fixpoint run s commands :=
  match commands with
  | [] => Some s
  | command :: tail =>
      let? after := (next s command) in run after tail
  end.
Fixpoint lease_word subject slot commands :=
  match commands with
  | [] => []
  | command :: tail =>
      match command_action subject slot command with
      | Some action => action :: lease_word subject slot tail
      | None => lease_word subject slot tail
      end
  end.

Theorem watched_trace_projects_owned_startup_lease s commands after subject slot prior :
  ledger_of s subject slot = Some prior -> run s commands = Some after ->
  exists later, ledger_of after subject slot = Some later /\
    S.local_execution prior (lease_word subject slot commands) later.
Proof.
  revert s prior. induction commands as [|command rest IH]; intros s prior At Accepted;
    cbn [run] in Accepted.
  - intros. inversion Accepted; subst after. exists prior. split; [exact At|constructor].
  - destruct (next s command) as [middle|] eqn:Step; [|discriminate].
    cbn [D.then_check] in Accepted.
    destruct (accepted_step_projects_existing_lease _ _ _ _ _ _ At Step) as (during & Ledger & Edit).
    destruct (IH _ _ Ledger Accepted) as (later & Located & Tail).
    exists later; split; [exact Located|].
    cbn [lease_word]. destruct (command_action subject slot command); cbn [lease_delta] in Edit.
    + econstructor; eassumption.
    + now subst during.
Qed.

Theorem watched_cleanup_claim_cannot_repeat s claimed middle after id slot prior commands :
  ledger_of s id slot = Some prior ->
  next s (DraftEventAt id slot (Lease Claim)) = Some claimed ->
  run claimed commands = Some middle ->
  next middle (DraftEventAt id slot (Lease Claim)) = Some after -> False.
Proof.
  intros At ClaimFirst Run ClaimAgain.
  destruct (accepted_step_projects_existing_lease _ _ _ _ _ _ At ClaimFirst) as (claim & First & Step).
  cbn [command_action] in Step. rewrite !Nat.eqb_refl in Step. cbn [andb edit_action lease_delta lease_action] in Step.
  destruct (watched_trace_projects_owned_startup_lease _ _ _ _ _ _ First Run) as (closing & Second & Trace).
  destruct (accepted_step_projects_existing_lease _ _ _ _ _ _ Second ClaimAgain) as (impossible & _ & Repeated).
  cbn [command_action] in Repeated. rewrite !Nat.eqb_refl in Repeated.
  cbn [andb edit_action lease_delta lease_action] in Repeated.
  exact (S.cleanup_claim_is_one_shot _ _ _ _ _ _ Step Trace Repeated).
Qed.

Theorem watched_acquired_lease_has_exact_terminal_outcome s acquired drained disposed id slot pending commands :
  ledger_of s id slot = Some pending ->
  next s (DraftEventAt id slot (Lease Acquired)) = Some acquired ->
  run acquired commands = Some drained ->
  next drained (DraftEventAt id slot Finish) = Some disposed ->
  exists result, ledger_of disposed id slot = Some result /\
    (nth_error (S.tickets result) 0 = Some (S.ResourceTicket I.Released) \/
     nth_error (S.tickets result) 0 = Some (S.ResourceTicket I.Leaked)).
Proof.
  intros At Acquire Commands Done.
  destruct (accepted_step_projects_existing_lease _ _ _ _ _ _ At Acquire) as (owned & Owned & Step).
  cbn [command_action] in Step. rewrite !Nat.eqb_refl in Step. cbn [andb edit_action lease_delta lease_action] in Step.
  destruct (watched_trace_projects_owned_startup_lease _ _ _ _ _ _ Owned Commands) as (closed & Closed & Trace).
  destruct (accepted_step_projects_existing_lease _ _ _ _ _ _ Closed Done) as (result & Result & Disposed).
  cbn [command_action] in Disposed. rewrite !Nat.eqb_refl in Disposed.
  cbn [andb edit_action lease_delta] in Disposed.
  exists result; split; [exact Result|].
  exact (S.acquired_ticket_has_disposal_outcome _ _ _ _ _ _ Step Trace Disposed).
Qed.


Lemma terminal_result_after_cleanup before finished leaked :
  S.local_step before (S.CompleteCleanup 0 leaked) finished ->
  nth_error (S.tickets finished) 0 =
    Some (S.ResourceTicket (if leaked then I.Leaked else I.Released)).
Proof. intros H. inversion H; subst. eapply I.replace_at_same; eassumption. Qed.

Theorem watched_cleanup_outcome_cannot_repeat
    s finished middle after id slot prior (first second : bool) commands :
  ledger_of s id slot = Some prior ->
  next s (DraftEventAt id slot (Lease (if first then Leaked else Released))) = Some finished ->
  run finished commands = Some middle ->
  next middle (DraftEventAt id slot (Lease (if second then Leaked else Released))) = Some after -> False.
Proof.
  intros At First Run Again.
  destruct (accepted_step_projects_existing_lease _ _ _ _ _ _ At First) as (terminal & Here & Commit).
  cbn [command_action] in Commit. rewrite !Nat.eqb_refl in Commit.
  cbn [andb edit_action lease_delta] in Commit.
  assert (Exact : S.local_step prior (S.CompleteCleanup 0 first) terminal).
  { now destruct first. }
  pose proof (terminal_result_after_cleanup _ _ _ Exact) as Marked.
  destruct (watched_trace_projects_owned_startup_lease _ _ _ _ _ _ Here Run) as (later & There & Tail).
  destruct (S.local_execution_preserves_ticket_rank _ _ _ _ _ Tail Marked)
    as (slot_phase & Slot & Rise).
  destruct (accepted_step_projects_existing_lease _ _ _ _ _ _ There Again) as (cannot & _ & Repeated).
  cbn [command_action] in Repeated. rewrite !Nat.eqb_refl in Repeated.
  cbn [andb edit_action lease_delta] in Repeated.
  assert (Second : S.local_step later (S.CompleteCleanup 0 second) cannot).
  { now destruct second. }
  inversion Second; subst cannot.
  assert (slot_phase = S.ResourceTicket I.Releasing) by congruence.
  subst slot_phase. destruct first; cbn [S.ticket_rank] in Rise; lia.
Qed.


End ManagedUpdate.

From Stdlib Require Extraction ExtrOcamlBasic ExtrOcamlNatInt.
Extraction Language OCaml.
Set Extraction Output Directory ".".
Extraction "managed_update_reference.ml" ManagedUpdate.initial ManagedUpdate.replay_one.

Print Assumptions ManagedUpdate.current_is_exact_membership_and_revision.
Print Assumptions ManagedUpdate.revision_is_fresh_and_frames_provider.
Print Assumptions ManagedUpdate.publish_uses_current_fixed_capture_and_switches_pointer.
Print Assumptions ManagedUpdate.same_membership_does_not_revalidate_a_stale_revision.
Print Assumptions ManagedUpdate.accepted_call_pins_only_the_open_current_pointer.
Print Assumptions ManagedUpdate.admitted_call_blocks_claim_and_finish.
Print Assumptions ManagedUpdate.late_acquisition_preserves_exact_compensator.
Print Assumptions ManagedUpdate.watched_trace_projects_owned_startup_lease.
Print Assumptions ManagedUpdate.watched_cleanup_claim_cannot_repeat.
Print Assumptions ManagedUpdate.watched_acquired_lease_has_exact_terminal_outcome.
Print Assumptions ManagedUpdate.watched_cleanup_outcome_cannot_repeat.
