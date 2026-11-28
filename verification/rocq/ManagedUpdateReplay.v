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

Definition Buckets := list (list nat).
Definition buckets_eq := list_eq_dec (list_eq_dec Nat.eq_dec).
Definition same_buckets before after := if buckets_eq before after then true else false.
Lemma same_buckets_exact before after : same_buckets before after = true <-> before = after.
Proof. unfold same_buckets. destruct (buckets_eq before after); intuition congruence. Qed.
Definition valid_buckets (providers : list nat) (groups : Buckets) :=
  D.nonempty providers && Nat.eqb (length providers) (length groups) && forallb D.unique_ids groups.

Inductive Phase := Running | Ready | Rejected | Shown | Retired | Finished.
Definition phase_eq (a b : Phase) : {a = b} + {a <> b}.
Proof. decide equality. Defined.

Record Draft := draft {
  captured_revision : nat;
  captured_tokens : Buckets;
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
  provider_generations : list nat;
  revision : nat;
  tokens : Buckets;
  closed : bool;
  published : option nat;
  drafts : D.Map Draft;
  used_calls : list nat
}.
Definition with_revision w rev ts :=
  watch (owner_generation w) (provider_generations w) rev ts (closed w) (published w) (drafts w) (used_calls w).
Definition with_drafts w items :=
  watch (owner_generation w) (provider_generations w) (revision w) (tokens w) (closed w)
    (published w) items (used_calls w).
Definition remember w id a := with_drafts w (D.put (drafts w) id a).
Definition with_pointer w pointer :=
  watch (owner_generation w) (provider_generations w) (revision w) (tokens w) (closed w)
    pointer (drafts w) (used_calls w).
Definition with_used_call w call :=
  watch (owner_generation w) (provider_generations w) (revision w) (tokens w) (closed w)
    (published w) (drafts w) (call :: used_calls w).
Definition close_watch w :=
  watch (owner_generation w) (provider_generations w) (revision w) (tokens w) true
    (published w) (drafts w) (used_calls w).
Definition current w a := negb (closed w) && Nat.eqb (captured_revision a) (revision w) &&
  same_buckets (captured_tokens a) (tokens w).
Definition points_to w id :=
  match published w with Some known => Nat.eqb known id | None => false end.

Inductive LeaseEvent := Start | Acquired | Refused | Prepared | Claim | Released | Leaked.
Definition lease_action ordinal event : S.Action :=
  match event with
  | Start => S.Start ordinal
  | Acquired => S.Acquired ordinal
  | Refused => S.Refused ordinal
  | Prepared => S.Prepare ordinal
  | Claim => S.Claim ordinal
  | Released => S.CompleteCleanup ordinal false
  | Leaked => S.CompleteCleanup ordinal true
  end.

Definition start_lease w a ordinal :=
  let '(prior, reserve) :=
    match lease a with
    | Some existing => (existing, S.ReserveLater ordinal)
    | None => (S.begin_attempt (provider_generations w), S.Reserve ordinal)
    end in
  let? reserved := (S.local_next prior reserve) in
  let? started := (S.local_next reserved (S.Start ordinal)) in
  Some (with_lease a (Some started)).

Definition update_lease a prior ordinal event :=
  option_map (fun l => with_lease a (Some l)) (S.local_next prior (lease_action ordinal event)).
Definition idle a := negb (D.nonempty (calls a)).
Definition lease_allowed w a event :=
  match event with
  | Start | Prepared => phase_is a Running && current w a
  | Acquired | Refused => phase_is a Running
  | Claim | Released | Leaked => phase_is a Retired && idle a
  end.
Definition lease_step w a ordinal event :=
  if lease_allowed w a event then
    match event with
    | Start => start_lease w a ordinal
    | _ =>
        let? prior := (lease a) in update_lease a prior ordinal event
    end
  else None.

Definition when_has_lease a (event : S.Action) :=
  match lease a with
  | None => Some a
  | Some prior => option_map (fun l => with_lease a (Some l)) (S.local_next prior event)
  end.
Definition lease_prepared a :=
  match lease a with
  | None => true
  | Some l => forallb (fun ticket => S.matches S.ticket_eq_dec ticket S.Prepared) (S.tickets l)
  end.
Definition lease_settled a :=
  match lease a with
  | None => true
  | Some l => forallb (fun ticket =>
      negb (S.matches S.ticket_eq_dec ticket (S.ResourceTicket I.Awaiting))) (S.tickets l)
  end.

Inductive DraftEvent :=
| Lease (ordinal : nat) (event : LeaseEvent)
| EndAttempt (successful : bool)
| Show (rev : nat)
| Retire
| Call (id : nat)
| Ack (id : nat)
| Finish.

Definition draft_step w id a (event : DraftEvent) :=
  match event with
  | Lease ordinal event => option_map (remember w id) (lease_step w a ordinal event)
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
| Register (id owner : nat) (providers : list nat) (tokens : Buckets)
| Revision (id revision : nat) (tokens : Buckets)
| Attempt (id revision draft : nat)
| DraftEventAt (id draft : nat) (event : DraftEvent)
| Close (id : nat)
| Complete.

Definition register_scalar id owner provider tokens := Register id owner [provider] [tokens].
Definition revision_scalar id revision tokens := Revision id revision [tokens].

Definition modify (s : State) id f :=
  let? w := (D.get s id) in
  let? later := (f w) in
  Some (D.put s id later).

Definition watch_settled w :=
  forallb (fun '(id, a) => phase_is a Finished ||
    (negb (closed w) && points_to w id && phase_is a Shown && idle a)) (drafts w).
Definition settled (s : State) := forallb (fun '(_, w) => watch_settled w) s.

(** An open watch still owes its current revision an attempt even when
    all earlier drafts have drained. A failed attempt may leave the last
    good output selected. *)
Definition current_watch_terminal (w : Watch) :=
  closed w || existsb (fun '(id, candidate) =>
    Nat.eqb (captured_revision candidate) (revision w) &&
    same_buckets (captured_tokens candidate) (tokens w) &&
    (phase_is candidate Finished ||
      (points_to w id && phase_is candidate Shown))) (drafts w).
Definition complete (s : State) :=
  settled s && forallb (fun '(_, w) => current_watch_terminal w) s.

Definition next (s : State) command :=
  match command with
  | Register id owner providers tokens =>
      D.guarded (negb (D.has s id) && valid_buckets providers tokens)
        (D.put s id (watch owner providers 0 tokens false None [] []))
  | Revision id rev new_tokens => modify s id (fun w =>
      D.guarded (negb (closed w) && Nat.eqb rev (S (revision w)) &&
        valid_buckets (provider_generations w) new_tokens && negb (same_buckets (tokens w) new_tokens))
        (with_revision w rev new_tokens))
  | Attempt id rev draft_id => modify s id (fun w =>
      D.guarded (negb (closed w) && Nat.eqb rev (revision w) && negb (D.has (drafts w) draft_id) &&
        negb (existsb (fun '(_, a) => Nat.eqb (captured_revision a) rev) (drafts w)))
        (remember w draft_id (draft rev (tokens w) Running None [])))
  | DraftEventAt id slot event => modify s id (fun w =>
      let? a := (D.get (drafts w) slot) in draft_step w slot a event)
  | Close id => modify s id (fun w => D.guarded (negb (closed w)) (close_watch w))
  | Complete => D.guarded (complete s) s
  end.

Definition replay_one s command :=
  match next s command with Some after => (true, after) | None => (false, s) end.

Theorem final_managed_open_watch_has_actual_current_revision_result s id w :
  complete s = true -> D.get s id = Some w -> closed w = false ->
  exists draft_id candidate, In (draft_id, candidate) (drafts w) /\
    captured_revision candidate = revision w /\ captured_tokens candidate = tokens w /\
    (phase candidate = Finished \/ (points_to w draft_id = true /\ phase candidate = Shown)).
Proof.
  intros Quiet At Open. unfold complete in Quiet. apply andb_true_iff in Quiet as [_ Watched].
  apply D.get_recorded in At. rewrite forallb_forall in Watched. specialize (Watched _ At).
  unfold current_watch_terminal in Watched. rewrite Open in Watched. cbn in Watched.
  apply existsb_exists in Watched as ([draft_id candidate] & Present & Exact).
  rewrite !andb_true_iff in Exact. destruct Exact as [[Revision Buckets] Done].
  apply Nat.eqb_eq in Revision. apply same_buckets_exact in Buckets.
  exists draft_id, candidate. do 3 (split; [assumption|]).
  apply orb_true_iff in Done as [Failed|Shown].
  - left. now apply phase_is_exact.
  - right. apply andb_true_iff in Shown as [Pointer Shown]. split; [exact Pointer|now apply phase_is_exact].
Qed.

Example unlaunched_open_watch_passes_old_settlement_but_not_final :
  let w := watch 0 [1; 2] 0 [[]; []] false None [] [] in
  settled [(0, w)] = true /\ complete [(0, w)] = false.
Proof. vm_compute. auto. Qed.

Example failed_latest_can_preserve_last_good_output_at_final :
  let older := draft 0 [[]; []] Shown None [] in
  let failure := draft 1 [[8]; []] Finished None [] in
  let w := watch 0 [1; 2] 1 [[8]; []] false (Some 0) [(0, older); (1, failure)] [] in
  complete [(0, w)] = true.
Proof. vm_compute. reflexivity. Qed.

Theorem accepted_completion_checks_exact_current_watch s after id w :
  next s Complete = Some after -> D.get s id = Some w -> closed w = false ->
  after = s /\ exists draft_id a, In (draft_id, a) (drafts w) /\
    captured_revision a = revision w /\ captured_tokens a = tokens w /\
    (phase a = Finished \/ (points_to w draft_id = true /\ phase a = Shown)).
Proof.
  cbn [next]. intros Accepted At Open. apply D.guarded_accept in Accepted as [Checked ->].
  split; [reflexivity|]. eapply final_managed_open_watch_has_actual_current_revision_result; eassumption.
Qed.

Lemma phase_test a p : phase_is a p = true -> phase a = p.
Proof. apply phase_is_exact. Qed.

Theorem current_is_exact_membership_and_revision w a :
  current w a = true <->
  closed w = false /\ captured_revision a = revision w /\ captured_tokens a = tokens w.
Proof.
  unfold current. rewrite !andb_true_iff, negb_true_iff, Nat.eqb_eq, same_buckets_exact. tauto.
Qed.

Theorem revision_is_fresh_and_frames_provider state id rev observed after :
  next state (Revision id rev observed) = Some after ->
  exists prior current,
    D.get state id = Some prior /\ D.get after id = Some current /\
    rev = S (revision prior) /\ revision current = rev /\
    owner_generation current = owner_generation prior /\ provider_generations current = provider_generations prior /\
    tokens current = observed /\ same_buckets (tokens prior) observed = false /\
    drafts current = drafts prior /\ published current = published prior.
Proof.
  cbn [next]. unfold modify.
  destruct (D.get state id) as [prior|] eqn:Earlier; [|discriminate].
  cbn [D.then_check]. unfold D.guarded.
  destruct (negb (closed prior) && (rev =? S (revision prior)) &&
    valid_buckets (provider_generations prior) observed && negb (same_buckets (tokens prior) observed)) eqn:Guard; [|discriminate].
  cbn [D.then_check]. intros [= <-]. rewrite !andb_true_iff in Guard.
  destruct Guard as [[[_ Rev] _] Changed]. apply Nat.eqb_eq in Rev. apply negb_true_iff in Changed.
  exists prior, (with_revision prior rev observed). rewrite D.get_put_same.
  repeat split; assumption || reflexivity.
Qed.

Theorem valid_buckets_have_exact_arity_and_per_bucket_uniqueness providers groups :
  valid_buckets providers groups = true <->
  providers <> [] /\ length providers = length groups /\ Forall (@NoDup nat) groups.
Proof.
  unfold valid_buckets.
  rewrite !andb_true_iff, Nat.eqb_eq.
  assert (ForallSpec : forallb D.unique_ids groups = true <-> Forall (@NoDup nat) groups).
  { rewrite forallb_forall, Forall_forall.
    split; intros Each group Member.
    - apply D.unique_ids_spec. now apply Each.
    - apply D.unique_ids_spec. now apply Each. }
  rewrite ForallSpec. destruct providers; cbn [D.nonempty]; intuition discriminate.
Qed.

Theorem accepted_watch_revision_preserves_provider_shape state id rev groups after :
  next state (Revision id rev groups) = Some after ->
  exists w,
    D.get state id = Some w /\
    length (provider_generations w) = length groups /\ Forall (@NoDup nat) groups.
Proof.
  cbn [next]. unfold modify.
  destruct (D.get state id) as [w|] eqn:At; [|discriminate].
  cbn [D.then_check].
  destruct (negb (closed w) && (rev =? S (revision w)) &&
      valid_buckets (provider_generations w) groups && negb (same_buckets (tokens w) groups)) eqn:Guard;
    [|discriminate].
  intros _. rewrite !andb_true_iff in Guard. destruct Guard as [[[_ _] Dimensions] _].
  apply valid_buckets_have_exact_arity_and_per_bucket_uniqueness in Dimensions as [_ Dimensions].
  exists w; split; [reflexivity|exact Dimensions].
Qed.


Lemma update_lease_projects a prior ordinal event after :
  update_lease a prior ordinal event = Some after ->
  exists later, lease after = Some later /\ S.local_step prior (lease_action ordinal event) later.
Proof.
  unfold update_lease. destruct (S.local_next prior (lease_action ordinal event)) eqn:Step; [|discriminate].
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
  captured_tokens a = tokens w.
Proof.
  intros H. apply show_checks_readiness in H as (ReadyState & Current & Rev & Pointer & _).
  apply current_is_exact_membership_and_revision in Current as (Open & Stamp & Current).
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

Theorem admitted_call_blocks_claim_and_finish w id a call ordinal :
  In call (calls a) ->
  draft_step w id a (Lease ordinal Claim) = None /\ draft_step w id a Finish = None.
Proof.
  intros Held. assert (idle a = false) as Busy.
  { unfold idle. destruct (calls a); [contradiction|reflexivity]. }
  split.
  - cbn [draft_step]. unfold lease_step. cbn [lease_allowed]. now rewrite Busy, andb_false_r.
  - cbn [draft_step]. now rewrite Busy, andb_false_r.
Qed.

Theorem lease_cannot_prepare_after_watch_revoked w a ordinal :
  closed w = true -> lease_step w a ordinal Prepared = None.
Proof.
  intros Closed. unfold lease_step, lease_allowed, current. rewrite Closed.
  destruct (phase_is a Running); reflexivity.
Qed.

Theorem late_acquisition_preserves_exact_compensator w a ordinal before :
  phase a = Running -> lease a = Some before ->
  S.phase before = S.Starting ->
  nth_error (S.tickets before) ordinal = Some (S.ResourceTicket I.Awaiting) ->
  exists after, lease_step w a ordinal Acquired = Some after /\
    exists ledger, lease after = Some ledger /\
      nth_error (S.tickets ledger) ordinal = Some (S.ResourceTicket I.Owned).
Proof.
  intros RunningState Prior StartingState Awaiting.
  apply phase_is_exact in RunningState. unfold lease_step. cbn [lease_allowed].
  rewrite Prior, RunningState. cbn [D.then_check].
  assert (S.settling before) as Settles by (left; exact StartingState).
  pose proof (S.acquired before ordinal Settles Awaiting) as AcquiredStep.
  apply S.local_next_complete in AcquiredStep. unfold update_lease. cbn [lease_action]. rewrite AcquiredStep.
  eexists. split; [reflexivity|]. eexists. split; [reflexivity|].
  eapply I.replace_at_same. exact Awaiting.
Qed.

Theorem attempt_end_refuses_any_pending_lease w id a success before ordinal :
  lease a = Some before ->
  nth_error (S.tickets before) ordinal = Some (S.ResourceTicket I.Awaiting) ->
  draft_step w id a (EndAttempt success) = None.
Proof.
  intros Lease Awaiting. destruct (draft_step w id a (EndAttempt success)) as [after|] eqn:End;
    [|reflexivity].
  cbn [draft_step] in End. apply D.guarded_accept in End as [Guard _].
  rewrite !andb_true_iff in Guard. destruct Guard as [[_ All] _].
  unfold lease_settled in All. rewrite Lease in All. apply nth_error_In in Awaiting.
  rewrite forallb_forall in All. specialize (All _ Awaiting). discriminate.
Qed.

Theorem successful_attempt_end_requires_all_leases_prepared w id a before after :
  lease a = Some before ->
  draft_step w id a (EndAttempt true) = Some after ->
  S.prepared (S.tickets before).
Proof.
  intros At End. cbn [draft_step negb orb] in End.
  apply D.guarded_accept in End as [Guard _].
  rewrite !andb_true_iff in Guard. destruct Guard as [[_ _] [_ PreparedAll]].
  unfold lease_prepared in PreparedAll. rewrite At in PreparedAll. now apply S.preparedb_spec.
Qed.

Theorem valid_first_lease_starts_at_zero w a ordinal after :
  lease a = None -> lease_step w a ordinal Start = Some after ->
  ordinal = 0 /\
  exists reserved started,
    S.local_step (S.begin_attempt (provider_generations w)) (S.Reserve ordinal) reserved /\
    S.local_step reserved (S.Start ordinal) started /\ lease after = Some started.
Proof.
  intros Empty. unfold lease_step. destruct (lease_allowed _ _ _); [|discriminate].
  unfold start_lease. rewrite Empty.
  set (before := S.begin_attempt (provider_generations w)).
  destruct (S.local_next before (S.Reserve ordinal)) as [reserve|] eqn:Reserved; [|discriminate].
  cbn [D.then_check]. destruct (S.local_next reserve (S.Start ordinal)) as [started|] eqn:Started; [|discriminate].
  cbn [D.then_check]. intros [= <-].
  apply S.local_next_sound in Reserved, Started.
  split; [inversion Reserved; reflexivity|]. exists reserve, started. auto.
Qed.

Theorem valid_later_lease_starts_at_next_dense_ordinal w a ordinal after prior :
  lease a = Some prior -> lease_step w a ordinal Start = Some after ->
  exists reserved started,
    ordinal = length (S.tickets prior) /\ S.prepared (S.tickets prior) /\
    S.local_step prior (S.ReserveLater ordinal) reserved /\
    S.local_step reserved (S.Start ordinal) started /\ lease after = Some started.
Proof.
  intros Ledger. unfold lease_step. destruct (lease_allowed _ _ _); [|discriminate].
  unfold start_lease. rewrite Ledger.
  destruct (S.local_next prior (S.ReserveLater ordinal)) as [reserve|] eqn:Reserved; [|discriminate].
  cbn [D.then_check]. destruct (S.local_next reserve (S.Start ordinal)) as [started|] eqn:Started; [|discriminate].
  cbn [D.then_check]. intros [= <-].
  apply S.local_next_sound in Reserved, Started.
  assert (ordinal = length (S.tickets prior) /\ S.prepared (S.tickets prior)) as Allocation by
    (inversion Reserved; auto).
  exists reserve, started. tauto.
Qed.

Definition lease_actions ordinal event :=
  match event with
  | Start => [S.ReserveLater ordinal; S.Start ordinal]
  | _ => [lease_action ordinal event]
  end.

Definition edit_actions event : list S.Action :=
  match event with
  | Lease ordinal event => lease_actions ordinal event
  | Show _ => [S.Publish]
  | Retire => [S.Close]
  | Finish => [S.Dispose]
  | _ => []
  end.

Lemma lease_execution_app s left middle right final :
  S.local_execution s left middle -> S.local_execution middle right final ->
  S.local_execution s (left ++ right) final.
Proof. intros First Last. induction First; cbn [app]; [exact Last|]. econstructor; eauto. Qed.

Lemma single_lease_action s action after :
  S.local_step s action after -> S.local_execution s [action] after.
Proof. intro At. econstructor; [exact At|constructor]. Qed.

Lemma existing_lease_event_projection w a ordinal event after prior :
  lease a = Some prior -> lease_step w a ordinal event = Some after ->
  exists later, lease after = Some later /\ S.local_execution prior (lease_actions ordinal event) later.
Proof.
  intros At Step.
  destruct event; try solve [
    unfold lease_step in Step;
    match type of Step with context [lease_allowed ?w ?a ?e] =>
      destruct (lease_allowed w a e) eqn:Allowed end; try discriminate;
    rewrite At in Step; cbn [D.then_check] in Step;
    destruct (update_lease a prior ordinal _) as [later|] eqn:Actual; try discriminate;
    inversion Step; subst;
    apply update_lease_projects in Actual as (result & Added & Effect);
    exists result; split; [exact Added|now apply single_lease_action]].
  destruct (valid_later_lease_starts_at_next_dense_ordinal _ _ _ _ _ At Step)
    as (reserved & started & _ & _ & Reserve & Start & Stored).
  exists started. split; [exact Stored|].
  econstructor; [exact Reserve|now apply single_lease_action].
Qed.

Theorem lease_claim_waits_for_later_ordinals w a ordinal prior after :
  lease a = Some prior -> lease_step w a ordinal Claim = Some after ->
  phase a = Retired /\ calls a = [] /\
  Forall S.terminal (skipn (S ordinal) (S.tickets prior)).
Proof.
  intros At ClaimStep.
  assert (Ready : phase a = Retired /\ calls a = []).
  { unfold lease_step in ClaimStep. cbn [lease_allowed] in ClaimStep.
    destruct (phase_is a Retired && idle a) eqn:Guard; [|discriminate].
    apply andb_true_iff in Guard as [RetiredPhase Idle]. split; [now apply phase_test|].
    unfold idle in Idle. now destruct (calls a). }
  destruct (existing_lease_event_projection _ _ _ _ _ _ At ClaimStep) as (later & _ & Projected).
  inversion Projected as [|s middle final action rest Took Tail]; subst.
  apply S.claiming_cleanup_is_lifo in Took as [All _]. tauto.
Qed.

Lemma optional_lease_execution a prior action after :
  lease a = Some prior -> when_has_lease a action = Some after ->
  exists later, lease after = Some later /\ S.local_execution prior [action] later.
Proof.
  intros Before Step. destruct (optional_lease_projects _ _ _ _ Before Step) as (later & At & Edit).
  exists later. split; [exact At|now apply single_lease_action].
Qed.

Lemma draft_step_records_exact_ledger_edit w id a event later :
  draft_step w id a event = Some later ->
  exists after, drafts later = D.put (drafts w) id after /\
    forall prior, lease a = Some prior ->
    exists current, lease after = Some current /\ S.local_execution prior (edit_actions event) current.
Proof.
  destruct event as [ordinal ev|successful|rev| |call|call|]; cbn [draft_step].
  - destruct (lease_step w a ordinal ev) as [changed|] eqn:Lease; [|discriminate].
    cbn [option_map]. intros [= <-]. exists changed. split; [reflexivity|].
    intros prior Before. exact (existing_lease_event_projection _ _ _ _ _ _ Before Lease).
  - intros Done. apply D.guarded_accept in Done as [_ ->].
    eexists. split; [reflexivity|]. intros prior At. exists prior; split; [exact At|constructor].
  - destruct (phase_is a Ready && current w a && (rev =? revision w)); [|discriminate].
    destruct (when_has_lease a S.Publish) as [shown|] eqn:Show; [|discriminate].
    cbn [D.then_check]. intros [= <-]. eexists. split; [reflexivity|].
    intros prior Before. exact (optional_lease_execution _ _ _ _ Before Show).
  - destruct (phase_is a Rejected || (phase_is a Ready && negb (current w a)) ||
      (phase_is a Shown && (closed w || negb (points_to w id)))); [|discriminate].
    destruct (when_has_lease a S.Close) as [retired|] eqn:Retire; [|discriminate].
    cbn [D.then_check]. destruct (points_to w id); intros [= <-]; eexists; split; try reflexivity;
      intros prior Before; exact (optional_lease_execution _ _ _ _ Before Retire).
  - intros Called. apply D.guarded_accept in Called as [_ ->].
    eexists. split; [reflexivity|]. intros prior At. exists prior; split; [exact At|constructor].
  - intros Acknowledged. apply D.guarded_accept in Acknowledged as [_ ->].
    eexists. split; [reflexivity|]. intros prior At. exists prior; split; [exact At|constructor].
  - destruct (phase_is a Retired && idle a); [|discriminate].
    destruct (when_has_lease a S.Dispose) as [finished|] eqn:Finish; [|discriminate].
    cbn [D.then_check]. intros [= <-]. eexists. split; [reflexivity|].
    intros prior Before. exact (optional_lease_execution _ _ _ _ Before Finish).
Qed.

Definition ledger_of s watch id :=
  let? known := (D.get s watch) in
  let? a := (D.get (drafts known) id) in
  lease a.
Definition command_action subject slot command :=
  match command with
  | DraftEventAt target target_slot event =>
      if Nat.eqb subject target && Nat.eqb slot target_slot then edit_actions event else []
  | _ => []
  end.

Lemma ledger_draft_step w id a event later slot prior :
  D.get (drafts w) id = Some a ->
  (let? d := (D.get (drafts w) slot) in lease d) = Some prior ->
  draft_step w id a event = Some later ->
  exists current, (let? d := (D.get (drafts later) slot) in lease d) = Some current /\
    S.local_execution prior (if Nat.eqb slot id then edit_actions event else []) current.
Proof.
  intros At Prior Step. destruct (draft_step_records_exact_ledger_edit _ _ _ _ _ Step) as (d & Drafts & Project).
  rewrite Drafts. destruct (Nat.eq_dec slot id) as [->|Other].
  - rewrite Nat.eqb_refl, At in *. rewrite D.get_put_same. cbn [D.then_check] in Prior |- *.
    now apply Project.
  - apply Nat.eqb_neq in Other as Different. rewrite Different.
    rewrite B.get_put_other by congruence.
    exists prior; split; [exact Prior|constructor].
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
    S.local_execution prior (command_action subject slot command) current.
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
    + rewrite ledger_of_other_watch by exact Other. exists prior; split; [assumption|constructor].
  - apply modify_checks_watch in Accepted as (known & later & Known & Edit & ->).
    destruct (Nat.eq_dec subject target) as [->|Other].
    + rewrite Subject in Known. injection Known as <-.
      apply D.guarded_accept in Edit as [_ ->].
      rewrite ledger_of_updated_watch. exists prior; split; [assumption|constructor].
    + rewrite ledger_of_other_watch by exact Other. exists prior; split; [assumption|constructor].
  - apply modify_checks_watch in Accepted as (known & later & Known & Edit & ->).
    destruct (Nat.eq_dec subject target) as [->|Other].
    + rewrite Subject in Known. injection Known as <-.
      apply D.guarded_accept in Edit as [Guard ->]. rewrite !andb_true_iff in Guard.
      destruct Guard as [[[_ _] Fresh] _].
      rewrite ledger_of_updated_watch. unfold draft_ledger, remember, with_drafts; cbn [drafts].
      destruct (Nat.eq_dec slot id) as [->|Other].
      * unfold draft_ledger in Slot. unfold D.has in Fresh.
        now destruct (D.get (drafts w) id).
      * rewrite B.get_put_other by congruence. exists prior; split; [assumption|constructor].
    + rewrite ledger_of_other_watch by exact Other. exists prior; split; [assumption|constructor].
  - apply modify_checks_watch in Accepted as (known & later & Known & Edit & ->).
    destruct (Nat.eq_dec subject target) as [->|Other].
    + rewrite Subject in Known. injection Known as <-.
      destruct (D.get (drafts w) id) as [entry|] eqn:Entry; [|discriminate].
      rewrite ledger_of_updated_watch, Nat.eqb_refl. cbn [andb D.then_check] in Edit |- *.
      exact (ledger_draft_step w id entry event later slot prior Entry Slot Edit).
    + apply Nat.eqb_neq in Other as Different. rewrite Different, ledger_of_other_watch by exact Other.
      exists prior; split; [assumption|constructor].
  - apply modify_checks_watch in Accepted as (known & later & Known & Edit & ->).
    destruct (Nat.eq_dec subject target) as [->|Other].
    + rewrite Subject in Known. injection Known as <-.
      apply D.guarded_accept in Edit as [_ ->].
      rewrite ledger_of_updated_watch. exists prior; split; [assumption|constructor].
    + rewrite ledger_of_other_watch by exact Other. exists prior; split; [assumption|constructor].
  - apply D.guarded_accept in Accepted as [_ ->]. exists prior; split; [assumption|constructor].
Qed.

Fixpoint run s commands :=
  match commands with
  | [] => Some s
  | command :: tail =>
      let? after := (next s command) in run after tail
  end.
Definition lease_word subject slot commands := flat_map (command_action subject slot) commands.

Theorem watched_trace_projects_owned_startup_lease s commands after subject slot prior :
  ledger_of s subject slot = Some prior -> run s commands = Some after ->
  exists later, ledger_of after subject slot = Some later /\
    S.local_execution prior (lease_word subject slot commands) later.
Proof.
  revert s prior. induction commands as [|command rest IH]; intros s prior At Accepted;
    cbn [run lease_word flat_map] in *.
  - inversion Accepted; subst after. exists prior. split; [exact At|constructor].
  - destruct (next s command) as [middle|] eqn:Step; [|discriminate].
    cbn [D.then_check] in Accepted.
    destruct (accepted_step_projects_existing_lease _ _ _ _ _ _ At Step) as (during & Ledger & Edit).
    destruct (IH _ _ Ledger Accepted) as (later & Located & Tail).
    exists later; split; [exact Located|eapply lease_execution_app; eassumption].
Qed.

Theorem accepted_first_lease_starts_an_actual_startup_ledger s id slot ordinal w a after :
  D.get s id = Some w -> D.get (drafts w) slot = Some a -> lease a = None ->
  next s (DraftEventAt id slot (Lease ordinal Start)) = Some after ->
  ordinal = 0 /\ exists started, ledger_of after id slot = Some started /\
    S.local_execution (S.begin_attempt (provider_generations w)) [S.Reserve ordinal; S.Start ordinal] started.
Proof.
  intros Watch Draft Empty Step. cbn [next] in Step.
  apply modify_checks_watch in Step as (known & later & OnWatch & Edited & ->).
  rewrite Watch in OnWatch. injection OnWatch as <-.
  rewrite Draft in Edited. cbn [D.then_check draft_step] in Edited.
  destruct (lease_step w a ordinal Start) as [started|] eqn:Started; [|discriminate].
  cbn [option_map] in Edited. inversion Edited; subst later.
  destruct (valid_first_lease_starts_at_zero _ _ _ _ Empty Started)
    as (Zero & reserved & l & Reserve & Start & At).
  split; [exact Zero|]. exists l.
  rewrite ledger_of_updated_watch. unfold draft_ledger. cbn [remember with_drafts drafts].
  rewrite D.get_put_same. split; [exact At|].
  econstructor; [exact Reserve|now apply single_lease_action].
Qed.

Lemma command_projects_one_lease_step s command after id slot prior action :
  command_action id slot command = [action] ->
  ledger_of s id slot = Some prior -> next s command = Some after ->
  exists later, ledger_of after id slot = Some later /\ S.local_step prior action later.
Proof.
  intros Projection At Accepted.
  destruct (accepted_step_projects_existing_lease _ _ _ _ _ _ At Accepted) as (later & Stored & Taken).
  rewrite Projection in Taken. inversion Taken as [|s0 middle final effect rest Head Tail]; subst.
  inversion Tail; subst. exists later; auto.
Qed.

Lemma addressed_lease_projects_one_action id slot ordinal event :
  event <> Start ->
  command_action id slot (DraftEventAt id slot (Lease ordinal event)) = [lease_action ordinal event].
Proof.
  intro Action. cbn [command_action]. rewrite !Nat.eqb_refl. cbn [andb edit_actions].
  destruct event; try reflexivity; contradiction.
Qed.

Theorem watched_cleanup_claim_cannot_repeat s claimed middle after id slot ordinal prior commands :
  ledger_of s id slot = Some prior ->
  next s (DraftEventAt id slot (Lease ordinal Claim)) = Some claimed ->
  run claimed commands = Some middle ->
  next middle (DraftEventAt id slot (Lease ordinal Claim)) = Some after -> False.
Proof.
  intros At First Rest Again.
  assert (Projection : command_action id slot (DraftEventAt id slot (Lease ordinal Claim)) = [S.Claim ordinal]).
  { apply addressed_lease_projects_one_action. discriminate. }
  destruct (command_projects_one_lease_step _ _ _ _ _ _ _ Projection At First)
    as (claim & Here & Hold).
  destruct (watched_trace_projects_owned_startup_lease _ _ _ _ _ _ Here Rest) as (later & There & Word).
  destruct (command_projects_one_lease_step _ _ _ _ _ _ _ Projection There Again)
    as (impossible & _ & Replay).
  exact (S.cleanup_claim_is_one_shot _ _ _ _ _ _ Hold Word Replay).
Qed.

Theorem watched_acquired_lease_has_exact_terminal_outcome s acquired drained disposed id slot ordinal pending commands :
  ledger_of s id slot = Some pending ->
  next s (DraftEventAt id slot (Lease ordinal Acquired)) = Some acquired ->
  run acquired commands = Some drained ->
  next drained (DraftEventAt id slot Finish) = Some disposed ->
  exists result, ledger_of disposed id slot = Some result /\
    (nth_error (S.tickets result) ordinal = Some (S.ResourceTicket I.Released) \/
     nth_error (S.tickets result) ordinal = Some (S.ResourceTicket I.Leaked)).
Proof.
  intros At Acquire Commands Done.
  assert (Projection : command_action id slot (DraftEventAt id slot (Lease ordinal Acquired)) = [S.Acquired ordinal]).
  { apply addressed_lease_projects_one_action. discriminate. }
  assert (FinishProjection : command_action id slot (DraftEventAt id slot Finish) = [S.Dispose]).
  { cbn [command_action]. now rewrite !Nat.eqb_refl. }
  destruct (command_projects_one_lease_step _ _ _ _ _ _ _ Projection At Acquire)
    as (owned & Owned & Step).
  destruct (watched_trace_projects_owned_startup_lease _ _ _ _ _ _ Owned Commands)
    as (closing & Closed & Trace).
  destruct (command_projects_one_lease_step _ _ _ _ _ _ _ FinishProjection Closed Done)
    as (result & Result & Disposed).
  exists result; split; [exact Result|].
  exact (S.acquired_ticket_has_disposal_outcome _ _ _ _ _ _ Step Trace Disposed).
Qed.

Theorem watched_cleanup_outcome_cannot_repeat
    s finished middle after id slot ordinal prior (first second : bool) commands :
  ledger_of s id slot = Some prior ->
  next s (DraftEventAt id slot (Lease ordinal (if first then Leaked else Released))) = Some finished ->
  run finished commands = Some middle ->
  next middle (DraftEventAt id slot (Lease ordinal (if second then Leaked else Released))) = Some after -> False.
Proof.
  intros At First Rest Again.
  assert (Projection : forall outcome : bool,
    command_action id slot (DraftEventAt id slot (Lease ordinal (if outcome then Leaked else Released))) =
    [S.CompleteCleanup ordinal outcome]).
  { intro outcome. destruct outcome; apply addressed_lease_projects_one_action; discriminate. }
  destruct (command_projects_one_lease_step _ _ _ _ _ _ _ (Projection first) At First)
    as (terminal & Here & Hold).
  assert (Marked : nth_error (S.tickets terminal) ordinal =
    Some (S.ResourceTicket (if first then I.Leaked else I.Released))).
  { inversion Hold; subst. eapply I.replace_at_same; eassumption. }
  destruct (watched_trace_projects_owned_startup_lease _ _ _ _ _ _ Here Rest)
    as (later & There & Word).
  destruct (S.local_execution_preserves_ticket_rank _ _ _ _ _ Word Marked)
    as (phase & Slot & Rank).
  destruct (command_projects_one_lease_step _ _ _ _ _ _ _ (Projection second) There Again)
    as (impossible & _ & Replay).
  inversion Replay; subst.
  assert (phase = S.ResourceTicket I.Releasing) by congruence.
  subst phase. now destruct first; cbn [S.ticket_rank] in Rank; lia.
Qed.

Theorem accepted_foreign_draft_lease_preserves_existing_ledger
    s after id slot foreign_id foreign_slot ordinal event prior :
  (id <> foreign_id \/ slot <> foreign_slot) ->
  ledger_of s id slot = Some prior ->
  next s (DraftEventAt foreign_id foreign_slot (Lease ordinal event)) = Some after ->
  ledger_of after id slot = Some prior.
Proof.
  intros Other At Took.
  destruct (accepted_step_projects_existing_lease _ _ _ _ _ _ At Took)
    as (current & Stored & Projected).
  assert ((id =? foreign_id) && (slot =? foreign_slot) = false) as Different.
  { destruct Other as [Watch|Draft]; apply Nat.eqb_neq in Watch || apply Nat.eqb_neq in Draft;
      now rewrite ?Watch, ?Draft, ?andb_false_r. }
  cbn [command_action] in Projected. rewrite Different in Projected.
  inversion Projected; subst. exact Stored.
Qed.


Module OrdinalWitness.
Definition draft_event draft action := DraftEventAt 0 draft action.
Definition issue draft ordinal event := draft_event draft (Lease ordinal event).
Definition acquire draft ordinal :=
  [issue draft ordinal Start; issue draft ordinal Acquired; issue draft ordinal Prepared].
Definition published_and_pinned :=
  [register_scalar 0 9 10 []; Attempt 0 0 0] ++ acquire 0 0 ++ acquire 0 1 ++
  [draft_event 0 (EndAttempt true); draft_event 0 (Show 0); draft_event 0 (Call 88)].
Definition replacing_with_pending :=
  [revision_scalar 0 1 [4]; Attempt 0 1 1] ++ acquire 1 0 ++ [issue 1 1 Start].
Definition supersede :=
  [revision_scalar 0 2 []; Attempt 0 2 2; draft_event 2 (EndAttempt true);
   draft_event 2 (Show 2); draft_event 0 Retire].
Definition before_late := run initial (published_and_pinned ++ replacing_with_pending ++ supersede).
Definition after_late := D.then_check before_late (fun s => next s (issue 1 1 Acquired)).
Definition after_retire := D.then_check after_late
  (fun s => run s [draft_event 1 (EndAttempt false); draft_event 1 Retire]).
Definition drained_other := D.then_check after_retire
  (fun s => run s [issue 1 1 Claim; issue 1 1 Leaked;
    issue 1 0 Claim; issue 1 0 Leaked; draft_event 1 Finish]).
Definition all_done := D.then_check drained_other
  (fun s => run s [draft_event 0 (Ack 88); issue 0 1 Claim; issue 0 1 Released;
    issue 0 0 Claim; issue 0 0 Released; draft_event 0 Finish;
    Close 0; draft_event 2 Retire; draft_event 2 Finish; Complete]).
Definition accepts possible command :=
  match D.then_check possible (fun s => next s command) with
  | None => false | Some _ => true
  end.
Definition tickets possible draft :=
  D.then_check possible (fun s => option_map S.tickets (ledger_of s 0 draft)).

Theorem stale_second_lease_drains_lifo_while_another_draft_remains_pinned :
  accepts before_late (draft_event 1 (EndAttempt false)) = false /\
  accepts before_late (issue 1 1 Acquired) = true /\
  accepts after_late (issue 1 1 Prepared) = false /\
  accepts after_late (issue 1 1 Claim) = false /\
  accepts after_retire (issue 1 0 Claim) = false /\
  accepts after_retire (issue 1 1 Claim) = true /\
  accepts drained_other (issue 0 1 Claim) = false /\
  tickets all_done 1 = Some [S.ResourceTicket I.Leaked; S.ResourceTicket I.Leaked] /\
  tickets all_done 0 = Some [S.ResourceTicket I.Released; S.ResourceTicket I.Released].
Proof. vm_compute. repeat split. Qed.
End OrdinalWitness.


End ManagedUpdate.

From Stdlib Require Extraction ExtrOcamlBasic ExtrOcamlNatInt.
Extraction Language OCaml.
Set Extraction Output Directory ".".
Extraction "managed_update_reference.ml" ManagedUpdate.initial ManagedUpdate.replay_one.

Print Assumptions ManagedUpdate.accepted_completion_checks_exact_current_watch.
Print Assumptions ManagedUpdate.current_is_exact_membership_and_revision.
Print Assumptions ManagedUpdate.revision_is_fresh_and_frames_provider.
Print Assumptions ManagedUpdate.publish_uses_current_fixed_capture_and_switches_pointer.
Print Assumptions ManagedUpdate.same_membership_does_not_revalidate_a_stale_revision.
Print Assumptions ManagedUpdate.accepted_call_pins_only_the_open_current_pointer.
Print Assumptions ManagedUpdate.admitted_call_blocks_claim_and_finish.
Print Assumptions ManagedUpdate.late_acquisition_preserves_exact_compensator.
Print Assumptions ManagedUpdate.watched_trace_projects_owned_startup_lease.

Print Assumptions ManagedUpdate.attempt_end_refuses_any_pending_lease.
Print Assumptions ManagedUpdate.successful_attempt_end_requires_all_leases_prepared.
Print Assumptions ManagedUpdate.valid_first_lease_starts_at_zero.
Print Assumptions ManagedUpdate.valid_later_lease_starts_at_next_dense_ordinal.
Print Assumptions ManagedUpdate.accepted_first_lease_starts_an_actual_startup_ledger.
Print Assumptions ManagedUpdate.lease_claim_waits_for_later_ordinals.
Print Assumptions ManagedUpdate.watched_cleanup_claim_cannot_repeat.
Print Assumptions ManagedUpdate.watched_acquired_lease_has_exact_terminal_outcome.
Print Assumptions ManagedUpdate.watched_cleanup_outcome_cannot_repeat.
Print Assumptions ManagedUpdate.accepted_foreign_draft_lease_preserves_existing_ledger.
Print Assumptions ManagedUpdate.OrdinalWitness.stale_second_lease_drains_lifo_while_another_draft_remains_pinned.

Print Assumptions ManagedUpdate.valid_buckets_have_exact_arity_and_per_bucket_uniqueness.
Print Assumptions ManagedUpdate.accepted_watch_revision_preserves_provider_shape.
