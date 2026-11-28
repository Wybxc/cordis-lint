(** Observable lifetime of a staged provider startup. The ledger shares
    the invocation resource phases and distinguishes reservations, driver
    starts and successful preparation for publication. *)
From Stdlib Require Import List Bool PeanoNat Lia.
From Cordis Require Import Service Calculus.
From CordisErr Require Import Resource.
Require Import InvocationLifetime.
Import ListNotations.

Module Startup.

Inductive Phase := Reserving | Starting | Published | Closing | Disposed.
Inductive Ticket := Reserved | ResourceTicket (resource : Invocation.ResourcePhase) | Prepared.

Record Attempt := attempt {
  dependencies : list nat;
  phase : Phase;
  tickets : list Ticket
}.

Definition begin_attempt deps := attempt deps Reserving [].
Definition with_tickets s ts := attempt (dependencies s) (phase s) ts.
Definition with_phase s p := attempt (dependencies s) p (tickets s).
Definition mark s t v := with_tickets s (Invocation.replace_at t v (tickets s)).

Definition may_start s := phase s = Reserving \/ phase s = Starting.
Definition settling s := phase s = Starting \/ phase s = Closing.
Definition may_close s := may_start s \/ phase s = Published.
Definition terminal slot :=
  match slot with
  | Reserved => True
  | ResourceTicket r => Invocation.terminal_resource r
  | Prepared => False
  end.
Definition claimable slot := slot = ResourceTicket Invocation.Owned \/ slot = Prepared.
Definition prepared slots := Forall (fun slot => slot = Prepared) slots.

Inductive Action :=
| Reserve (ticket : nat)
| ReserveLater (ticket : nat)
| Start (ticket : nat)
| Acquired (ticket : nat)
| Refused (ticket : nat)
| Prepare (ticket : nat)
| Claim (ticket : nat)
| CompleteCleanup (ticket : nat) (leaked : bool)
| Publish
| Close
| Dispose.

Inductive local_step : Attempt -> Action -> Attempt -> Prop :=
| reserve s :
    phase s = Reserving ->
    local_step s (Reserve (length (tickets s))) (with_tickets s (tickets s ++ [Reserved]))
| reserve_later s :
    phase s = Starting -> prepared (tickets s) ->
    local_step s (ReserveLater (length (tickets s))) (with_tickets s (tickets s ++ [Reserved]))
| start s t :
    may_start s -> nth_error (tickets s) t = Some Reserved ->
    prepared (firstn t (tickets s)) ->
    local_step s (Start t) (with_phase (mark s t (ResourceTicket Invocation.Awaiting)) Starting)
| acquired s t :
    settling s -> nth_error (tickets s) t = Some (ResourceTicket Invocation.Awaiting) ->
    local_step s (Acquired t) (mark s t (ResourceTicket Invocation.Owned))
| refused s t :
    settling s -> nth_error (tickets s) t = Some (ResourceTicket Invocation.Awaiting) ->
    local_step s (Refused t) (mark s t (ResourceTicket Invocation.Refused))
| prepare s t :
    phase s = Starting -> nth_error (tickets s) t = Some (ResourceTicket Invocation.Owned) ->
    local_step s (Prepare t) (mark s t Prepared)
| claim s t slot :
    phase s = Closing -> nth_error (tickets s) t = Some slot -> claimable slot ->
    Forall terminal (skipn (S t) (tickets s)) ->
    local_step s (Claim t) (mark s t (ResourceTicket Invocation.Releasing))
| complete_cleanup s t leaked :
    phase s = Closing -> nth_error (tickets s) t = Some (ResourceTicket Invocation.Releasing) ->
    local_step s (CompleteCleanup t leaked)
      (mark s t (ResourceTicket (if leaked then Invocation.Leaked else Invocation.Released)))
| publish s :
    phase s = Starting -> tickets s <> [] -> prepared (tickets s) ->
    local_step s Publish (with_phase s Published)
| close s :
    may_close s -> local_step s Close (with_phase s Closing)
| dispose s :
    phase s = Closing -> Forall terminal (tickets s) ->
    local_step s Dispose (with_phase s Disposed).

Definition phase_eq_dec (a b : Phase) : {a = b} + {a <> b}.
Proof. decide equality. Defined.
Definition resource_eq_dec (a b : Invocation.ResourcePhase) : {a = b} + {a <> b}.
Proof. decide equality. Defined.
Definition ticket_eq_dec (a b : Ticket) : {a = b} + {a <> b}.
Proof. decide equality; apply resource_eq_dec. Defined.

Definition matches {A} (eq_dec : forall a b : A, {a = b} + {a <> b}) a b :=
  if eq_dec a b then true else false.
Lemma matches_spec {A} eq_dec (a b : A) :
  matches eq_dec a b = true <-> a = b.
Proof. unfold matches. destruct (eq_dec a b); intuition discriminate. Qed.

Definition phase_is s p := matches phase_eq_dec (phase s) p.
Lemma phase_is_spec s p : phase_is s p = true <-> phase s = p.
Proof. apply matches_spec. Qed.

Definition ticket_is s t item :=
  match nth_error (tickets s) t with Some actual => matches ticket_eq_dec actual item | None => false end.
Lemma ticket_is_spec s t item :
  ticket_is s t item = true <-> nth_error (tickets s) t = Some item.
Proof.
  unfold ticket_is. destruct (nth_error (tickets s) t); [rewrite matches_spec|]; intuition congruence.
Qed.

Definition may_startb s := phase_is s Reserving || phase_is s Starting.
Definition settlingb s := phase_is s Starting || phase_is s Closing.
Definition may_closeb s := may_startb s || phase_is s Published.
Lemma may_startb_spec s : may_startb s = true <-> may_start s.
Proof. unfold may_startb, may_start; now rewrite orb_true_iff, !phase_is_spec. Qed.
Lemma settlingb_spec s : settlingb s = true <-> settling s.
Proof. unfold settlingb, settling; now rewrite orb_true_iff, !phase_is_spec. Qed.
Lemma may_closeb_spec s : may_closeb s = true <-> may_close s.
Proof. unfold may_closeb, may_close; now rewrite orb_true_iff, may_startb_spec, phase_is_spec. Qed.

Definition terminalb slot :=
  match slot with
  | Reserved | ResourceTicket Invocation.Refused | ResourceTicket Invocation.Released
  | ResourceTicket Invocation.Leaked => true
  | _ => false
  end.
Lemma terminalb_spec slot : terminalb slot = true <-> terminal slot.
Proof.
  destruct slot as [|[]|]; cbn [terminalb terminal Invocation.terminal_resource];
    split; try discriminate; intros Hyp; try reflexivity; try exact I; try contradiction;
    try (now left); try (now right; left); try (now right; right).
  all: destruct Hyp as [Hyp | [Hyp | Hyp]]; discriminate.
Qed.

Lemma forallb_spec {A} (predicate : A -> bool) (property : A -> Prop) items :
  (forall x, predicate x = true <-> property x) ->
  forallb predicate items = true <-> Forall property items.
Proof.
  intros Reflect. rewrite forallb_forall, Forall_forall. split; intros All x Member.
  - apply (proj1 (Reflect x)), All, Member.
  - apply (proj2 (Reflect x)), All, Member.
Qed.

Lemma preparedb_spec items :
  forallb (fun slot => matches ticket_eq_dec slot Prepared) items = true <-> prepared items.
Proof. apply forallb_spec; intros; apply matches_spec. Qed.

Lemma terminalsb_spec items :
  forallb terminalb items = true <-> Forall terminal items.
Proof. apply forallb_spec, terminalb_spec. Qed.

Definition can_claimb s t := ticket_is s t (ResourceTicket Invocation.Owned) || ticket_is s t Prepared.
Lemma can_claimb_spec s t :
  can_claimb s t = true <-> exists slot, nth_error (tickets s) t = Some slot /\ claimable slot.
Proof.
  unfold can_claimb, claimable. rewrite orb_true_iff, !ticket_is_spec.
  split; [intros [At|At]; eauto|]. intros (slot & At & [-> | ->]); auto.
Qed.

Definition nonempty {A} (items : list A) := match items with [] => false | _ => true end.
Lemma nonempty_spec {A} (items : list A) : nonempty items = true <-> items <> [].
Proof. destruct items; cbn [nonempty]; intuition discriminate. Qed.

Definition accept {A} (guard : bool) (result : A) := if guard then Some result else None.
Lemma accept_spec {A} guard (result target : A) :
  accept guard result = Some target <-> guard = true /\ target = result.
Proof. unfold accept; destruct guard; intuition congruence. Qed.

Definition local_next s action :=
  match action with
  | Reserve t =>
      accept (phase_is s Reserving && Nat.eqb t (length (tickets s)))
        (with_tickets s (tickets s ++ [Reserved]))
  | ReserveLater t =>
      accept (phase_is s Starting && forallb (fun slot => matches ticket_eq_dec slot Prepared) (tickets s) &&
        Nat.eqb t (length (tickets s)))
        (with_tickets s (tickets s ++ [Reserved]))
  | Start t =>
      accept (may_startb s && ticket_is s t Reserved &&
        forallb (fun slot => matches ticket_eq_dec slot Prepared) (firstn t (tickets s)))
        (with_phase (mark s t (ResourceTicket Invocation.Awaiting)) Starting)
  | Acquired t =>
      accept (settlingb s && ticket_is s t (ResourceTicket Invocation.Awaiting))
        (mark s t (ResourceTicket Invocation.Owned))
  | Refused t =>
      accept (settlingb s && ticket_is s t (ResourceTicket Invocation.Awaiting))
        (mark s t (ResourceTicket Invocation.Refused))
  | Prepare t =>
      accept (phase_is s Starting && ticket_is s t (ResourceTicket Invocation.Owned))
        (mark s t Prepared)
  | Claim t =>
      accept (phase_is s Closing && can_claimb s t && forallb terminalb (skipn (S t) (tickets s)))
        (mark s t (ResourceTicket Invocation.Releasing))
  | CompleteCleanup t leaked =>
      accept (phase_is s Closing && ticket_is s t (ResourceTicket Invocation.Releasing))
        (mark s t (ResourceTicket (if leaked then Invocation.Leaked else Invocation.Released)))
  | Publish =>
      accept (phase_is s Starting && nonempty (tickets s) &&
        forallb (fun slot => matches ticket_eq_dec slot Prepared) (tickets s))
        (with_phase s Published)
  | Close => accept (may_closeb s) (with_phase s Closing)
  | Dispose =>
      accept (phase_is s Closing && forallb terminalb (tickets s)) (with_phase s Disposed)
  end.

Theorem local_next_sound before action after :
  local_next before action = Some after -> local_step before action after.
Proof.
  destruct action; cbn [local_next];
    repeat rewrite ?accept_spec, ?andb_true_iff, ?phase_is_spec, ?ticket_is_spec, ?Nat.eqb_eq,
      ?may_startb_spec, ?settlingb_spec, ?may_closeb_spec, ?preparedb_spec, ?terminalsb_spec,
      ?can_claimb_spec, ?nonempty_spec;
    intros Accepted;
    repeat match goal with
      | H : _ /\ _ |- _ => destruct H
      | H : exists _, _ |- _ => destruct H
    end;
    subst; solve [econstructor; eassumption].
Qed.

Theorem local_next_complete before action after :
  local_step before action after -> local_next before action = Some after.
Proof.
  destruct 1; cbn [local_next];
    repeat rewrite ?accept_spec, ?andb_true_iff, ?phase_is_spec, ?ticket_is_spec, ?Nat.eqb_eq,
      ?may_startb_spec, ?settlingb_spec, ?may_closeb_spec, ?preparedb_spec, ?terminalsb_spec,
      ?can_claimb_spec, ?nonempty_spec; intuition eauto.
Qed.

Lemma local_keeps_dependencies before action after :
  local_step before action after -> dependencies before = dependencies after.
Proof. destruct 1; reflexivity. Qed.

Theorem publication_requires_preparation before after :
  local_step before Publish after ->
  phase before = Starting /\ tickets before <> [] /\ prepared (tickets before) /\
  phase after = Published.
Proof. inversion 1; subst; auto. Qed.

Theorem disposal_requires_terminal_tickets before after :
  local_step before Dispose after ->
  phase before = Closing /\ Forall terminal (tickets after) /\ phase after = Disposed.
Proof. inversion 1; subst; auto. Qed.

Theorem pending_ticket_blocks_disposal before after ticket :
  nth_error (tickets before) ticket = Some (ResourceTicket Invocation.Awaiting) ->
  ~ local_step before Dispose after.
Proof.
  intros At Done. inversion Done; subst.
  apply nth_error_In in At.
  rewrite Forall_forall in H0. specialize (H0 _ At).
  change (Invocation.terminal_resource Invocation.Awaiting) in H0.
  unfold Invocation.terminal_resource in H0; destruct H0 as [H0 | [H0 | H0]]; discriminate.
Qed.

Theorem claiming_cleanup_is_lifo before after ticket :
  local_step before (Claim ticket) after ->
  Forall terminal (skipn (S ticket) (tickets before)) /\
  nth_error (tickets after) ticket = Some (ResourceTicket Invocation.Releasing).
Proof.
  inversion 1; subst; split; [assumption|].
  apply Invocation.replace_at_same with (prior := slot); assumption.
Qed.

Theorem closed_late_success_has_compensator before ticket :
  phase before = Closing ->
  nth_error (tickets before) ticket = Some (ResourceTicket Invocation.Awaiting) ->
  Forall terminal (skipn (S ticket) (tickets before)) ->
  exists acquired_attempt claimed,
    local_step before (Acquired ticket) acquired_attempt /\
    (forall after, ~ local_step acquired_attempt (Prepare ticket) after) /\
    local_step acquired_attempt (Claim ticket) claimed.
Proof.
  intros Closed At Later.
  set (acquired_attempt := mark before ticket (ResourceTicket Invocation.Owned)).
  exists acquired_attempt, (mark acquired_attempt ticket (ResourceTicket Invocation.Releasing)).
  split.
  - apply acquired; [now right|exact At].
  - assert (Owned : nth_error (tickets acquired_attempt) ticket = Some (ResourceTicket Invocation.Owned))
      by (apply Invocation.replace_at_same with (prior := ResourceTicket Invocation.Awaiting); exact At).
    split.
    + intros after PrepareStep. inversion PrepareStep; subst.
      change (phase before = Starting) in H0. congruence.
    + apply claim with (slot := ResourceTicket Invocation.Owned); try assumption.
      * now left.
      * change (Forall terminal (skipn (S ticket)
          (Invocation.replace_at ticket (ResourceTicket Invocation.Owned) (tickets before)))).
        assert (Same : forall (items : list Ticket) index value,
          skipn (S index) (Invocation.replace_at index value items) = skipn (S index) items).
        { induction items as [|slot rest IH]; intros [|index] value; cbn; auto. exact (IH index value). }
        rewrite Same. exact Later.
Qed.

Definition ticket_rank slot :=
  match slot with
  | Reserved => 0
  | ResourceTicket Invocation.Awaiting => 1
  | ResourceTicket Invocation.Refused => 2
  | ResourceTicket Invocation.Owned => 3
  | Prepared => 4
  | ResourceTicket Invocation.Releasing => 5
  | ResourceTicket Invocation.Released | ResourceTicket Invocation.Leaked => 6
  end.

Lemma mark_preserves_ticket_rank before changed old new query slot :
  nth_error (tickets before) changed = Some old -> ticket_rank old <= ticket_rank new ->
  nth_error (tickets before) query = Some slot ->
  exists current, nth_error (tickets (mark before changed new)) query = Some current /\
    ticket_rank slot <= ticket_rank current.
Proof.
  intros At Rise Query. destruct (Nat.eq_dec changed query) as [->|Different].
  - rewrite At in Query; injection Query as <-.
    exists new; split; [|assumption]. eapply Invocation.replace_at_same; exact At.
  - exists slot; split; [|lia]. cbn [mark with_tickets tickets].
    now rewrite Invocation.replace_at_other.
Qed.

Lemma local_step_preserves_ticket_rank before action after query slot :
  local_step before action after -> nth_error (tickets before) query = Some slot ->
  exists current, nth_error (tickets after) query = Some current /\ ticket_rank slot <= ticket_rank current.
Proof.
  intros Step; destruct Step; intros At;
    try solve [exists slot; split; [exact At|lia]].
  - exists slot; split; [|lia]. cbn [with_tickets tickets].
    rewrite nth_error_app1; [exact At|apply nth_error_Some; congruence].
  - exists slot; split; [|lia]. cbn [with_tickets tickets].
    rewrite nth_error_app1; [exact At|apply nth_error_Some; congruence].
  - change (exists current,
      nth_error (tickets (mark s t (ResourceTicket Invocation.Awaiting))) query = Some current /\
      ticket_rank slot <= ticket_rank current).
    eapply mark_preserves_ticket_rank; [eassumption|cbn; lia|exact At].
  - eapply mark_preserves_ticket_rank; [eassumption|cbn; lia|exact At].
  - eapply mark_preserves_ticket_rank; [eassumption|cbn; lia|exact At].
  - eapply mark_preserves_ticket_rank; [eassumption|cbn; lia|exact At].
  - eapply mark_preserves_ticket_rank; [eassumption| |exact At].
    destruct H1 as [-> | ->]; cbn; lia.
  - eapply mark_preserves_ticket_rank; [eassumption| |exact At]. destruct leaked; cbn; lia.
Qed.

Inductive local_execution : Attempt -> list Action -> Attempt -> Prop :=
| local_empty s : local_execution s [] s
| local_next_step s middle final action rest :
    local_step s action middle -> local_execution middle rest final ->
    local_execution s (action :: rest) final.

Lemma local_step_preserves_closed_phase before action after :
  local_step before action after ->
  phase before = Closing \/ phase before = Disposed ->
  phase after = Closing \/ phase after = Disposed.
Proof.
  intros Step; destruct Step; cbn [with_phase with_tickets mark phase];
    unfold may_start, may_close, settling in *; intuition congruence.
Qed.

Theorem closed_attempt_cannot_publish before events later after :
  local_execution before events later ->
  phase before = Closing \/ phase before = Disposed ->
  ~ local_step later Publish after.
Proof.
  intros Run. induction Run as [s|s next final action rest Taken _ IH].
  - intros Closed PublishStep.
    apply publication_requires_preparation in PublishStep as (StartingPhase & _).
    destruct Closed; congruence.
  - intros Closed. apply IH. eapply local_step_preserves_closed_phase; eassumption.
Qed.

Lemma local_execution_preserves_ticket_rank before events final query slot :
  local_execution before events final -> nth_error (tickets before) query = Some slot ->
  exists current, nth_error (tickets final) query = Some current /\ ticket_rank slot <= ticket_rank current.
Proof.
  intros Run; revert slot; induction Run; intros slot At.
  - exists slot; auto.
  - destruct (local_step_preserves_ticket_rank _ _ _ _ _ H At) as (middle_slot & Mid & Rise).
    destruct (IHRun _ Mid) as (current & Current & Later).
    exists current; split; [exact Current|lia].
Qed.

Theorem cleanup_claim_is_one_shot before claimed later after ticket rest :
  local_step before (Claim ticket) claimed ->
  local_execution claimed rest later -> ~ local_step later (Claim ticket) after.
Proof.
  intros First Run Again.
  apply claiming_cleanup_is_lifo in First as [_ First].
  destruct (local_execution_preserves_ticket_rank _ _ _ _ _ Run First) as (current & Current & Rank).
  inversion Again; subst.
  assert (Equal : current = slot) by congruence; subst current.
  match goal with H : claimable slot |- _ =>
    destruct H as [-> | ->]; cbn [ticket_rank] in Rank; lia
  end.
Qed.

Theorem acquired_ticket_has_disposal_outcome before acquired_state drained disposed ticket rest :
  local_step before (Acquired ticket) acquired_state ->
  local_execution acquired_state rest drained ->
  local_step drained Dispose disposed ->
  nth_error (tickets disposed) ticket = Some (ResourceTicket Invocation.Released) \/
  nth_error (tickets disposed) ticket = Some (ResourceTicket Invocation.Leaked).
Proof.
  intros Acquire Run Done.
  assert (Owned : nth_error (tickets acquired_state) ticket = Some (ResourceTicket Invocation.Owned)).
  { inversion Acquire; subst. eapply Invocation.replace_at_same; eassumption. }
  destruct (local_execution_preserves_ticket_rank _ _ _ _ _ Run Owned) as (slot & At & Rank).
  assert (Same : tickets disposed = tickets drained) by (inversion Done; reflexivity).
  apply disposal_requires_terminal_tickets in Done as (_ & All & _).
  rewrite Same in All |- *. apply nth_error_In in At as Member.
  rewrite Forall_forall in All. specialize (All _ Member).
  destruct slot as [|[]|]; cbn [ticket_rank terminal] in *;
    try (unfold Invocation.terminal_resource in All);
    try lia; try (now left); try (now right); try contradiction.
  all: destruct All as [Equal | [Equal | Equal]]; discriminate.
Qed.

Definition State := list (nat * Attempt).
Definition initial : State := [].
Definition lookup (state : State) generation :=
  option_map snd (find (fun row => Nat.eqb generation (fst row)) state).
Definition store (state : State) generation candidate : State :=
  (generation, candidate) :: filter (fun row => negb (Nat.eqb generation (fst row))) state.

Definition known_available state generation :=
  match lookup state generation with Some a => phase a = Published | None => True end.
Definition ready_dependencies state deps := Forall (known_available state) deps.
Definition dependent (state : State) generation :=
  exists owner current, In (owner, current) state /\ phase current <> Disposed /\
    In generation (dependencies current).

Definition current_guard state action a :=
  match action with
  | ReserveLater _ | Start _ | Prepare _ | Publish => ready_dependencies state (dependencies a)
  | _ => True
  end.
Definition removal_guard state generation action :=
  match action with Claim _ | Dispose => ~ dependent state generation | _ => True end.

Inductive Command :=
| Begin (generation : nat) (deps : list nat)
| Perform (generation : nat) (action : Action).

Inductive step : State -> Command -> State -> Prop :=
| begin state generation deps :
    lookup state generation = None -> ~ In generation deps -> ready_dependencies state deps ->
    step state (Begin generation deps) (store state generation (begin_attempt deps))
| perform state generation action before after :
    lookup state generation = Some before -> local_step before action after ->
    current_guard state action before -> removal_guard state generation action ->
    step state (Perform generation action) (store state generation after).

Definition known_availableb state generation :=
  match lookup state generation with Some a => phase_is a Published | None => true end.
Lemma known_availableb_spec state generation :
  known_availableb state generation = true <-> known_available state generation.
Proof.
  unfold known_availableb, known_available. destruct (lookup state generation);
    [apply phase_is_spec|intuition].
Qed.

Lemma memberb_spec n ids :
  existsb (Nat.eqb n) ids = true <-> In n ids.
Proof.
  rewrite existsb_exists. split.
  - intros (found & Member & Equal). apply Nat.eqb_eq in Equal. now subst.
  - intros Member. exists n; split; [assumption|apply Nat.eqb_refl].
Qed.

Definition dependentb (state : State) generation :=
  existsb (fun row => negb (phase_is (snd row) Disposed) &&
    existsb (Nat.eqb generation) (dependencies (snd row))) state.
Lemma dependentb_spec state generation :
  dependentb state generation = true <-> dependent state generation.
Proof.
  unfold dependentb, dependent; rewrite existsb_exists.
  assert (Live : forall a, negb (phase_is a Disposed) = true <-> phase a <> Disposed).
  { intros a. rewrite negb_true_iff.
    unfold phase_is, matches. destruct (phase_eq_dec (phase a) Disposed); intuition discriminate. }
  split.
  - intros ([owner a] & Member & Checks); cbn [snd] in Checks.
    rewrite andb_true_iff, Live, memberb_spec in Checks. eauto.
  - intros (owner & a & Member & LiveA & Refers). exists (owner, a).
    cbn [snd]. rewrite andb_true_iff, Live, memberb_spec. auto.
Qed.

Definition current_guardb state action a :=
  match action with
  | ReserveLater _ | Start _ | Prepare _ | Publish => forallb (known_availableb state) (dependencies a)
  | _ => true
  end.
Lemma current_guardb_spec state action a :
  current_guardb state action a = true <-> current_guard state action a.
Proof.
  destruct action; cbn [current_guardb current_guard]; try solve [intuition].
  all: apply forallb_spec, known_availableb_spec.
Qed.

Definition removal_guardb state generation action :=
  match action with Claim _ | Dispose => negb (dependentb state generation) | _ => true end.
Lemma removal_guardb_spec state generation action :
  removal_guardb state generation action = true <-> removal_guard state generation action.
Proof.
  destruct action; cbn [removal_guardb removal_guard]; try solve [intuition].
  all: rewrite negb_true_iff;
    destruct (dependentb state generation) eqn:HasDependent; split; try discriminate; try reflexivity.
  all: try solve [intros No; exfalso; apply No, dependentb_spec, HasDependent].
  all: intros _ Depends; apply dependentb_spec in Depends; congruence.
Qed.

Definition next state command :=
  match command with
  | Begin generation deps =>
      match lookup state generation with
      | Some _ => None
      | None =>
          accept (negb (existsb (Nat.eqb generation) deps) && forallb (known_availableb state) deps)
            (store state generation (begin_attempt deps))
      end
  | Perform generation action =>
      match lookup state generation with
      | None => None
      | Some a =>
          if current_guardb state action a && removal_guardb state generation action
          then option_map (store state generation) (local_next a action)
          else None
      end
  end.

Theorem next_sound state command target :
  next state command = Some target -> step state command target.
Proof.
  destruct command as [g deps|g action]; cbn [next].
  - destruct (lookup state g) as [present|] eqn:Fresh; [discriminate|].
    rewrite accept_spec, andb_true_iff, negb_true_iff.
    intros [[Self Available] ->]. constructor; [exact Fresh| |].
    + intros Inside; apply memberb_spec in Inside; congruence.
    + now apply (forallb_spec _ _ _ (known_availableb_spec state)) in Available.
  - destruct (lookup state g) as [a|] eqn:At; [|discriminate].
    destruct (current_guardb state action a && removal_guardb state g action) eqn:Guards; [|discriminate].
    destruct (local_next a action) as [after|] eqn:Local; [|discriminate].
    intros Reply; injection Reply as <-.
    rewrite andb_true_iff, current_guardb_spec, removal_guardb_spec in Guards.
    destruct Guards. eapply perform; eauto using local_next_sound.
Qed.

Theorem next_complete state command target :
  step state command target -> next state command = Some target.
Proof.
  destruct 1 as [s g deps Fresh NotSelf Available|s g action a after At Local Current Removal]; cbn [next].
  - rewrite Fresh, accept_spec, andb_true_iff, negb_true_iff. repeat split.
    + destruct (existsb (Nat.eqb g) deps) eqn:Self; [|reflexivity].
      apply memberb_spec in Self; contradiction.
    + now apply (proj2 (forallb_spec _ _ _ (known_availableb_spec s))).
  - rewrite At, (proj2 (current_guardb_spec _ _ _) Current), (proj2 (removal_guardb_spec _ _ _) Removal).
    cbn. now rewrite (local_next_complete _ _ _ Local).
Qed.

Definition replay_one state command :=
  match next state command with
  | Some after => (true, after)
  | None => (false, state)
  end.

Theorem replay_one_spec state command accepted after :
  replay_one state command = (accepted, after) ->
  if accepted then step state command after else after = state /\ forall candidate, ~ step state command candidate.
Proof.
  unfold replay_one. destruct (next state command) as [target|] eqn:Checked;
    intros Reply; injection Reply as <- <-.
  - now apply next_sound.
  - split; [reflexivity|]. intros candidate Taken; apply next_complete in Taken; congruence.
Qed.

Theorem tracked_dependent_blocks_cleanup state generation ticket :
  dependent state generation ->
  forall after, ~ step state (Perform generation (Claim ticket)) after.
Proof.
  intros Held after Step. inversion Step; subst.
  match goal with Guard : removal_guard _ _ _ |- _ => exact (Guard Held) end.
Qed.

Theorem tracked_dependent_blocks_disposal state generation :
  dependent state generation ->
  forall after, ~ step state (Perform generation Dispose) after.
Proof.
  intros Held after Step. inversion Step; subst.
  match goal with Guard : removal_guard _ _ _ |- _ => exact (Guard Held) end.
Qed.

(** A completed host cleanup can be represented in the upstream ledger
    when the corresponding managed acquire is the current exact undo.
    Compensation-only successes can remain in the startup ledger. *)
Section ResourceConnection.
  Context {K C : Type} (key_eq : forall x y : K, {x = y} + {x <> y}).
  Context (service : Service) (program : C -> @Component K service C).
  Context (is_acquire : Op service -> bool).

  Definition cleanup_label fiber (leaked : bool) : @Resource.RLabel C :=
    if leaked then Resource.RFail fiber else Resource.RCore (LUndo fiber).

  Theorem represented_cleanup_records_upstream_outcome
      startup_before startup_after ticket fiber leaked token state core_after :
    local_step startup_before (CompleteCleanup ticket leaked) startup_after ->
    Resource.popped service is_acquire (Resource.rcore service state) fiber = Some token ->
    Calculus.step key_eq service program (Resource.rcore service state) (LUndo fiber) = Some core_after ->
    Resource.rstep key_eq service program is_acquire state (cleanup_label fiber leaked) =
      Some (Resource.mkR service core_after
        (if leaked then Resource.released service state else token :: Resource.released service state)
        (if leaked then token :: Resource.leaked service state else Resource.leaked service state)).
  Proof.
    intros Cleanup Popped Undo. destruct leaked; cbn [cleanup_label Resource.rstep];
      now rewrite Popped, Undo.
  Qed.
End ResourceConnection.

End Startup.

From Stdlib Require Extraction ExtrOcamlBasic ExtrOcamlNatInt.
Extraction Language OCaml.
Set Extraction Output Directory ".".
Extraction "startup_reference.ml" Startup.initial Startup.replay_one.
