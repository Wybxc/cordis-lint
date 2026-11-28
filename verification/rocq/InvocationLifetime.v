(** The invocation scheduler exposes an overlay on generation lifetime.
    [dispatch_snapshot] abstracts the host registry observation and committed
    view. [base_ready] abstracts teardown's component and child guards.
    No transition executes a callback, promise, or driver. *)
From Stdlib Require Import List PeanoNat Bool Lia.
From Cordis Require Import Service Calculus Preservation Ext.Intersect.
Import ListNotations.

Module Invocation.

Inductive GenerationPhase := Unpublished | Accepting | Closing | Disposed.
Inductive InvocationPhase := Running | Finishing | Acknowledged.
Inductive ResourcePhase := Awaiting | Owned | Releasing | Refused | Released | Leaked.

Record Snapshot := capture {
  owner_generation : nat;
  registry_generation : nat;
  provider_view : list (nat * nat);
  ancestor_generations : list nat;
  permitted_resources : list nat
}.

Definition pins (view : Snapshot) : list nat :=
  nodup Nat.eq_dec (owner_generation view :: registry_generation view ::
    map snd (provider_view view) ++ ancestor_generations view).

Lemma pins_exact view generation :
  In generation (pins view) <->
  generation = owner_generation view \/ generation = registry_generation view \/
  (exists service, In (service, generation) (provider_view view)) \/
  In generation (ancestor_generations view).
Proof.
  unfold pins; rewrite nodup_In; cbn [In]; rewrite in_app_iff.
  assert (Providers : In generation (map snd (provider_view view)) <->
    exists service, In (service, generation) (provider_view view)).
  { rewrite in_map_iff; split.
    - intros ([service g] & Eq & Member); cbn in Eq; subst; eauto.
    - intros (service & Member); exists (service, generation); auto. }
  rewrite Providers; intuition congruence.
Qed.

Definition selected_provider (view : Snapshot) (service : nat) : option nat :=
  option_map snd (find (fun binding => Nat.eqb service (fst binding)) (provider_view view)).

Lemma selected_provider_member view service generation :
  selected_provider view service = Some generation ->
  In (service, generation) (provider_view view).
Proof.
  unfold selected_provider.
  destruct (find _ _) as [[key provider]|] eqn:Found; [|discriminate].
  cbn; intros Match; injection Match as <-.
  apply find_some in Found as (Member & Equal).
  cbn in Equal; apply Nat.eqb_eq in Equal; now subst key.
Qed.

Record Local := local {
  phase : InvocationPhase;
  revoked : bool;
  running_work : list bool;
  resources : list ResourcePhase
}.

Definition running := local Running false [] [].
Definition may_enter (s : Local) := phase s = Running /\ revoked s = false.
Definition live (s : Local) := phase s <> Acknowledged.
Definition terminal_resource (r : ResourcePhase) :=
  r = Refused \/ r = Released \/ r = Leaked.
Definition drained (s : Local) :=
  Forall (fun busy => busy = false) (running_work s) /\
  Forall terminal_resource (resources s).

Fixpoint replace_at {A : Type} (index : nat) (value : A) (items : list A) : list A :=
  match index, items with
  | _, [] => []
  | 0, _ :: tail => value :: tail
  | S i, first :: tail => first :: replace_at i value tail
  end.

Lemma replace_at_same {A} (items : list A) i prior value :
  nth_error items i = Some prior -> nth_error (replace_at i value items) i = Some value.
Proof.
  revert items; induction i; intros [|first rest] At; cbn in *; try discriminate; auto.
Qed.

Lemma replace_at_other {A} (items : list A) i j (value : A) :
  i <> j -> nth_error (replace_at i value items) j = nth_error items j.
Proof.
  revert items j; induction i; intros [|first rest] [|j] Diff; cbn; try reflexivity; auto.
  contradiction.
Qed.

Lemma nth_error_snoc {A} (items : list A) value :
  nth_error (items ++ [value]) (length items) = Some value.
Proof. rewrite nth_error_app2 by reflexivity; now rewrite Nat.sub_diag. Qed.

Inductive CleanupReason := BodyEnded | SignalRevoked | ProjectionRefused.
Definition cleanup_allowed (s : Local) reason :=
  match reason with
  | BodyEnded => phase s = Finishing
  | SignalRevoked => revoked s = true
  | ProjectionRefused => True
  end.

Definition with_work s work := local (phase s) (revoked s) work (resources s).
Definition with_resources s owned := local (phase s) (revoked s) (running_work s) owned.
Definition with_phase s next := local next (revoked s) (running_work s) (resources s).

Inductive LocalAction :=
| StartCall (service generation ticket : nat)
| StartTracked (ticket : nat)
| FinishWork (ticket : nat)
| ReserveResource (driver ticket : nat)
| AcquisitionSucceeded (ticket : nat)
| AcquisitionRefused (ticket : nat)
| ClaimCleanup (ticket : nat) (reason : CleanupReason)
| FinishCleanup (ticket : nat) (leaked : bool)
| Signal
| BodyFinished
| Acknowledge.

Inductive local_step (view : Snapshot) : Local -> LocalAction -> Local -> Prop :=
| act_start_call s service generation :
    may_enter s -> selected_provider view service = Some generation ->
    local_step view s (StartCall service generation (length (running_work s)))
      (with_work s (running_work s ++ [true]))
| act_start_tracked s :
    may_enter s ->
    local_step view s (StartTracked (length (running_work s)))
      (with_work s (running_work s ++ [true]))
| act_finish_work s ticket :
    nth_error (running_work s) ticket = Some true ->
    local_step view s (FinishWork ticket)
      (with_work s (replace_at ticket false (running_work s)))
| act_reserve s driver :
    may_enter s -> In driver (permitted_resources view) ->
    local_step view s (ReserveResource driver (length (resources s)))
      (with_resources s (resources s ++ [Awaiting]))
| act_acquired s ticket :
    nth_error (resources s) ticket = Some Awaiting ->
    local_step view s (AcquisitionSucceeded ticket)
      (with_resources s (replace_at ticket Owned (resources s)))
| act_acquire_refused s ticket :
    nth_error (resources s) ticket = Some Awaiting ->
    local_step view s (AcquisitionRefused ticket)
      (with_resources s (replace_at ticket Refused (resources s)))
| act_claim s ticket reason :
    cleanup_allowed s reason -> nth_error (resources s) ticket = Some Owned ->
    local_step view s (ClaimCleanup ticket reason)
      (with_resources s (replace_at ticket Releasing (resources s)))
| act_cleaned s ticket leak :
    nth_error (resources s) ticket = Some Releasing ->
    local_step view s (FinishCleanup ticket leak)
      (with_resources s (replace_at ticket (if leak then Leaked else Released) (resources s)))
| act_signal s :
    local_step view s Signal (local (phase s) true (running_work s) (resources s))
| act_body s :
    phase s = Running ->
    local_step view s BodyFinished (with_phase s Finishing)
| act_ack s :
    phase s = Finishing -> drained s ->
    local_step view s Acknowledge (with_phase s Acknowledged).

Record State := state {
  generation_phase : nat -> GenerationPhase;
  invocations : nat -> option (Snapshot * Local)
}.

Definition initial := state (fun _ => Unpublished) (fun _ => None).
Definition update {A} (lookup : nat -> A) (id : nat) (value : A) :=
  fun query => if Nat.eqb query id then value else lookup query.
Definition at_generation s g p := state (update (generation_phase s) g p) (invocations s).
Definition at_invocation s i view status :=
  state (generation_phase s) (update (invocations s) i (Some (view, status))).

Definition held (s : State) (g : nat) : Prop :=
  exists i view status, invocations s i = Some (view, status) /\ live status /\ In g (pins view).

Definition published (p : GenerationPhase) := p = Accepting \/ p = Closing.
Definition pins_present (s : State) : Prop :=
  forall generation, held s generation -> published (generation_phase s generation).

Inductive Action :=
| PublishGeneration (generation : nat)
| CloseGeneration (generation : nat)
| DisposeGeneration (generation : nat)
| Admit (invocation request : nat)
| Perform (invocation : nat) (event : LocalAction).

Section Overlay.
  Context (dispatch_snapshot : State -> nat -> option Snapshot).
  Context (base_ready : State -> nat -> Prop).

  Inductive step : State -> Action -> State -> Prop :=
  | publish s g :
      generation_phase s g = Unpublished ->
      step s (PublishGeneration g) (at_generation s g Accepting)
  | close s g :
      generation_phase s g = Accepting ->
      step s (CloseGeneration g) (at_generation s g Closing)
  | dispose s g :
      generation_phase s g = Closing -> base_ready s g -> ~ held s g ->
      step s (DisposeGeneration g) (at_generation s g Disposed)
  | admit s i request view :
      invocations s i = None -> dispatch_snapshot s request = Some view ->
      (forall generation, In generation (pins view) -> generation_phase s generation = Accepting) ->
      step s (Admit i request) (at_invocation s i view running)
  | perform s i view status event status' :
      invocations s i = Some (view, status) -> live status ->
      local_step view status event status' ->
      step s (Perform i event) (at_invocation s i view status').

  Inductive execution : State -> list Action -> State -> Prop :=
  | execution_empty s : execution s [] s
  | execution_next s next final event tail :
      step s event next -> execution next tail final ->
      execution s (event :: tail) final.
End Overlay.


Definition starts_work event :=
  match event with StartCall _ _ _ | StartTracked _ | ReserveResource _ _ => True | _ => False end.

Lemma new_work_requires_authority view before event after :
  local_step view before event after -> starts_work event -> may_enter before.
Proof. destruct 1; cbn [starts_work]; intuition. Qed.

Corollary revoked_scope_cannot_start view before event after :
  revoked before = true -> starts_work event -> ~ local_step view before event after.
Proof. intros Revoked Start Transition; destruct (new_work_requires_authority _ _ _ _ Transition Start); congruence. Qed.

Lemma call_uses_captured_generation view before after service generation ticket :
  local_step view before (StartCall service generation ticket) after ->
  selected_provider view service = Some generation /\ In generation (pins view).
Proof.
  inversion 1; subst; split; [assumption|].
  apply pins_exact; right; right; left.
  exists service; apply selected_provider_member; assumption.
Qed.

Lemma signal_preserves_local_holdership view before after :
  local_step view before Signal after ->
  phase after = phase before /\ revoked after = true /\
  running_work after = running_work before /\ resources after = resources before.
Proof. inversion 1; auto. Qed.

Lemma acknowledgment_requires_drain view before after :
  local_step view before Acknowledge after ->
  phase before = Finishing /\ drained before /\ phase after = Acknowledged.
Proof. inversion 1; auto. Qed.

Lemma pending_work_blocks_ack view before after ticket :
  nth_error (running_work before) ticket = Some true ->
  ~ local_step view before Acknowledge after.
Proof.
  intros Pending Ack; apply acknowledgment_requires_drain in Ack as (_ & [Done _] & _).
  apply nth_error_In in Pending; rewrite Forall_forall in Done; specialize (Done true Pending).
  discriminate.
Qed.

Lemma pending_resource_blocks_ack view before after ticket resource :
  nth_error (resources before) ticket = Some resource ->
  ~ terminal_resource resource ->
  ~ local_step view before Acknowledge after.
Proof.
  intros Pending Incomplete Ack.
  apply acknowledgment_requires_drain in Ack as (_ & [_ Final] & _).
  apply nth_error_In in Pending; rewrite Forall_forall in Final; now apply Incomplete, Final.
Qed.

Lemma reserve_before_await view before after driver ticket :
  local_step view before (ReserveResource driver ticket) after ->
  nth_error (resources before) ticket = None /\
  nth_error (resources after) ticket = Some Awaiting.
Proof.
  inversion 1; subst; split; [apply nth_error_None; reflexivity | apply nth_error_snoc].
Qed.

Lemma success_uses_reserved_ticket view before after ticket :
  local_step view before (AcquisitionSucceeded ticket) after ->
  nth_error (resources before) ticket = Some Awaiting /\
  nth_error (resources after) ticket = Some Owned.
Proof.
  inversion 1; subst; split; [assumption | apply replace_at_same with (prior := Awaiting); assumption].
Qed.

Theorem late_success_can_compensate view before ticket :
  revoked before = true ->
  nth_error (resources before) ticket = Some Awaiting ->
  exists acquired claimed,
    local_step view before (AcquisitionSucceeded ticket) acquired /\
    local_step view acquired (ClaimCleanup ticket SignalRevoked) claimed /\
    nth_error (resources claimed) ticket = Some Releasing /\
    (forall finished, ~ local_step view claimed Acknowledge finished).
Proof.
  intros Revoked Pending.
  set (acquired := with_resources before (replace_at ticket Owned (resources before))).
  set (claimed := with_resources acquired (replace_at ticket Releasing (resources acquired))).
  assert (Acquired : nth_error (resources acquired) ticket = Some Owned)
    by (apply replace_at_same with (prior := Awaiting); exact Pending).
  assert (Claimed : nth_error (resources claimed) ticket = Some Releasing)
    by (apply replace_at_same with (prior := Owned); exact Acquired).
  exists acquired, claimed; repeat split.
  - now apply act_acquired.
  - now apply act_claim.
  - exact Claimed.
  - intros finished; eapply pending_resource_blocks_ack; [exact Claimed |].
    unfold terminal_resource; intuition discriminate.
Qed.

Definition resource_rank (resource : ResourcePhase) :=
  match resource with
  | Awaiting => 0
  | Refused => 1
  | Owned => 2
  | Releasing => 3
  | Released | Leaked => 4
  end.

Lemma replaced_resource_rank items index before after ticket resource :
  nth_error items index = Some before ->
  resource_rank before <= resource_rank after ->
  nth_error items ticket = Some resource ->
  exists current, nth_error (replace_at index after items) ticket = Some current /\
    resource_rank resource <= resource_rank current.
Proof.
  intros Original Monotone Present.
  destruct (Nat.eq_dec index ticket) as [->|Different].
  - rewrite Original in Present; injection Present as <-.
    exists after; split; [eapply replace_at_same; exact Original | exact Monotone].
  - exists resource; split; [now rewrite replace_at_other | reflexivity].
Qed.

Lemma local_step_preserves_resource_rank view before event after ticket resource :
  local_step view before event after ->
  nth_error (resources before) ticket = Some resource ->
  exists current, nth_error (resources after) ticket = Some current /\
    resource_rank resource <= resource_rank current.
Proof.
  intros Step; destruct Step; cbn [with_work with_resources with_phase resources]; intros At;
    try (exists resource; split; [exact At|reflexivity]).
  - exists resource; split; [|reflexivity].
    rewrite nth_error_app1; [exact At|apply nth_error_Some; congruence].
  - eapply replaced_resource_rank; [eassumption|cbn; lia|exact At].
  - eapply replaced_resource_rank; [eassumption|cbn; lia|exact At].
  - eapply replaced_resource_rank; [eassumption|cbn; lia|exact At].
  - destruct leak; (eapply replaced_resource_rank; [eassumption|cbn; lia|exact At]).
Qed.

Inductive local_run (view : Snapshot) : Local -> list LocalAction -> Local -> Prop :=
| local_run_idle s : local_run view s [] s
| local_run_next before next final event tail :
    local_step view before event next -> local_run view next tail final ->
    local_run view before (event :: tail) final.

Lemma local_run_preserves_resource_rank view before events after ticket resource :
  local_run view before events after ->
  nth_error (resources before) ticket = Some resource ->
  exists current, nth_error (resources after) ticket = Some current /\
    resource_rank resource <= resource_rank current.
Proof.
  intros Run; revert resource.
  induction Run as [state|s next final event tail Step Run IH]; intros resource At.
  - exists resource; auto.
  - destruct (local_step_preserves_resource_rank _ _ _ _ _ _ Step At) as (middle & Mid & First).
    destruct (IH middle Mid) as (current & Final & Last).
    exists current; split; [exact Final|lia].
Qed.

Theorem cleanup_claim_is_one_shot view before claimed later ticket reason events :
  local_step view before (ClaimCleanup ticket reason) claimed ->
  local_run view claimed events later ->
  forall next later_reason, ~ local_step view later (ClaimCleanup ticket later_reason) next.
Proof.
  intros First Run next later_reason Second.
  assert (Claimed : nth_error (resources claimed) ticket = Some Releasing).
  { inversion First; subst; eapply replace_at_same; eassumption. }
  destruct (local_run_preserves_resource_rank _ _ _ _ _ _ Run Claimed) as (current & At & Rank).
  inversion Second; subst.
  assert (current = Owned) by congruence; subst; cbn [resource_rank] in Rank; lia.
Qed.



Theorem acquired_resource_has_outcome_before_ack view before acquired ready acknowledged ticket events :
  local_step view before (AcquisitionSucceeded ticket) acquired ->
  local_run view acquired events ready ->
  local_step view ready Acknowledge acknowledged ->
  nth_error (resources acknowledged) ticket = Some Released \/
  nth_error (resources acknowledged) ticket = Some Leaked.
Proof.
  intros Success Run Ack.
  apply success_uses_reserved_ticket in Success as [_ Acquired].
  destruct (local_run_preserves_resource_rank _ _ _ _ _ _ Run Acquired) as (resource & At & Rank).
  pose proof (acknowledgment_requires_drain _ _ _ Ack) as (_ & [_ Clean] & _).
  assert (Terminal : terminal_resource resource).
  { pose proof At as Member; apply nth_error_In in Member.
    rewrite Forall_forall in Clean; exact (Clean _ Member). }
  inversion Ack; subst.
  cbn [with_phase resources].
  destruct Terminal as [-> | [-> | ->]]; [cbn [resource_rank] in Rank; lia|now left|now right].
Qed.

Lemma update_same {A} (lookup : nat -> A) id value : update lookup id value id = value.
Proof. unfold update; now rewrite Nat.eqb_refl. Qed.

Lemma update_different {A} (lookup : nat -> A) id query value :
  query <> id -> update lookup id value query = lookup query.
Proof. intros Different; unfold update; now rewrite (proj2 (Nat.eqb_neq _ _) Different). Qed.

Lemma update_preserves_pins s generation next_phase :
  pins_present s ->
  (held s generation -> published next_phase) ->
  pins_present (at_generation s generation next_phase).
Proof.
  intros Safe Changed query Holder.
  change (held s query) in Holder.
  change (published (update (generation_phase s) generation next_phase query)).
  destruct (Nat.eq_dec query generation) as [->|Different].
  - rewrite update_same; exact (Changed Holder).
  - rewrite update_different by exact Different; exact (Safe query Holder).
Qed.

Lemma invocation_update_preserves_pins s i view status :
  pins_present s ->
  (forall g, live status -> In g (pins view) -> published (generation_phase s g)) ->
  pins_present (at_invocation s i view status).
Proof.
  intros Safe Changed generation (j & observed & now & At & Alive & Pinned).
  cbn [at_invocation invocations] in At.
  change (published (generation_phase s generation)).
  destruct (Nat.eq_dec j i) as [->|Different].
  - rewrite update_same in At; injection At as <- <-; exact (Changed _ Alive Pinned).
  - rewrite update_different in At by exact Different.
    apply Safe; exists j, observed, now; tauto.
Qed.

Lemma only_ack_ends_holdership view before after event :
  local_step view before event after -> live before -> ~ live after -> event = Acknowledge.
Proof.
  destruct 1; unfold live, with_work, with_resources, with_phase; cbn; intuition discriminate.
Qed.

Section Guarantees.
  Context (dispatch_snapshot : State -> nat -> option Snapshot).
  Context (base_ready : State -> nat -> Prop).
  Local Abbreviation transition := (step dispatch_snapshot base_ready).

  Theorem no_early_disposal before event after :
    transition before event after -> pins_present before -> pins_present after.
  Proof.
    intros Step Safe; destruct Step as
      [s g Fresh|s g AcceptingNow|s g ClosingNow Ready Unheld|
       s i request view Fresh Resolved Open|s i view status event status' At Alive Local].
    - apply update_preserves_pins; [exact Safe|intros; now left].
    - apply update_preserves_pins; [exact Safe|intros; now right].
    - apply update_preserves_pins; [exact Safe|contradiction].
    - apply invocation_update_preserves_pins; [exact Safe|].
      intros g _ Pinned; rewrite (Open _ Pinned); now left.
    - apply invocation_update_preserves_pins; [exact Safe|].
      intros g _ Pinned; apply Safe; exists i, view, status; tauto.
  Qed.

  Theorem reachable_pins_present events final :
    execution dispatch_snapshot base_ready initial events final -> pins_present final.
  Proof.
    assert (Initial : pins_present initial).
    { intros g (i & view & status & At & _); discriminate. }
    assert (Preservation : forall start events final,
      execution dispatch_snapshot base_ready start events final -> pins_present start -> pins_present final).
    { intros start trace target Run; induction Run; intros Safe; [exact Safe|].
      apply IHRun; eapply no_early_disposal; eassumption. }
    intros Run; exact (Preservation _ _ _ Run Initial).
  Qed.

  Theorem disposal_requires_no_invocation_holder before after generation :
    transition before (DisposeGeneration generation) after -> ~ held before generation.
  Proof. inversion 1; assumption. Qed.

  Theorem admission_pins_atomically before after invocation request :
    transition before (Admit invocation request) after ->
    exists view, dispatch_snapshot before request = Some view /\
      invocations after invocation = Some (view, running) /\
      (forall g, In g (pins view) -> generation_phase before g = Accepting /\ held after g).
  Proof.
    inversion 1; subst.
    eexists; split; [eassumption|].
    assert (Installed : invocations (at_invocation before invocation view running) invocation =
      Some (view, running)) by (cbn [at_invocation invocations]; apply update_same).
    split; [exact Installed|].
    intros g Member; split; [auto|].
    exists invocation, view, running; split; [exact Installed|].
    split; [discriminate|exact Member].
  Qed.

  Theorem admission_rejects_closed_pin before request invocation view generation :
    dispatch_snapshot before request = Some view -> In generation (pins view) ->
    generation_phase before generation <> Accepting ->
    forall after, ~ transition before (Admit invocation request) after.
  Proof.
    intros Requested Member Closed after Accepted.
    apply admission_pins_atomically in Accepted as (captured & Request & Installed & Pinned).
    rewrite Requested in Request; injection Request as <-.
    exact (Closed (proj1 (Pinned _ Member))).
  Qed.

  Theorem captured_view_is_stable before after action invocation view view' status status' :
    transition before action after ->
    invocations before invocation = Some (view, status) ->
    invocations after invocation = Some (view', status') ->
    view' = view.
  Proof.
    intros Step Original Final; destruct Step; cbn [at_generation at_invocation invocations] in Final;
      try congruence.
    all: destruct (Nat.eq_dec invocation i) as [->|Different].
    - congruence.
    - rewrite update_different in Final by exact Different; congruence.
    - rewrite update_same in Final; congruence.
    - rewrite update_different in Final by exact Different; congruence.
  Qed.

  Corollary captured_provider_is_stable before after action invocation view view' status status' name :
    transition before action after ->
    invocations before invocation = Some (view, status) ->
    invocations after invocation = Some (view', status') ->
    selected_provider view' name = selected_provider view name.
  Proof. intros Step At New; now rewrite (captured_view_is_stable _ _ _ _ _ _ _ _ Step At New). Qed.

  Theorem closing_retains_existing_pins before after generation :
    transition before (CloseGeneration generation) after ->
    generation_phase after generation = Closing /\
    (forall g, held before g <-> held after g).
  Proof.
    inversion 1; subst; split; [apply update_same|intros; reflexivity].
  Qed.

  Theorem signal_retains_existing_pins before after invocation :
    transition before (Perform invocation Signal) after ->
    forall g, held before g <-> held after g.
  Proof.
    inversion 1 as [| | | |s i view status event status' At Alive Local]; subst.
    apply signal_preserves_local_holdership in Local as (Phase & _).
    intros g; split; intros (j & observed & current & Lookup & Live & Pinned).
    - destruct (Nat.eq_dec j invocation) as [->|Different].
      + rewrite At in Lookup; injection Lookup as <- <-.
        exists invocation, view, status'; split; [apply update_same|].
        split; [unfold live in *; now rewrite Phase|exact Pinned].
      + exists j, observed, current; split; [|tauto].
        cbn [at_invocation invocations]; now rewrite update_different by exact Different.
    - cbn [at_invocation invocations] in Lookup.
      destruct (Nat.eq_dec j invocation) as [->|Different].
      + rewrite update_same in Lookup; injection Lookup as <- <-.
        exists invocation, view, status; tauto.
      + rewrite update_different in Lookup by exact Different.
        exists j, observed, current; tauto.
  Qed.

  Definition retired_phase p := p = Closing \/ p = Disposed.

  Lemma retired_generation_stays_retired before after action generation :
    transition before action after -> retired_phase (generation_phase before generation) ->
    retired_phase (generation_phase after generation).
  Proof.
    intros Step Retired; destruct Step; cbn [at_generation at_invocation generation_phase];
      try exact Retired;
      destruct (Nat.eq_dec generation g) as [->|Different];
        try (rewrite update_different by exact Different; exact Retired).
    - unfold retired_phase in Retired; intuition congruence.
    - rewrite update_same; now left.
    - rewrite update_same; now right.
  Qed.

  Theorem retirement_never_reopens before trace after generation :
    execution dispatch_snapshot base_ready before trace after ->
    retired_phase (generation_phase before generation) ->
    generation_phase after generation <> Accepting.
  Proof.
    intros Run; induction Run; intros Retired.
    - unfold retired_phase in Retired; intuition congruence.
    - apply IHRun; eapply retired_generation_stays_retired; eassumption.
  Qed.

End Guarantees.



Section IntersectConnection.
  Context {K C E : Type} (key_eq : forall x y : K, {x = y} + {x <> y}).
  Context (service : Service) (table : C -> @Intersect.IComponent K service C E).
  Local Abbreviation IState := (@Calculus.State K service C).

  (** A provider pin is represented when another installed core fiber
      retains that exact provision identifier in its view. Host operations
      and their acknowledgment are outside this conditional projection. *)
  Definition represented_hold (s : State) (model : IState) generation provider provision : Prop :=
    forall i view status, invocations s i = Some (view, status) ->
      live status -> In generation (pins view) ->
      exists dependent f key,
        dependent <> provider /\ fibers service model dependent = Some f /\
        In (key, provision) (view_of service (life service f)).

  Theorem represented_pin_blocks_intersect_unload s model generation provider f acc view error key provision :
    held s generation -> represented_hold s model generation provider provision ->
    WF key_eq service (Intersect.progE service table None) model ->
    fibers service model provider = Some f ->
    life service f = Unloading service acc view error ->
    In (UProv service key provision) acc ->
    Intersect.istep key_eq service table model (ICore (LUndo provider)) = None /\
    Intersect.istep key_eq service table model (ICore (LRetireChild provider)) = None.
  Proof.
    intros (i & pinned & status & At & Alive & InPins) Represented WellFormed Owner UnloadingNow Undo.
    destruct (Represented i pinned status At Alive InPins) as (dependent & df & other & Distinct & Dep & View).
    exact (Intersect.unload_blocked_i key_eq service table model provider f acc view error key
      provision dependent df other WellFormed Owner UnloadingNow Undo Distinct Dep View).
  Qed.
End IntersectConnection.

End Invocation.
