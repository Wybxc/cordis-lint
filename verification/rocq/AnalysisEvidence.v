(** The semantic interface for two-sided obligation analysis. Complete source
    semantics and feasible witnesses are externally justified. A shared
    midpoint carries both provenance and completion facts. *)
From Stdlib Require Import List Bool PeanoNat String.
Import ListNotations.

Section Bounds.
Context {State Event : Type}.
Definition Transition := State -> list Event -> State -> Prop.
(* A finalizer runs after any finite protected completion. Saved return or
   throw values survive a normal finalizer. An abrupt finalizer overrides. *)
Inductive Completion (Value : Type) :=
| Normal
| Returned (value : Value)
| Thrown (value : Value).
Arguments Normal {Value}.
Arguments Returned {Value} _.
Arguments Thrown {Value} _.

Definition finish_finally {Value} (pending finalizer : Completion Value) :=
  match finalizer with
  | Normal => pending
  | _ => finalizer
  end.

Lemma finally_normal {Value} (pending : Completion Value) :
  finish_finally pending Normal = pending.
Proof. reflexivity. Qed.

Lemma finally_abrupt {Value} (pending finalizer : Completion Value) :
  finalizer <> Normal -> finish_finally pending finalizer = finalizer.
Proof. destruct finalizer; cbn; congruence. Qed.

(** A catch runs only for a thrown completion. The marker records the exact
    exception delivered to the selected authored catch. Its completion is
    supplied by that catch's evidence, before the finalizer can override it. *)
Definition select_catch {Value} (handler : option (Value -> Completion Value))
    (pending : Completion Value) : option Value * Completion Value :=
  match pending, handler with
  | Thrown error, Some run => (Some error, run error)
  | _, _ => (None, pending)
  end.

Theorem selected_catch_uses_exact_throw {Value} handler pending error completed :
  @select_catch Value handler pending = (Some error, completed) <->
  pending = Thrown error /\
  exists run, handler = Some run /\ completed = run error.
Proof.
  destruct pending as [|value|raised], handler as [run|]; cbn [select_catch];
    try (split; [discriminate|intros [Impossible _]; discriminate]).
  - split.
    + intros [= <- <-]. split; [reflexivity|now exists run].
    + intros [[= <-] [other [[= <-] ->]]]. reflexivity.
  - split; [discriminate|intros [_ [other [Impossible _]]]; discriminate].
Qed.

Definition finish_protected {Value} (handler : option (Value -> Completion Value))
    (pending finalizer : Completion Value) :=
  finish_finally (snd (select_catch handler pending)) finalizer.

Corollary normal_finally_preserves_after_catch {Value} handler (pending : Completion Value) :
  finish_protected handler pending Normal = snd (select_catch handler pending).
Proof. apply finally_normal. Qed.

Corollary abrupt_finally_replaces_after_catch {Value} handler
    (pending finalizer : Completion Value) :
  finalizer <> Normal -> finish_protected handler pending finalizer = finalizer.
Proof. apply finally_abrupt. Qed.

Definition finish_finalizers {Value} (pending : Completion Value) finalizers :=
  fold_left finish_finally finalizers pending.

Lemma normal_finalizers_preserve_pending {Value} (pending : Completion Value) finalizers :
  Forall (eq Normal) finalizers -> finish_finalizers pending finalizers = pending.
Proof.
  intros NormalTail. induction NormalTail as [|finalizer tail Same NormalTail IH].
  - reflexivity.
  - subst finalizer. exact IH.
Qed.

Theorem last_abrupt_finalizer_determines_completion {Value} (pending abrupt : Completion Value)
    earlier later :
  abrupt <> Normal -> Forall (eq Normal) later ->
  finish_finalizers pending (earlier ++ abrupt :: later) = abrupt.
Proof.
  intros Abrupt NormalTail. unfold finish_finalizers. rewrite fold_left_app.
  cbn [fold_left]. rewrite finally_abrupt by exact Abrupt.
  apply normal_finalizers_preserve_pending, NormalTail.
Qed.

(** Finish the selected body or its caught completion, then run the given
    chain of finalizers in inner-to-outer order. A subsequent outer catch
    selects from this completion before its own chain runs. *)
Definition effective_protected_completion {Value} handler (pending : Completion Value) finalizers :=
  finish_finalizers (snd (select_catch handler pending)) finalizers.

Definition entails (low high : Transition) :=
  forall start events finish, low start events finish -> high start events finish.
Definition covers_guard (low high : State -> Prop) := forall point, low point -> high point.

Record brackets (lower exact upper : Transition) := {
  feasible : entails lower exact;
  complete : entails exact upper
}.

Definition serial (resume : State -> Prop) (first second : Transition) : Transition :=
  fun start events finish =>
    exists middle prefix remainder,
      events = prefix ++ remainder /\ first start prefix middle /\
      resume middle /\ second middle remainder finish.

Definition alternative (left right : Transition) : Transition :=
  fun start events finish => left start events finish \/ right start events finish.

Lemma serial_monotone lowerGuard upperGuard first first' second second' :
  covers_guard lowerGuard upperGuard ->
  entails first first' -> entails second second' ->
  entails (serial lowerGuard first second) (serial upperGuard first' second').
Proof.
  intros G F S start word finish (mid & pre & rest & -> & Left & Resume & Right).
  exists mid, pre, rest. repeat split; auto.
Qed.

Lemma alternative_monotone left left' right right' :
  entails left left' -> entails right right' ->
  entails (alternative left right) (alternative left' right').
Proof.
  intros L R start word finish [Left | Right]; unfold alternative; auto.
Qed.

Theorem serial_brackets lowerGuard exactGuard upperGuard aL aM aU bL bM bU :
  covers_guard lowerGuard exactGuard -> covers_guard exactGuard upperGuard ->
  brackets aL aM aU -> brackets bL bM bU ->
  brackets (serial lowerGuard aL bL) (serial exactGuard aM bM) (serial upperGuard aU bU).
Proof.
  intros GL GU [FA CA] [FB CB]. constructor; now apply serial_monotone.
Qed.

Theorem alternative_brackets aL aM aU bL bM bU :
  brackets aL aM aU -> brackets bL bM bU ->
  brackets (alternative aL bL) (alternative aM bM) (alternative aU bU).
Proof.
  intros [FA CA] [FB CB]. constructor; now apply alternative_monotone.
Qed.

Definition safe (bad steps : Transition) :=
  forall start events finish, steps start events finish -> ~ bad start events finish.
Definition has_witness (bad steps : Transition) :=
  exists start events finish, steps start events finish /\ bad start events finish.

Theorem verdicts_are_sound_and_exclusive bad lower exact upper :
  brackets lower exact upper ->
  (safe bad upper -> safe bad exact) /\
  (has_witness bad lower -> has_witness bad exact) /\
  ~ (safe bad upper /\ has_witness bad lower).
Proof.
  intros [Feasible Complete].
  assert (Positive : safe bad upper -> safe bad exact).
  { intros All start word finish Run. apply All, Complete, Run. }
  assert (Negative : has_witness bad lower -> has_witness bad exact).
  { intros (start & word & finish & Run & Bad).
    exists start, word, finish. auto. }
  repeat split; try assumption.
  intros [Verified Refuted]. apply Negative in Refuted as (start & word & finish & Run & Bad).
  exact (Positive Verified start word finish Run Bad).
Qed.
End Bounds.

Print Assumptions finally_normal.
Print Assumptions finally_abrupt.
Print Assumptions selected_catch_uses_exact_throw.
Print Assumptions normal_finally_preserves_after_catch.
Print Assumptions abrupt_finally_replaces_after_catch.
Print Assumptions normal_finalizers_preserve_pending.
Print Assumptions last_abrupt_finalizer_determines_completion.
Print Assumptions serial_brackets.
Print Assumptions alternative_brackets.
Print Assumptions verdicts_are_sound_and_exclusive.

(** The TypeScript front end authenticates fresh confined own-data literals,
    their allocation identity and their initialized lexical bindings. This
    checker transports the authenticated values. An atom is supplied by a
    client, such as an exact continuation, task or native handle origin. *)
Module CheckedOwnPaths.

Record Slot := slot { frame : nat; binding : nat }.

Definition slot_eq_dec (first second : Slot) : {first = second} + {first <> second}.
Proof. decide equality; apply Nat.eq_dec. Defined.

Section Values.
Context {Atom : Type}.

Inductive LocalValue :=
| LocalAtom (identity : Atom)
| OwnRecord (allocation : nat) (fields : list (string * LocalValue)).

Fixpoint distinct_fields (fields : list (string * LocalValue)) : bool :=
  match fields with
  | [] => true
  | (key, _) :: rest =>
      negb (String.eqb key "__proto__"%string) &&
      negb (existsb (fun row => String.eqb key (fst row)) rest) &&
      distinct_fields rest
  end.

Definition own_field key (fields : list (string * LocalValue)) : option LocalValue :=
  option_map snd (find (fun row => String.eqb key (fst row)) fields).

Inductive OwnPath : LocalValue -> list string -> LocalValue -> Prop :=
| own_self value : OwnPath value [] value
| own_step allocation fields key suffix child value :
    NoDup (map fst fields) ->
    In (key, child) fields ->
    OwnPath child suffix value ->
    OwnPath (OwnRecord allocation fields) (key :: suffix) value.

Fixpoint project_own (value : LocalValue) (keys : list string) : option LocalValue :=
  match keys, value with
  | [], _ => Some value
  | key :: suffix, OwnRecord _ fields =>
      if distinct_fields fields then
        match own_field key fields with
        | Some child => project_own child suffix
        | None => None
        end
      else None
  | _ :: _, LocalAtom _ => None
  end.

Local Lemma checked_fields_are_unique fields :
  distinct_fields fields = true -> NoDup (map fst fields).
Proof.
  induction fields as [|[key child] rest IH]; cbn [distinct_fields map]; [constructor|].
  rewrite !andb_true_iff. intros [[_ Absent] Rest].
  constructor; [|now apply IH].
  apply negb_true_iff in Absent. intros Listed.
  apply in_map_iff in Listed as ([name value] & Same & Member).
  cbn [fst] in Same. subst name.
  assert (Found : existsb (fun row => String.eqb key (fst row)) rest = true).
  { apply existsb_exists. exists (key, value). split; [exact Member|apply String.eqb_refl]. }
  congruence.
Qed.

Local Lemma own_field_is_exact key fields child :
  own_field key fields = Some child -> In (key, child) fields.
Proof.
  unfold own_field.
  destruct (find (fun row => String.eqb key (fst row)) fields) as [[name value]|] eqn:Found;
    cbn [option_map]; [|discriminate].
  intros [= <-]. apply find_some in Found as [InField Same].
  apply String.eqb_eq in Same. cbn [fst] in Same. now subst name.
Qed.

Theorem checked_own_projection_follows_exact_fields root keys leaf :
  project_own root keys = Some leaf -> OwnPath root keys leaf.
Proof.
  revert root. induction keys as [|key suffix IH]; intros root.
  - destruct root; cbn [project_own]; intros [= <-]; constructor.
  - destruct root as [identity|allocation fields]; cbn [project_own]; [discriminate|].
    destruct (distinct_fields fields) eqn:Unique; [|discriminate].
    destruct (own_field key fields) as [child|] eqn:Field; [|discriminate].
    intros Leaf. apply own_step with (child := child);
      [now apply checked_fields_are_unique|now apply own_field_is_exact|now apply IH].
Qed.

Local Lemma project_own_app root prefix suffix :
  project_own root (prefix ++ suffix) =
    match project_own root prefix with
    | Some intermediate => project_own intermediate suffix
    | None => None
    end.
Proof.
  revert root. induction prefix as [|key prefix IH]; intros root.
  - destruct root; reflexivity.
  - destruct root as [identity|allocation fields]; cbn [app project_own]; [reflexivity|].
    destruct (distinct_fields fields), (own_field key fields); try reflexivity. apply IH.
Qed.

Definition Locals := Slot -> option LocalValue.

Definition read_own_path (locals : Locals) root keys :=
  match locals root with Some value => project_own value keys | None => None end.

Definition set_local (locals : Locals) target value : Locals :=
  fun query => if slot_eq_dec query target then Some value else locals query.

Definition bind_alias locals target source keys : option Locals :=
  match locals target, read_own_path locals source keys with
  | None, Some value => Some (set_local locals target value)
  | _, _ => None
  end.

(** A read through the alias has exactly the original projected value, not
    just the same shape. Unrelated slots, including a different frame with
    the same binding number, retain their previous data. *)
Theorem checked_alias_transports_own_path locals target source keys after :
  bind_alias locals target source keys = Some after ->
  locals target = None /\
  (forall suffix,
    read_own_path after target suffix = read_own_path locals source (keys ++ suffix)) /\
  (forall other suffix, other <> target ->
    read_own_path after other suffix = read_own_path locals other suffix).
Proof.
  unfold bind_alias.
  destruct (locals target) as [existing|] eqn:Absent; [discriminate|].
  unfold read_own_path at 1. destruct (locals source) as [root|] eqn:Root; [|discriminate].
  destruct (project_own root keys) as [value|] eqn:Projected; [|discriminate].
  intros [= <-]. split; [reflexivity|]. split.
  - intros suffix. unfold read_own_path, set_local. rewrite Root, project_own_app, Projected.
    now destruct (slot_eq_dec target target).
  - intros other suffix Different. unfold read_own_path, set_local.
    now destruct (slot_eq_dec other target).
Qed.

(** Resolve all the requested fields against a single input before a client
    installs any of the destination bindings. *)
Fixpoint own_field_bindings (value : LocalValue) (members : list (string * Slot))
    : option (list (Slot * LocalValue)) :=
  match members with
  | [] => Some []
  | (key, destination) :: rest =>
      match project_own value [key], own_field_bindings value rest with
      | Some field, Some bindings => Some ((destination, field) :: bindings)
      | _, _ => None
      end
  end.

Theorem checked_destructure_reads_one_base_in_order value members bindings :
  own_field_bindings value members = Some bindings ->
  Forall2 (fun member result =>
    fst result = snd member /\ OwnPath value [fst member] (snd result)) members bindings.
Proof.
  revert bindings. induction members as [|[key destination] rest IH]; intros bindings;
    cbn [own_field_bindings].
  - intros [= <-]. constructor.
  - destruct (project_own value [key]) as [leaf|] eqn:Field; [|discriminate].
    destruct (own_field_bindings value rest) as [remaining|]; [|discriminate].
    intros [= <-]. constructor; [|now apply IH].
    cbn [fst snd]. split; [reflexivity|now apply checked_own_projection_follows_exact_fields].
Qed.
End Values.

Section Examples.
Local Open Scope string_scope.

Definition example_slots : Locals (Atom := nat) :=
  fun id =>
    match frame id, binding id with
    | 0, 1 => Some (OwnRecord 0 [("inner", OwnRecord 1 [("job", LocalAtom 7)])])
    | 1, 1 => Some (OwnRecord 2 [("job", LocalAtom 8)])
    | _, _ => None
    end.

Example a_nested_alias_keeps_its_original_atom_across_a_shadowed_binding :
  match bind_alias example_slots (slot 1 2) (slot 0 1) ["inner"] with
  | Some after =>
      read_own_path after (slot 1 2) ["job"] = Some (LocalAtom 7) /\
      read_own_path after (slot 1 1) ["job"] = Some (LocalAtom 8)
  | None => False
  end.
Proof. now vm_compute. Qed.

Example a_duplicate_own_field_cannot_supply_binding_evidence :
  own_field_bindings (OwnRecord 0 [("job", LocalAtom 7); ("job", LocalAtom 8)]) [("job", slot 1 1)]
    = None.
Proof. reflexivity. Qed.

Example a_missing_field_refuses_the_whole_flat_destructure :
  own_field_bindings (OwnRecord 0 [("job", LocalAtom 7)])
    [("job", slot 1 1); ("missing", slot 1 2)] = None.
Proof. reflexivity. Qed.
End Examples.

End CheckedOwnPaths.

Print Assumptions CheckedOwnPaths.checked_own_projection_follows_exact_fields.
Print Assumptions CheckedOwnPaths.checked_alias_transports_own_path.
Print Assumptions CheckedOwnPaths.checked_destructure_reads_one_base_in_order.

(** One authenticated call path. The source establishes fixed callee and
    argument bindings, ordinary call entry, and the reported completion
    shape. The host supplies settlement and consumption of exact Promises.
    A wrapper's settlement can depend on the operand without the wrapper
    being that operand or having the same outcome. *)
Module CheckedCallCompletion.

Arguments Normal {Value}.
Arguments Returned {Value} _.
Arguments Thrown {Value} _.

Inductive Value := Promise (id : nat) | Ordinary (id : nat).

Inductive Settlement := Fulfilled | Rejected.

(** Await resumes from an observed settlement, carrying the actual value or
    rejection reason. Native Promise dependencies may project away this
    payload when only the settlement direction matters. *)
Inductive PromiseOutcome (Payload : Type) :=
| PromiseFulfilled (value : Payload)
| PromiseRejected (reason : Payload).
Arguments PromiseFulfilled {Payload} _.
Arguments PromiseRejected {Payload} _.

Definition settlement_kind {Payload} (outcome : PromiseOutcome Payload) :=
  match outcome with PromiseFulfilled _ => Fulfilled | PromiseRejected _ => Rejected end.

Definition return_after_await {Payload} (outcome : PromiseOutcome Payload) :=
  match outcome with
  | PromiseFulfilled value => Returned value
  | PromiseRejected reason => Thrown reason
  end.

(** Completion of a direct return of a synchronous call after entry. The
    caller supplies the ordinary value used for a body that falls through. *)
Definition invoke_sync {Payload} (implicit_return : Payload) (body : Completion Payload) :=
  match body with Normal => Returned implicit_return | _ => body end.

Inductive AsyncResolution :=
| SettleWith (outcome : PromiseOutcome Value)
| AdoptExact (operand : nat).

Definition async_resolution undefined_id (body : Completion Value) :=
  match body with
  | Normal => SettleWith (PromiseFulfilled (Ordinary undefined_id))
  | Returned (Ordinary id) => SettleWith (PromiseFulfilled (Ordinary id))
  | Returned (Promise operand) => AdoptExact operand
  | Thrown reason => SettleWith (PromiseRejected reason)
  end.

(** The authenticated invocation has entered the callee and allocated its
    wrapper. Argument evaluation and pre-entry failures are outside this
    boundary. The first component is the synchronous completion of a bare
    return of that call, and the second describes resolution of the wrapper. *)
Definition invoke_async wrapper undefined_id body :=
  (Returned (Promise wrapper), async_resolution undefined_id body).

Theorem awaited_catch_receives_exact_reason {Payload} handler
    (outcome : PromiseOutcome Payload) caught completed :
  select_catch handler (return_after_await outcome) = (Some caught, completed) <->
  outcome = PromiseRejected caught /\
  exists run, handler = Some run /\ completed = run caught.
Proof.
  rewrite selected_catch_uses_exact_throw.
  destruct outcome; cbn [return_after_await]; intuition congruence.
Qed.

Theorem bare_async_forwarding_skips_catch wrapper undefined_id body handler :
  let pending := fst (invoke_async wrapper undefined_id body) in
  select_catch handler pending = (None, Returned (Promise wrapper)) /\
  async_resolution undefined_id (finish_protected handler pending Normal) = AdoptExact wrapper.
Proof. split; reflexivity. Qed.

Section PayloadHost.
Variable settled : nat -> nat -> PromiseOutcome Value -> Prop.

(** For an exact admitted resolution, the host authenticates the observed
    payload and, when adopting, the exact prior dependency. The contract
    quantifies over observations and makes no eventual-settlement claim. *)
Definition resolution_contract wrapper resolution :=
  match resolution with
  | SettleWith expected =>
      forall time observed, settled wrapper time observed -> observed = expected
  | AdoptExact operand =>
      operand <> wrapper /\
      forall time observed, settled wrapper time observed ->
        exists earlier, earlier <= time /\ settled operand earlier observed
  end.

Theorem observed_adoption_of_raised_body_preserves_reason operand wrapper undefined_id
    time reason observed handler :
  resolution_contract operand (snd (invoke_async operand undefined_id (Thrown reason))) ->
  resolution_contract wrapper (AdoptExact operand) ->
  settled wrapper time observed ->
  operand <> wrapper /\
  observed = PromiseRejected reason /\
  (exists earlier, earlier <= time /\ settled operand earlier (PromiseRejected reason)) /\
  select_catch (Some handler) (return_after_await observed) =
    (Some reason, handler reason).
Proof.
  intros Body [Distinct Adopts] Observed.
  destruct (Adopts _ _ Observed) as (earlier & Before & Operand).
  specialize (Body _ _ Operand).
  change (observed = PromiseRejected reason) in Body.
  subst observed.
  split; [exact Distinct|].
  split; [reflexivity|].
  split; [now exists earlier|reflexivity].
Qed.

(** The protected return has resumed from a fulfilled operand. The checked
    finalizer replaces that value with its own throw. Only the caller that
    resumes the wrapper observes the throw in its protected body. *)
Theorem observed_finalizer_rejection_selects_awaiting_catch wrapper undefined_id
    time resource reason observed handler :
  let completed :=
    finish_protected None (return_after_await (PromiseFulfilled resource)) (Thrown reason) in
  let invoked := invoke_async wrapper undefined_id completed in
  resolution_contract wrapper (snd invoked) ->
  settled wrapper time observed ->
  observed = PromiseRejected reason /\
  select_catch (Some handler) (return_after_await observed) = (Some reason, handler reason) /\
  select_catch (Some handler) (fst invoked) = (None, Returned (Promise wrapper)).
Proof.
  cbn [finish_protected finish_finally return_after_await select_catch invoke_async async_resolution].
  intros Contract Settled.
  specialize (Contract _ _ Settled). subst observed. repeat split.
Qed.
End PayloadHost.

Example synchronous_throw_and_async_rejection_cross_different_boundaries :
  let reason := Ordinary 12 in
  let handler := Some (fun value => Returned value) in
  let async := invoke_async 4 0 (Thrown reason) in
  select_catch handler (invoke_sync (Ordinary 0) (Thrown reason)) =
    (Some reason, Returned reason) /\
  async = (Returned (Promise 4), SettleWith (PromiseRejected reason)) /\
  select_catch handler (fst async) = (None, Returned (Promise 4)) /\
  async_resolution 0 (finish_protected handler (fst async) Normal) = AdoptExact 4 /\
  select_catch handler (return_after_await (PromiseRejected reason)) =
    (Some reason, Returned reason) /\
  select_catch handler (return_after_await (PromiseRejected reason)) <>
    (Some (Ordinary 13), Returned (Ordinary 13)).
Proof. repeat split; try reflexivity; discriminate. Qed.

Example a_promise_rejection_reason_is_not_an_adopted_return :
  let reason := Promise 4 in
  let resolution := snd (invoke_async 7 0 (Thrown reason)) in
  resolution = SettleWith (PromiseRejected reason) /\
  settlement_kind (PromiseRejected reason) = Rejected /\
  resolution <> AdoptExact 4.
Proof. repeat split; try reflexivity; discriminate. Qed.

Inductive Callee :=
| AwaitBeforeExit (site operand : nat)
| Returning (pending finalizer : Completion Value).

Inductive CallerUse :=
| AwaitResult
| ReturnResult
| Detached.

Definition selected_promise source :=
  match source with
  | AwaitBeforeExit _ operand => Some operand
  | Returning pending Normal =>
      match finish_finally pending Normal with
      | Returned (Promise operand) => Some operand
      | _ => None
      end
  | Returning _ _ => None
  end.

Definition result_is_consumed use :=
  match use with AwaitResult | ReturnResult => true | Detached => false end.

Definition check_join operand wrapper source use :=
  negb (operand =? wrapper) && result_is_consumed use &&
  match selected_promise source with
  | Some actual => operand =? actual
  | None => false
  end.

Theorem checked_join_has_exact_distinct_promise operand wrapper source use :
  check_join operand wrapper source use = true <->
  operand <> wrapper /\ result_is_consumed use = true /\ selected_promise source = Some operand.
Proof.
  unfold check_join. rewrite !andb_true_iff, negb_true_iff, Nat.eqb_neq.
  destruct (selected_promise source) as [actual|].
  - rewrite Nat.eqb_eq. intuition congruence.
  - intuition discriminate.
Qed.

Corollary detached_result_never_certifies_completion operand wrapper source :
  check_join operand wrapper source Detached = false.
Proof.
  destruct (check_join operand wrapper source Detached) eqn:Check; [|reflexivity].
  apply checked_join_has_exact_distinct_promise in Check. intuition discriminate.
Qed.

Section Host.
Context {Outcome : Type}.
Variable settled : nat -> nat -> Outcome -> Prop.
Variable body_exited : nat -> nat -> Prop.
Variable resumed : nat -> nat -> nat -> nat -> Prop.
Variable consumed : CallerUse -> nat -> nat -> Prop.

Definition settles_before id boundary :=
  exists when outcome, when <= boundary /\ settled id when outcome.

(** The host premise records observations at the consumer boundary. A
    returned wrapper needs a consumer that actually adopts or awaits it. *)
Definition consumes_wrapper use wrapper :=
  forall boundary, consumed use wrapper boundary -> settles_before wrapper boundary.

Definition awaits_before_exit wrapper site operand :=
  (forall time outcome, settled wrapper time outcome ->
    exists exit, exit <= time /\ body_exited wrapper exit) /\
  (forall exit, body_exited wrapper exit ->
    exists resume, resume <= exit /\ resumed wrapper site operand resume) /\
  (forall resume, resumed wrapper site operand resume -> settles_before operand resume).

Definition adopts_return wrapper returned :=
  match returned with
  | Returned (Promise operand) =>
      forall time outcome, settled wrapper time outcome -> settles_before operand time
  | _ => True
  end.

Definition callee_contract wrapper source :=
  match source with
  | AwaitBeforeExit site operand => awaits_before_exit wrapper site operand
  | Returning pending finalizer => adopts_return wrapper (finish_finally pending finalizer)
  end.

Local Lemma before_is_monotone id early late :
  settles_before id early -> early <= late -> settles_before id late.
Proof.
  intros (when & outcome & Before & Settled) Later. exists when, outcome.
  split; [eapply Nat.le_trans; eassumption|exact Settled].
Qed.

(** Both kinds of source evidence yield a directed implication on finite
    observations. Neither establishes eventual settlement. A rejecting
    Promise satisfies the same ordering without claiming fulfillment. *)
Theorem checked_call_completion_depends_on_exact_promise operand wrapper source use :
  check_join operand wrapper source use = true ->
  callee_contract wrapper source ->
  consumes_wrapper use wrapper ->
  operand <> wrapper /\
  forall boundary, consumed use wrapper boundary -> settles_before operand boundary.
Proof.
  intros Checked Contract Consumer.
  apply checked_join_has_exact_distinct_promise in Checked as (Different & _ & Exact).
  split; [exact Different|].
  intros boundary Observed.
  destruct (Consumer _ Observed) as (time & outcome & Earlier & Wrapper).
  assert (Operand : settles_before operand time).
  { destruct source as [site actual|pending finalizer].
    - cbn [selected_promise] in Exact. injection Exact as <-.
      destruct Contract as (Exits & BeforeExit & Awaits).
      destruct (Exits time outcome Wrapper) as (exit & During & Body).
      destruct (BeforeExit exit Body) as (resume & Before & Reached).
      eapply before_is_monotone.
      + eapply before_is_monotone; [exact (Awaits resume Reached)|exact Before].
      + exact During.
    - destruct finalizer; cbn [selected_promise] in Exact; try discriminate.
      destruct pending as [|[actual|actual]|error]; try discriminate.
      cbn [finish_finally] in *. injection Exact as <-.
      exact (Contract time outcome Wrapper). }
  exact (before_is_monotone _ _ _ Operand Earlier).
Qed.

Variable region_exited : nat -> nat -> nat -> Prop.

(** An authenticated selected region can be the protected body, its catch,
    or a finalizer. The body's exit is after all enclosing finalizers.
    A later abrupt completion can replace the value but cannot erase the
    settlement observed by an earlier lexical await. *)
Theorem checked_protected_await_has_prior_settlement operand wrapper region site use :
  check_join operand wrapper (AwaitBeforeExit site operand) use = true ->
  (forall time outcome, settled wrapper time outcome ->
    exists exit, exit <= time /\ body_exited wrapper exit) ->
  (forall exit, body_exited wrapper exit ->
    exists completed, completed <= exit /\ region_exited wrapper region completed) ->
  (forall completed, region_exited wrapper region completed ->
    exists resume, resume <= completed /\ resumed wrapper site operand resume) ->
  (forall resume, resumed wrapper site operand resume -> settles_before operand resume) ->
  consumes_wrapper use wrapper ->
  operand <> wrapper /\
  forall boundary, consumed use wrapper boundary -> settles_before operand boundary.
Proof.
  intros Checked Exits Region Reaches Awaits Consumes.
  eapply checked_call_completion_depends_on_exact_promise; [exact Checked| |exact Consumes].
  split; [exact Exits|]. split; [|exact Awaits].
  intros exit Exited.
  destruct (Region exit Exited) as (completed & BeforeExit & Completed).
  destruct (Reaches completed Completed) as (resume & BeforeRegion & Resumes).
  exists resume. split; [eapply Nat.le_trans; eassumption|exact Resumes].
Qed.
End Host.

Theorem effective_protected_adopts_exact handler pending finalizers undefined_id operand :
  let effective := effective_protected_completion handler pending finalizers in
  async_resolution undefined_id effective = AdoptExact operand <->
  effective = Returned (Promise operand).
Proof.
  cbn zeta. destruct (effective_protected_completion handler pending finalizers)
    as [|[id|id]|reason]; cbn [async_resolution]; intuition congruence.
Qed.

Section ProtectedAdoptionHost.
Variable settled : nat -> nat -> PromiseOutcome Value -> Prop.
Variable consumed : CallerUse -> nat -> nat -> Prop.

(** A saved Promise is just a return value until protected completion
    finishes. An observed adoption of the effective return carries the
    exact operand's outcome, under the native resolution contract. *)
Theorem checked_effective_adoption_has_exact_prior_outcome
    operand wrapper use handler pending finalizers undefined_id :
  let effective := effective_protected_completion handler pending finalizers in
  check_join operand wrapper (Returning effective Normal) use = true ->
  resolution_contract settled wrapper (async_resolution undefined_id effective) ->
  consumes_wrapper settled consumed use wrapper ->
  operand <> wrapper /\
  forall boundary, consumed use wrapper boundary ->
    exists earlier when outcome,
      earlier <= when /\ when <= boundary /\
      settled operand earlier outcome /\ settled wrapper when outcome.
Proof.
  cbn zeta. intros Checked Resolution Consumes.
  apply checked_join_has_exact_distinct_promise in Checked as (Distinct & _ & Selected).
  assert (Effective : effective_protected_completion handler pending finalizers = Returned (Promise operand)).
  { cbn [selected_promise finish_finally] in Selected.
    destruct (effective_protected_completion handler pending finalizers) as [|[id|id]|reason];
      try discriminate. now injection Selected as ->. }
  rewrite Effective in Resolution. cbn [async_resolution resolution_contract] in Resolution.
  destruct Resolution as [_ Adopted]. split; [exact Distinct|].
  intros boundary Observed.
  destruct (Consumes boundary Observed) as (time & outcome & Before & Wrapper).
  destruct (Adopted time outcome Wrapper) as (earlier & Prior & Operand).
  exists earlier, time, outcome. auto.
Qed.
End ProtectedAdoptionHost.

Example normal_finally_preserves_the_returned_promise :
  check_join 4 7 (Returning (Returned (Promise 4)) Normal) ReturnResult = true.
Proof. reflexivity. Qed.

Example caught_throw_forwards_exact_promise_until_finally_overrides :
  let handler := Some (fun _ => Returned (Promise 4)) in
  let pending := Thrown (Ordinary 12) in
  let handled := snd (select_catch handler pending) in
  fst (select_catch handler pending) = Some (Ordinary 12) /\
  finish_protected handler pending Normal = Returned (Promise 4) /\
  finish_protected handler pending (Returned (Ordinary 0)) = Returned (Ordinary 0) /\
  check_join 4 7 (Returning handled Normal) ReturnResult = true /\
  check_join 4 7 (Returning handled (Returned (Ordinary 0))) ReturnResult = false.
Proof. repeat split; reflexivity. Qed.

Example overriding_finally_removes_the_returned_promise :
  check_join 4 7 (Returning (Returned (Promise 4)) (Returned (Ordinary 0))) AwaitResult = false.
Proof. reflexivity. Qed.

Example lexical_wait_and_effective_return_can_select_different_promises :
  let effective := effective_protected_completion None (Returned (Promise 4))
    [Normal; Returned (Promise 5); Normal] in
  check_join 4 7 (AwaitBeforeExit 10 4) AwaitResult = true /\
  check_join 4 7 (Returning effective Normal) AwaitResult = false /\
  check_join 5 7 (Returning effective Normal) AwaitResult = true.
Proof. repeat split; reflexivity. Qed.

Example a_finalizer_can_return_the_same_promise_again_but_throwing_it_rejects :
  let pending := Returned (Promise 4) in
  async_resolution 0 (effective_protected_completion None pending
    [Thrown (Ordinary 1); Returned (Promise 4); Normal]) = AdoptExact 4 /\
  async_resolution 0 (effective_protected_completion None pending
    [Returned (Promise 4); Thrown (Promise 4); Normal]) = SettleWith (PromiseRejected (Promise 4)).
Proof. split; reflexivity. Qed.

Example overridden_bare_return_allows_wrapper_settlement_without_operand_settlement :
  let settled id time (outcome : PromiseOutcome Value) :=
    id = 7 /\ time = 0 /\ outcome = PromiseFulfilled (Ordinary 0) in
  let effective := effective_protected_completion None (Returned (Promise 4))
    [Normal; Returned (Ordinary 0); Normal] in
  resolution_contract settled 7 (async_resolution 0 effective) /\
  settled 7 0 (PromiseFulfilled (Ordinary 0)) /\ ~ settles_before settled 4 0.
Proof.
  cbn zeta. split.
  - intros time outcome (_ & _ & Exact). exact Exact.
  - split; [repeat split; reflexivity|].
    intros (time & outcome & Before & Impossible & _ & _). discriminate.
Qed.

Example same_shape_cannot_substitute_another_awaited_operand :
  check_join 4 7 (AwaitBeforeExit 10 5) AwaitResult = false.
Proof. reflexivity. Qed.

Example repeating_the_operand_as_wrapper_is_refused :
  check_join 4 4 (AwaitBeforeExit 10 4) AwaitResult = false.
Proof. reflexivity. Qed.

(** The authored source must authenticate the standard Promise operation
    and the exact receiver or fixed inert input array. No candidate edge
    establishes this source premise. *)
Inductive NativeProducer :=
| ThenOf (receiver : nat)
| AllOf (inputs : list nat)
| AllSettledOf (inputs : list nat).

Inductive RequiredOutcome := OnFulfillment | OnSettlement.
Definition covers_outcome need actual :=
  match need with OnFulfillment => actual = Fulfilled | OnSettlement => True end.

Definition native_selects operand producer need :=
  match producer with
  | ThenOf receiver => operand =? receiver
  | AllOf inputs =>
      match need with
      | OnFulfillment => existsb (Nat.eqb operand) inputs
      | OnSettlement => false
      end
  | AllSettledOf inputs => existsb (Nat.eqb operand) inputs
  end.

Definition check_native_join operand wrapper producer use need :=
  negb (operand =? wrapper) && result_is_consumed use && native_selects operand producer need.

Local Lemma input_is_exact operand inputs :
  existsb (Nat.eqb operand) inputs = true <-> In operand inputs.
Proof.
  rewrite existsb_exists. split.
  - intros (actual & Listed & Same). now apply Nat.eqb_eq in Same as <-.
  - intros Listed. exists operand. split; [exact Listed|apply Nat.eqb_refl].
Qed.

Theorem checked_native_join_has_exact_dependency operand wrapper producer use need :
  check_native_join operand wrapper producer use need = true <->
  operand <> wrapper /\ result_is_consumed use = true /\
  match producer with
  | ThenOf receiver => operand = receiver
  | AllOf inputs => need = OnFulfillment /\ In operand inputs
  | AllSettledOf inputs => In operand inputs
  end.
Proof.
  unfold check_native_join. rewrite !andb_true_iff, negb_true_iff, Nat.eqb_neq.
  destruct producer; cbn [native_selects].
  - rewrite Nat.eqb_eq. tauto.
  - destruct need; rewrite ?input_is_exact; intuition discriminate.
  - rewrite input_is_exact. tauto.
Qed.

Section NativeHost.
Variable settled : nat -> nat -> Settlement -> Prop.
Variable observed : CallerUse -> nat -> Settlement -> nat -> Prop.

(** Observe the outcome of this wrapper itself. An enclosing catch may
    complete normally after observing that the wrapper rejected. *)
Definition consumes_reported_outcome use wrapper :=
  forall outcome boundary, observed use wrapper outcome boundary ->
  exists time, time <= boundary /\ settled wrapper time outcome.

Definition settlement_edge operand wrapper :=
  forall time outcome, settled wrapper time outcome -> settles_before settled operand time.

Theorem settlement_edges_compose operand intermediate wrapper :
  settlement_edge operand intermediate ->
  settlement_edge intermediate wrapper ->
  settlement_edge operand wrapper.
Proof.
  intros First Second time outcome Wrapper.
  destruct (Second time outcome Wrapper) as (middle & result & Before & Middle).
  eapply before_is_monotone; [exact (First middle result Middle)|exact Before].
Qed.

(** For then, the host contract covers both outcomes of the wrapper and
    imposes no equality of outcomes. For allSettled the closed array and
    standard intrinsics rule out aggregate setup rejection. Each selected
    input may still fulfill or reject. *)
Definition native_contract wrapper producer :=
  match producer with
  | ThenOf receiver => settlement_edge receiver wrapper
  | AllOf inputs =>
      forall time, settled wrapper time Fulfilled -> forall operand, In operand inputs ->
        exists earlier, earlier <= time /\ settled operand earlier Fulfilled
  | AllSettledOf inputs =>
      (forall time, ~ settled wrapper time Rejected) /\
      (forall time, settled wrapper time Fulfilled -> forall operand, In operand inputs ->
        settles_before settled operand time)
  end.

(** A fail-fast rejection can discharge a dependency only when an exact
    rejected input accounts for it. Setup errors are excluded by this host
    premise, not by the membership test. *)
Definition all_rejection_is_from_input wrapper inputs :=
  forall time, settled wrapper time Rejected ->
  exists input earlier,
    In input inputs /\ earlier <= time /\ settled input earlier Rejected.

Definition outcome_dependency operand input outcome :=
  forall time, settled input time outcome -> settles_before settled operand time.

(** On fulfillment every input fulfills, so any input can supply the
    dependency. On rejection one input rejects, so every possible cause
    must supply it. An input proved unable to reject needs no such edge. *)
Theorem all_settlement_dependency_from_exact_rejection_causes operand wrapper inputs :
  native_contract wrapper (AllOf inputs) ->
  all_rejection_is_from_input wrapper inputs ->
  (exists input, In input inputs /\ outcome_dependency operand input Fulfilled) ->
  (forall input, In input inputs -> outcome_dependency operand input Rejected) ->
  settlement_edge operand wrapper.
Proof.
  intros AllSuccess ExactFailure (witness & Listed & FromSuccess) FromFailure time outcome Wrapper.
  destruct outcome.
  - destruct (AllSuccess time Wrapper witness Listed) as (earlier & Before & Input).
    eapply before_is_monotone; [exact (FromSuccess earlier Input)|exact Before].
  - destruct (ExactFailure time Wrapper) as (cause & earlier & Member & Before & Input).
    eapply before_is_monotone; [exact (FromFailure cause Member earlier Input)|exact Before].
Qed.

Theorem checked_native_join_implies_exact_prior_settlement operand wrapper producer use need :
  check_native_join operand wrapper producer use need = true ->
  native_contract wrapper producer ->
  consumes_reported_outcome use wrapper ->
  operand <> wrapper /\
  forall outcome boundary, observed use wrapper outcome boundary ->
    covers_outcome need outcome -> settles_before settled operand boundary.
Proof.
  intros Checked Contract Consumed.
  apply checked_native_join_has_exact_dependency in Checked as (Different & _ & Exact).
  split; [exact Different|].
  intros outcome boundary Observation Allowed.
  destruct (Consumed outcome boundary Observation) as (time & Before & Wrapper).
  assert (Operand : settles_before settled operand time).
  { destruct producer as [receiver|inputs|inputs].
    - cbn in Exact. subst receiver. exact (Contract time outcome Wrapper).
    - cbn in Exact. destruct Exact as (-> & Member).
      cbn [covers_outcome] in Allowed. subst outcome.
      destruct (Contract time Wrapper operand Member) as (earlier & Prior & FulfilledHere).
      exists earlier, Fulfilled. auto.
    - cbn in Exact. destruct Contract as (NoRejected & FulfilledInputs).
      destruct outcome.
      + exact (FulfilledInputs time Wrapper operand Exact).
      + exfalso. now apply (NoRejected time). }
  exact (before_is_monotone _ _ _ _ Operand Before).
Qed.
End NativeHost.

Example standard_then_needs_the_exact_receiver :
  check_native_join 4 7 (ThenOf 4) AwaitResult OnSettlement = true /\
  check_native_join 4 7 (ThenOf 5) AwaitResult OnSettlement = false.
Proof. split; reflexivity. Qed.

Example all_cannot_discharge_a_fail_fast_rejection :
  check_native_join 4 7 (AllOf [4; 5]) AwaitResult OnFulfillment = true /\
  check_native_join 4 7 (AllOf [4; 5]) AwaitResult OnSettlement = false.
Proof. split; reflexivity. Qed.

Example closed_allSettled_covers_both_input_outcomes :
  check_native_join 4 7 (AllSettledOf [4; 5]) AwaitResult OnSettlement = true /\
  check_native_join 6 7 (AllSettledOf [4; 5]) AwaitResult OnSettlement = false /\
  check_native_join 4 7 (AllSettledOf [4; 5]) Detached OnSettlement = false.
Proof. repeat split; reflexivity. Qed.

End CheckedCallCompletion.

Print Assumptions CheckedCallCompletion.awaited_catch_receives_exact_reason.
Print Assumptions CheckedCallCompletion.bare_async_forwarding_skips_catch.
Print Assumptions CheckedCallCompletion.observed_adoption_of_raised_body_preserves_reason.
Print Assumptions CheckedCallCompletion.observed_finalizer_rejection_selects_awaiting_catch.
Print Assumptions CheckedCallCompletion.checked_join_has_exact_distinct_promise.
Print Assumptions CheckedCallCompletion.detached_result_never_certifies_completion.
Print Assumptions CheckedCallCompletion.checked_call_completion_depends_on_exact_promise.
Print Assumptions CheckedCallCompletion.checked_protected_await_has_prior_settlement.
Print Assumptions CheckedCallCompletion.effective_protected_adopts_exact.
Print Assumptions CheckedCallCompletion.checked_effective_adoption_has_exact_prior_outcome.
Print Assumptions CheckedCallCompletion.checked_native_join_has_exact_dependency.
Print Assumptions CheckedCallCompletion.settlement_edges_compose.
Print Assumptions CheckedCallCompletion.checked_native_join_implies_exact_prior_settlement.
Print Assumptions CheckedCallCompletion.all_settlement_dependency_from_exact_rejection_causes.

(** A scheduled release is tied to a particular dynamic driver call and
    owned resource. The source and host authenticate these identities and
    the Promise returned by the actual invocation. An allocation site alone
    does not supply an instance identity. *)
Module CheckedDriverRelease.
Import CheckedCallCompletion.

Record Invocation := invocation {
  driver_id : nat;
  resource_id : nat;
  call_id : nat;
}.

Record Receipt := receipt {
  release_call : Invocation;
  release_result : nat;
}.

Inductive JoinedPath :=
| DirectResult
| ViaWrapper (source : Callee).

Definition invocation_eq_dec (left right : Invocation) : {left = right} + {left <> right}.
Proof. decide equality; apply Nat.eq_dec. Defined.

Definition check_result operand consumer path use :=
  match path with
  | DirectResult => (operand =? consumer) && result_is_consumed use
  | ViaWrapper source => check_join operand consumer source use
  end.

Definition check_scheduled_release expected observed consumer path use :=
  match observed with
  | None => false
  | Some actual =>
      if invocation_eq_dec (release_call actual) expected
      then check_result (release_result actual) consumer path use
      else false
  end.

Section Host.
Context {Payload : Type}.
Variable settled : nat -> nat -> PromiseOutcome Payload -> Prop.
Variable body_exited : nat -> nat -> Prop.
Variable resumed : nat -> nat -> nat -> nat -> Prop.
Variable consumed : CallerUse -> nat -> nat -> Prop.
Variable scheduled : Invocation -> nat -> Prop.
Variable invoked : Invocation -> nat -> nat -> Prop.
Variable provider_ack : Invocation -> nat -> Prop.

Definition path_contract consumer path :=
  match path with
  | DirectResult => True
  | ViaWrapper source => callee_contract settled body_exited resumed consumer source
  end.

Local Lemma checked_result_settled operand consumer path use boundary :
  check_result operand consumer path use = true ->
  path_contract consumer path ->
  consumes_wrapper settled consumed use consumer ->
  consumed use consumer boundary ->
  settles_before settled operand boundary.
Proof.
  destruct path as [|source]; cbn [check_result path_contract].
  - rewrite andb_true_iff, Nat.eqb_eq. intros [-> _] _ Consumes Observed.
    now apply Consumes.
  - intros Checked Contract Consumes Observed.
    destruct (checked_call_completion_depends_on_exact_promise settled body_exited resumed
      consumed operand consumer source use Checked Contract Consumes) as [_ Joined].
    now apply Joined.
Qed.

(** The acknowledgement observes consumption on this invocation's path.
    Its result may have rejected. This is a settlement theorem, with no
    eventual acknowledgement or physical resource outcome asserted. *)
Theorem checked_provider_ack_follows_exact_release expected actual consumer path use
    scheduled_at entered_at :
  check_scheduled_release expected (Some actual) consumer path use = true ->
  scheduled expected scheduled_at ->
  invoked (release_call actual) (release_result actual) entered_at ->
  scheduled_at <= entered_at ->
  path_contract consumer path ->
  consumes_wrapper settled consumed use consumer ->
  (forall boundary, provider_ack expected boundary ->
    entered_at <= boundary /\ consumed use consumer boundary) ->
  forall boundary, provider_ack expected boundary ->
    scheduled expected scheduled_at /\
    invoked expected (release_result actual) entered_at /\
    scheduled_at <= entered_at /\ entered_at <= boundary /\
    settles_before settled (release_result actual) boundary.
Proof.
  cbn [check_scheduled_release].
  destruct (invocation_eq_dec (release_call actual) expected) as [<-|Different];
    [|discriminate].
  intros Checked Scheduled Invoked Before Contract Consumes Observes boundary Ack.
  destruct (Observes boundary Ack) as [Entered Observed].
  repeat split; try assumption.
  exact (checked_result_settled _ _ _ _ _ Checked Contract Consumes Observed).
Qed.
End Host.

Example release_checks_distinguish_call_resource_and_result :
  let expected := invocation 1 2 3 in
  let actual := receipt expected 4 in
  check_scheduled_release expected (Some actual) 4 DirectResult AwaitResult = true /\
  check_scheduled_release expected (Some actual) 5 DirectResult AwaitResult = false /\
  check_scheduled_release expected (Some actual) 7
    (ViaWrapper (Returning (Returned (Promise 4)) Normal)) ReturnResult = true /\
  check_scheduled_release expected (Some actual) 7
    (ViaWrapper (Returning (Returned (Promise 4)) (Returned (Ordinary 0)))) ReturnResult = false /\
  check_scheduled_release expected (Some (receipt (invocation 5 2 3) 4))
    4 DirectResult AwaitResult = false /\
  check_scheduled_release expected (Some (receipt (invocation 1 5 3) 4))
    4 DirectResult AwaitResult = false /\
  check_scheduled_release expected (Some (receipt (invocation 1 2 5) 4))
    4 DirectResult AwaitResult = false /\
  check_scheduled_release expected (Some actual) 4 DirectResult Detached = false /\
  check_scheduled_release expected None 4 DirectResult AwaitResult = false.
Proof. repeat split; reflexivity. Qed.

Example rejecting_release_still_has_an_exact_settlement_at_ack :
  let settled id time (outcome : PromiseOutcome nat) :=
    id = 4 /\ time = 2 /\ outcome = PromiseRejected 12 in
  exists time, time <= 3 /\ settled 4 time (PromiseRejected 12).
Proof.
  cbn zeta.
  set (expected := invocation 1 2 3).
  set (settled := fun id time (outcome : PromiseOutcome nat) =>
    id = 4 /\ time = 2 /\ outcome = PromiseRejected 12).
  set (consumed := fun use id time => use = AwaitResult /\ id = 4 /\ time = 3).
  pose proof (checked_provider_ack_follows_exact_release settled
    (fun _ _ => False) (fun _ _ _ _ => False) consumed
    (fun key time => key = expected /\ time = 0)
    (fun key result time => key = expected /\ result = 4 /\ time = 1)
    (fun key time => key = expected /\ time = 3)
    expected (receipt expected 4) 4 DirectResult AwaitResult 0 1) as Check.
  assert (Consumes : consumes_wrapper settled consumed AwaitResult 4).
  { intros boundary (_ & _ & ->). exists 2, (PromiseRejected 12).
    split; [apply Nat.le_succ_diag_r|repeat split; reflexivity]. }
  assert (Observes : forall boundary, expected = expected /\ boundary = 3 ->
    1 <= boundary /\ consumed AwaitResult 4 boundary).
  { intros boundary [_ ->]. split; [repeat constructor|repeat split; reflexivity]. }
  destruct (Check eq_refl (conj eq_refl eq_refl) (conj eq_refl (conj eq_refl eq_refl))
    (Nat.le_0_l 1) I Consumes Observes 3 (conj eq_refl eq_refl))
    as (_ & _ & _ & _ & time & outcome & Before & Equal & At & ->).
  exists time. repeat split; assumption || reflexivity.
Qed.

(** Positions and identities come from one authenticated observation session.
    An inner operation and its driver callback may settle differently. *)
Record Timed (Event : Type) := event_at { position : nat; event : Event }.
Arguments event_at {Event} _ _.
Arguments position {Event} _.
Arguments event {Event} _.

Record SettledResult := result_settled {
  settled_result : nat;
  disposition : Settlement;
}.

Record ConsumedResult := result_consumed {
  completing_call : Invocation;
  consumed_result : nat;
  driver_disposition : Settlement;
}.

Record ObservedRelease := release_observed {
  schedule_event : Timed Invocation;
  entry_event : Timed Receipt;
  return_event : Timed Receipt;
  settlement_event : Timed SettledResult;
  consumer_event : option (Timed ConsumedResult);
  ack_event : Timed Invocation;
}.

Definition matches_invocation actual expected :=
  if invocation_eq_dec actual expected then true else false.

Local Lemma matches_invocation_spec actual expected :
  matches_invocation actual expected = true <-> actual = expected.
Proof. unfold matches_invocation. destruct invocation_eq_dec; intuition discriminate. Qed.

Definition check_direct_outcome path inner driver :=
  match path with
  | ViaWrapper _ => true
  | DirectResult =>
      match inner, driver with
      | Fulfilled, Fulfilled | Rejected, Rejected => true
      | _, _ => false
      end
  end.

Local Lemma checked_direct_outcome_agrees path inner driver :
  check_direct_outcome path inner driver = true -> path = DirectResult -> inner = driver.
Proof. intros Checked ->. destruct inner, driver; cbn in Checked; congruence. Qed.

Definition check_observed_release expected path use observation :=
  match consumer_event observation with
  | None => false
  | Some consumer =>
      let schedule := schedule_event observation in
      let entry := entry_event observation in
      let returned := return_event observation in
      let settlement := settlement_event observation in
      let ack := ack_event observation in
      matches_invocation (event schedule) expected &&
      check_scheduled_release expected (Some (event entry))
        (consumed_result (event consumer)) path use &&
      matches_invocation (release_call (event returned)) expected &&
      (release_result (event returned) =? consumed_result (event consumer)) &&
      (settled_result (event settlement) =? release_result (event entry)) &&
      matches_invocation (completing_call (event consumer)) expected &&
      matches_invocation (event ack) expected &&
      check_direct_outcome path (disposition (event settlement)) (driver_disposition (event consumer)) &&
      (position schedule <? position entry) &&
      (position schedule <? position returned) &&
      (position entry <=? position settlement) &&
      (position settlement <=? position consumer) &&
      (position returned <=? position consumer) &&
      (position consumer <=? position ack)
  end.

Theorem checked_observed_release_has_exact_order expected path use observation :
  check_observed_release expected path use observation = true ->
  let schedule := schedule_event observation in
  let entry := entry_event observation in
  let returned := return_event observation in
  let settlement := settlement_event observation in
  let ack := ack_event observation in
  exists consumer,
    consumer_event observation = Some consumer /\
    event schedule = expected /\
    release_call (event entry) = expected /\
    check_result (release_result (event entry)) (consumed_result (event consumer)) path use = true /\
    release_call (event returned) = expected /\
    release_result (event returned) = consumed_result (event consumer) /\
    settled_result (event settlement) = release_result (event entry) /\
    completing_call (event consumer) = expected /\
    event ack = expected /\
    (path = DirectResult -> disposition (event settlement) = driver_disposition (event consumer)) /\
    position schedule < position entry /\
    position schedule < position returned /\
    position entry <= position settlement /\
    position settlement <= position consumer /\
    position returned <= position consumer /\
    position consumer <= position ack.
Proof.
  unfold check_observed_release.
  destruct (consumer_event observation) as [consumer|] eqn:Observe; [|discriminate].
  cbn [check_scheduled_release].
  rewrite !andb_true_iff, !matches_invocation_spec, !Nat.eqb_eq, !Nat.ltb_lt, !Nat.leb_le.
  destruct invocation_eq_dec as [Same|Different].
  - intros Checked. exists consumer. intuition eauto using checked_direct_outcome_agrees.
  - intuition discriminate.
Qed.

(** The observer supplies membership in actual host events. The finite
    check transports those observations to the requested invocation and
    preserves the separate settlement outcomes. *)
Theorem checked_observed_release_attests_host_receipt
    (scheduled : Invocation -> nat -> Prop) (entered returned : Invocation -> nat -> nat -> Prop)
    (settled : nat -> nat -> Settlement -> Prop) (acknowledged : Invocation -> nat -> Prop)
    expected path use observation :
  let schedule := schedule_event observation in
  let entry := entry_event observation in
  let driver_return := return_event observation in
  let settlement := settlement_event observation in
  let ack := ack_event observation in
  scheduled (event schedule) (position schedule) ->
  entered (release_call (event entry)) (release_result (event entry)) (position entry) ->
  returned (release_call (event driver_return)) (release_result (event driver_return)) (position driver_return) ->
  settled (settled_result (event settlement)) (position settlement) (disposition (event settlement)) ->
  (forall driver, consumer_event observation = Some driver ->
    settled (consumed_result (event driver)) (position driver) (driver_disposition (event driver))) ->
  acknowledged (event ack) (position ack) ->
  check_observed_release expected path use observation = true ->
  scheduled expected (position schedule) /\
  entered expected (release_result (event entry)) (position entry) /\
  settled (release_result (event entry)) (position settlement) (disposition (event settlement)) /\
  acknowledged expected (position ack) /\
  exists driver,
    consumer_event observation = Some driver /\
    returned expected (consumed_result (event driver)) (position driver_return) /\
    settled (consumed_result (event driver)) (position driver) (driver_disposition (event driver)) /\
    position schedule < position entry /\ position schedule < position driver_return /\
    position entry <= position settlement /\ position settlement <= position driver /\
    position driver_return <= position driver /\ position driver <= position ack.
Proof.
  cbn zeta. intros Scheduled Entered Returned Settled Driver Ack Checked.
  apply checked_observed_release_has_exact_order in Checked
    as (consumer & Present & SameSchedule & SameEntry & _ & SameReturn & SameDriverResult
      & SameResult & _ & SameAck & _ & Order & ReturnOrder & Entry & Consumes & DriverEnd & Acknowledges).
  rewrite SameSchedule in Scheduled. rewrite SameEntry in Entered.
  rewrite SameReturn, SameDriverResult in Returned.
  rewrite SameResult in Settled. rewrite SameAck in Ack.
  repeat split; try assumption.
  exists consumer. repeat split; try assumption.
  now apply Driver.
Qed.

Example rejects_swapped_release_rows_and_preserves_both_outcomes :
  let expected := invocation 1 2 3 in
  let other := invocation 1 2 8 in
  let path := ViaWrapper (AwaitBeforeExit 9 4) in
  let consumer := Some (event_at 5 (result_consumed expected 7 Rejected)) in
  let observe scheduled driver result driver_event acknowledged ack_at :=
    release_observed (event_at 0 scheduled) (event_at 2 (receipt expected 4))
      (event_at 1 (receipt driver 7)) (event_at 4 (result_settled result Fulfilled))
      driver_event (event_at ack_at acknowledged) in
  check_observed_release expected path AwaitResult (observe expected expected 4 consumer expected 6) = true /\
  check_observed_release expected path AwaitResult (observe other expected 4 consumer expected 6) = false /\
  check_observed_release expected path AwaitResult (observe expected other 4 consumer expected 6) = false /\
  check_observed_release expected path AwaitResult (observe expected expected 5 consumer expected 6) = false /\
  check_observed_release expected path AwaitResult (observe expected expected 4 consumer other 6) = false /\
  check_observed_release expected path AwaitResult (observe expected expected 4 consumer expected 3) = false /\
  check_observed_release expected path AwaitResult (observe expected expected 4 None expected 6) = false /\
  check_observed_release expected path AwaitResult
    (observe expected expected 4 (Some (event_at 5 (result_consumed expected 6 Rejected))) expected 6) = false /\
  check_observed_release expected path Detached (observe expected expected 4 consumer expected 6) = false.
Proof. repeat split; reflexivity. Qed.

End CheckedDriverRelease.

Print Assumptions CheckedDriverRelease.checked_provider_ack_follows_exact_release.
Print Assumptions CheckedDriverRelease.checked_observed_release_has_exact_order.
Print Assumptions CheckedDriverRelease.checked_observed_release_attests_host_receipt.
