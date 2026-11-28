(** Executable membership checking for the invocation lifetime relation.
    The caller supplies the dispatch observation and base teardown guard. *)
From Stdlib Require Import List PeanoNat Bool.
Require Import InvocationLifetime.
Import ListNotations.

Module Checker.
Import Invocation.

Definition generation_eq_dec (a b : GenerationPhase) : {a = b} + {a <> b}.
Proof. decide equality. Defined.

Definition phase_eq_dec (a b : InvocationPhase) : {a = b} + {a <> b}.
Proof. decide equality. Defined.

Definition resource_eq_dec (a b : ResourcePhase) : {a = b} + {a <> b}.
Proof. decide equality. Defined.

Definition matches {A} (eq_dec : forall x y : A, {x = y} + {x <> y}) (actual wanted : A) :=
  if eq_dec actual wanted then true else false.

Lemma matches_spec {A} eq_dec (actual wanted : A) :
  matches eq_dec actual wanted = true <-> actual = wanted.
Proof. unfold matches; destruct (eq_dec actual wanted); intuition discriminate. Qed.

Definition lookup_matches {A} eq_dec (actual : option A) (wanted : A) :=
  match actual with Some a => matches eq_dec a wanted | None => false end.

Lemma lookup_matches_spec {A} eq_dec (actual : option A) (wanted : A) :
  lookup_matches eq_dec actual wanted = true <-> actual = Some wanted.
Proof.
  destruct actual; cbn [lookup_matches]; [rewrite matches_spec; intuition congruence|].
  intuition discriminate.
Qed.

Definition enterb s := matches phase_eq_dec (phase s) Running && negb (revoked s).
Definition liveb s := negb (matches phase_eq_dec (phase s) Acknowledged).
Definition resource_terminalb r :=
  match r with Refused | Released | Leaked => true | _ => false end.
Definition drainedb s := forallb negb (running_work s) && forallb resource_terminalb (resources s).
Definition cleanup_allowedb s reason :=
  match reason with
  | BodyEnded => matches phase_eq_dec (phase s) Finishing
  | SignalRevoked => revoked s
  | ProjectionRefused => true
  end.

Lemma enterb_spec s : enterb s = true <-> may_enter s.
Proof. unfold enterb, may_enter. now rewrite andb_true_iff, matches_spec, negb_true_iff. Qed.

Lemma liveb_spec s : liveb s = true <-> live s.
Proof.
  unfold liveb, live. rewrite negb_true_iff.
  unfold matches. destruct (phase_eq_dec (phase s) Acknowledged); intuition discriminate.
Qed.

Lemma resource_terminalb_spec r : resource_terminalb r = true <-> terminal_resource r.
Proof. destruct r; cbn [resource_terminalb terminal_resource]; split; try discriminate;
  intros Hyp; try reflexivity; try (now left); try (now right; left); try (now right; right);
  destruct Hyp as [Hyp | [Hyp | Hyp]]; discriminate. Qed.

Lemma forallb_Forall {A} (f : A -> bool) (P : A -> Prop) items :
  (forall x, f x = true <-> P x) -> forallb f items = true <-> Forall P items.
Proof.
  intros Spec. rewrite forallb_forall, Forall_forall.
  split; intros All x Member; now apply Spec, All.
Qed.

Lemma drainedb_spec s : drainedb s = true <-> drained s.
Proof.
  unfold drainedb, drained. rewrite andb_true_iff.
  rewrite (forallb_Forall negb _ _ negb_true_iff).
  now rewrite (forallb_Forall resource_terminalb _ _ resource_terminalb_spec).
Qed.

Lemma cleanup_allowedb_spec s reason :
  cleanup_allowedb s reason = true <-> cleanup_allowed s reason.
Proof. destruct reason; cbn [cleanup_allowedb cleanup_allowed]; try rewrite matches_spec; intuition. Qed.

Definition when {A} (guard : bool) (result : A) : option A :=
  if guard then Some result else None.

Lemma when_spec {A} guard (result after : A) :
  when guard result = Some after <-> guard = true /\ after = result.
Proof. unfold when; destruct guard; intuition congruence. Qed.

Definition local_next view s event : option Local :=
  let work := running_work s in
  let slots := resources s in
  let at_work ticket := lookup_matches bool_dec (nth_error work ticket) true in
  let at_resource ticket r := lookup_matches resource_eq_dec (nth_error slots ticket) r in
  let start ticket allowed :=
    when (enterb s && Nat.eqb ticket (length work) && allowed)
      (with_work s (work ++ [true])) in
  let write_resource ticket prior next :=
    when (at_resource ticket prior) (with_resources s (replace_at ticket next slots)) in
  match event with
  | StartCall service generation ticket =>
      start ticket (lookup_matches Nat.eq_dec (selected_provider view service) generation)
  | StartTracked ticket => start ticket true
  | FinishWork ticket =>
      when (at_work ticket) (with_work s (replace_at ticket false work))
  | ReserveResource driver ticket =>
      when (enterb s && Nat.eqb ticket (length slots) && existsb (Nat.eqb driver) (permitted_resources view))
        (with_resources s (slots ++ [Awaiting]))
  | AcquisitionSucceeded ticket => write_resource ticket Awaiting Owned
  | AcquisitionRefused ticket => write_resource ticket Awaiting Refused
  | ClaimCleanup ticket reason =>
      when (cleanup_allowedb s reason && at_resource ticket Owned)
        (with_resources s (replace_at ticket Releasing slots))
  | FinishCleanup ticket leaked =>
      write_resource ticket Releasing (if leaked then Leaked else Released)
  | Signal => Some (local (phase s) true work slots)
  | BodyFinished => when (matches phase_eq_dec (phase s) Running) (with_phase s Finishing)
  | Acknowledge => when (matches phase_eq_dec (phase s) Finishing && drainedb s)
      (with_phase s Acknowledged)
  end.

Lemma matches_memberb value values :
  existsb (Nat.eqb value) values = true <-> In value values.
Proof.
  rewrite existsb_exists. split.
  - intros (x & Member & Eq). apply Nat.eqb_eq in Eq. now subst x.
  - intros Member. exists value; auto using Nat.eqb_refl.
Qed.

Theorem local_next_sound view before event after :
  local_next view before event = Some after -> local_step view before event after.
Proof.
  destruct event; cbn [local_next];
    repeat rewrite ?when_spec, ?andb_true_iff, ?enterb_spec, ?lookup_matches_spec,
      ?Nat.eqb_eq, ?matches_memberb, ?cleanup_allowedb_spec, ?matches_spec, ?drainedb_spec;
    intros Accepted;
    repeat match goal with H : _ /\ _ |- _ => destruct H end;
    try injection Accepted as <-; subst;
    solve [constructor; assumption].
Qed.

Theorem local_next_complete view before event after :
  local_step view before event after -> local_next view before event = Some after.
Proof.
  destruct 1; cbn [local_next];
    repeat rewrite ?when_spec, ?andb_true_iff, ?enterb_spec, ?lookup_matches_spec,
      ?Nat.eqb_eq, ?matches_memberb, ?cleanup_allowedb_spec, ?matches_spec, ?drainedb_spec;
    intuition.
Qed.

(** The finite support records every ID successfully admitted so far. This
    lets the absence-of-holders guard quantify over the actual relation's
    functional invocation map without giving the adapter a holder oracle. *)
Record CheckedState := checked {
  model : State;
  admitted : list nat
}.

Definition start := checked initial [].
Definition covers s :=
  forall i view status, invocations (model s) i = Some (view, status) -> In i (admitted s).

Definition holdsb s g :=
  existsb (fun i =>
    match invocations (model s) i with
    | Some (view, status) => liveb status && existsb (Nat.eqb g) (pins view)
    | None => false
    end) (admitted s).

Lemma holdsb_spec s g : covers s -> (holdsb s g = true <-> held (model s) g).
Proof.
  intros Cover. unfold holdsb; rewrite existsb_exists. split.
  - intros (i & _ & Present).
    destruct (invocations (model s) i) as [[view status]|] eqn:At; [|discriminate].
    rewrite andb_true_iff, liveb_spec, matches_memberb in Present.
    exists i, view, status. tauto.
  - intros (i & view & status & At & Live & Pinned).
    exists i; split; [eapply Cover; exact At|].
    rewrite At, andb_true_iff, liveb_spec, matches_memberb. tauto.
Qed.

Definition availableb (s : State) view :=
  forallb (fun g => matches generation_eq_dec (generation_phase s g) Accepting) (pins view).

Lemma availableb_spec s view :
  availableb s view = true <->
    forall generation, In generation (pins view) -> generation_phase s generation = Accepting.
Proof.
  unfold availableb; rewrite forallb_forall.
  split; intros Available g Member; specialize (Available g Member).
  - now apply matches_spec in Available.
  - apply (proj2 (matches_spec _ _ _)); exact Available.
Qed.

Section Parameters.
  Context (resolve : State -> nat -> option Snapshot).
  Context (base_readyb : State -> nat -> bool).
  Local Abbreviation related := (step resolve (fun s g => base_readyb s g = true)).

  Definition next (s : CheckedState) action : option CheckedState :=
    let before := model s in
    let is_phase g p := matches generation_eq_dec (generation_phase before g) p in
    let set_generation g p := checked (at_generation before g p) (admitted s) in
    let set_invocation i view status ids := checked (at_invocation before i view status) ids in
    match action with
    | PublishGeneration g => when (is_phase g Unpublished) (set_generation g Accepting)
    | CloseGeneration g => when (is_phase g Accepting) (set_generation g Closing)
    | DisposeGeneration g =>
        when (is_phase g Closing && base_readyb before g && negb (holdsb s g))
          (set_generation g Disposed)
    | Admit i request =>
        match invocations before i, resolve before request with
        | None, Some view =>
            when (availableb before view) (set_invocation i view running (i :: admitted s))
        | _, _ => None
        end
    | Perform i event =>
        match invocations before i with
        | Some (view, status) =>
            if liveb status then
              option_map (fun status' => set_invocation i view status' (admitted s))
                (local_next view status event)
            else None
        | None => None
        end
    end.

  Theorem next_sound before action after :
    covers before -> next before action = Some after ->
    related (model before) action (model after) /\ covers after.
  Proof.
    intros Cover. destruct action as [g|g|g|i request|i event]; cbn [next].
    - rewrite when_spec, matches_spec. intros [Phase ->].
      split; [constructor; assumption|exact Cover].
    - rewrite when_spec, matches_spec. intros [Phase ->].
      split; [constructor; assumption|exact Cover].
    - rewrite when_spec, !andb_true_iff, matches_spec, negb_true_iff.
      intros [[[Phase Ready] Unheld] ->]. split; [|exact Cover].
      constructor; try assumption.
      intros Held. apply (holdsb_spec before g Cover) in Held. congruence.
    - destruct (invocations (model before) i) as [[old status]|] eqn:Fresh; [discriminate|].
      destruct (resolve (model before) request) as [view|] eqn:Resolved; [|discriminate].
      rewrite when_spec, availableb_spec. intros [Available ->].
      split; [constructor; assumption|].
      intros query found current Present.
      cbn [model admitted at_invocation invocations] in *.
      destruct (Nat.eq_dec query i) as [->|Different]; [now left|].
      rewrite update_different in Present by exact Different.
      right; eapply Cover; exact Present.
    - destruct (invocations (model before) i) as [[view status]|] eqn:At; [|discriminate].
      destruct (liveb status) eqn:Live; [|discriminate].
      destruct (local_next view status event) as [status'|] eqn:Local; [|discriminate].
      intros Accepted. injection Accepted as <-.
      split.
      + eapply perform; [exact At|now apply liveb_spec in Live|].
        eapply local_next_sound; exact Local.
      + intros query found current Present. cbn [model admitted at_invocation invocations] in *.
        destruct (Nat.eq_dec query i) as [->|Different].
        * eapply Cover; exact At.
        * rewrite update_different in Present by exact Different.
          eapply Cover; exact Present.
  Qed.

  Theorem next_complete before action after :
    covers before -> related (model before) action after ->
    exists target, next before action = Some target /\ model target = after.
  Proof.
    intros Cover Step. remember (model before) as original eqn:Original.
    destruct Step; subst s; cbn [next].
    - eexists; split; [rewrite when_spec, matches_spec|]; reflexivity || tauto.
    - eexists; split; [rewrite when_spec, matches_spec|]; reflexivity || tauto.
    - exists (checked (at_generation (model before) g Disposed) (admitted before)).
      split; [|reflexivity].
      rewrite when_spec, !andb_true_iff, matches_spec, negb_true_iff.
      repeat split; try assumption.
      destruct (holdsb before g) eqn:Held; [|reflexivity].
      apply (holdsb_spec before g Cover) in Held. contradiction.
    - rewrite H, H0.
      exists (checked (at_invocation (model before) i view running) (i :: admitted before)).
      split; [|reflexivity].
      rewrite when_spec, availableb_spec. auto.
    - rewrite H, (proj2 (liveb_spec _) H0), (local_next_complete _ _ _ _ H1). eexists; split; reflexivity.
  Qed.
End Parameters.

(** The executable command carries exactly the external premise for its
    transition. Disposal still checks the state for invocation holders. *)
Inductive Command :=
| Publish (generation : nat)
| Close (generation : nat)
| Dispose (generation : nat) (base_ready : bool)
| AdmitCaptured (invocation : nat) (view : option Snapshot)
| InvocationEvent (invocation : nat) (event : LocalAction).

Definition command_action command :=
  match command with
  | Publish g => PublishGeneration g
  | Close g => CloseGeneration g
  | Dispose g _ => DisposeGeneration g
  | AdmitCaptured i _ => Admit i i
  | InvocationEvent i action => Perform i action
  end.

Definition observed_dispatch command (_ : State) request :=
  match command with
  | AdmitCaptured expected view => if Nat.eqb request expected then view else None
  | _ => None
  end.

Definition observed_ready command (_ : State) generation :=
  match command with
  | Dispose expected ready => Nat.eqb generation expected && ready
  | _ => false
  end.

Definition apply_command s command :=
  next (observed_dispatch command) (observed_ready command) s (command_action command).

Theorem apply_command_sound before command after :
  covers before -> apply_command before command = Some after ->
  step (observed_dispatch command) (fun s g => observed_ready command s g = true)
    (model before) (command_action command) (model after) /\ covers after.
Proof. apply next_sound. Qed.

Lemma start_covers : covers start.
Proof. intros i view status Present; discriminate. Qed.

(** Replay evaluates any sequence of proposals. A refused proposal leaves
    the finite state unchanged. Every accepted proposal preserves coverage
    and belongs to the original lifetime relation with its observed guard. *)
Definition replay_one s command :=
  match apply_command s command with
  | Some after => (true, after)
  | None => (false, s)
  end.

Definition command_observed s command :=
  step (observed_dispatch command) (fun s g => observed_ready command s g = true)
    s (command_action command).

(** The runtime refinement can provide one dispatch resolver and base
    relation for all observations. A checked step can be transferred to
    those when their corresponding input facts are justified. *)
Definition observed_premises (resolve : State -> nat -> option Snapshot) base_ready s command : Prop :=
  match command with
  | AdmitCaptured i view =>
      forall chosen, view = Some chosen -> resolve s i = Some chosen
  | Dispose g ready => ready = true -> base_ready s g
  | _ => True
  end.

Theorem command_against_supplied_premises resolve base_ready before command after :
  observed_premises resolve base_ready before command ->
  command_observed before command after ->
  step resolve base_ready before (command_action command) after.
Proof.
  destruct command; cbn [observed_premises command_observed command_action];
    intros Premises Observed; inversion Observed; subst; try (constructor; assumption).
  - apply dispose; try assumption. apply Premises.
    match goal with Ready : observed_ready _ _ _ = true |- _ =>
      cbn [observed_ready] in Ready; now rewrite Nat.eqb_refl in Ready
    end.
  - eapply admit; try eassumption. apply Premises.
    match goal with Resolved : observed_dispatch _ _ _ = Some _ |- _ =>
      cbn [observed_dispatch] in Resolved; now rewrite Nat.eqb_refl in Resolved
    end.
  - eapply perform; eassumption.
Qed.

Theorem replay_one_spec s command accepted target :
  covers s -> replay_one s command = (accepted, target) ->
  covers target /\
  (if accepted then command_observed (model s) command (model target)
   else target = s /\ forall after, ~ command_observed (model s) command after).
Proof.
  intros Cover. unfold replay_one.
  destruct (apply_command s command) as [after|] eqn:Checked; intros Reply;
    injection Reply as <- <-.
  - apply apply_command_sound in Checked as [Step Covered]; [auto|assumption].
  - split; [assumption|]. split; [reflexivity|].
    intros after Step.
    destruct (next_complete _ _ _ _ _ Cover Step) as (candidate & Found & _).
    unfold apply_command in Checked. congruence.
Qed.

Fixpoint replay s commands : list bool * CheckedState :=
  match commands with
  | [] => ([], s)
  | command :: tail =>
      let '(accepted, after) := replay_one s command in
      let '(replies, final) := replay after tail in
      (accepted :: replies, final)
  end.

Inductive ObservedReplay : State -> list Command -> list bool -> State -> Prop :=
| observed_empty s : ObservedReplay s [] [] s
| observed_accept s command target commands replies final :
    command_observed s command target ->
    ObservedReplay target commands replies final ->
    ObservedReplay s (command :: commands) (true :: replies) final
| observed_refuse s command commands replies final :
    (forall after, ~ command_observed s command after) ->
    ObservedReplay s commands replies final ->
    ObservedReplay s (command :: commands) (false :: replies) final.

Theorem replay_sound s commands replies final :
  covers s -> replay s commands = (replies, final) ->
  ObservedReplay (model s) commands replies (model final).
Proof.
  revert s replies final. induction commands as [|command tail IH]; intros s replies final Cover Reply.
  - cbn in Reply. injection Reply as <- <-. constructor.
  - cbn [replay] in Reply.
    destruct (replay_one s command) as [accepted target] eqn:One.
    destruct (replay target tail) as [other result] eqn:Rest.
    injection Reply as <- <-.
    apply (replay_one_spec s command _ _ Cover) in One as [Target Sound].
    apply (IH _ _ _ Target) in Rest.
    destruct accepted.
    + econstructor; eassumption.
    + destruct Sound as [-> Refused]. now constructor.
Qed.

Fixpoint accepted_actions commands replies : list Action :=
  match commands, replies with
  | command :: tail, true :: rest => command_action command :: accepted_actions tail rest
  | _ :: tail, false :: rest => accepted_actions tail rest
  | _, _ => []
  end.

(** Only successful proposals need an external premise. The state passed
    to that premise is the actual checked predecessor for the proposal. *)
Fixpoint checked_premises resolve base_ready s commands : Prop :=
  match commands with
  | [] => True
  | command :: tail =>
      match apply_command s command with
      | Some after => observed_premises resolve base_ready (model s) command /\
          checked_premises resolve base_ready after tail
      | None => checked_premises resolve base_ready s tail
      end
  end.

Theorem replay_against_supplied_premises resolve base_ready s commands replies final :
  covers s ->
  replay s commands = (replies, final) ->
  checked_premises resolve base_ready s commands ->
  execution resolve base_ready (model s) (accepted_actions commands replies) (model final).
Proof.
  revert s replies final. induction commands as [|command tail IH];
    intros s replies final Cover Reply Premises.
  - cbn in Reply. injection Reply as <- <-. constructor.
  - cbn [replay] in Reply. unfold replay_one in Reply. cbn [checked_premises] in Premises.
    destruct (apply_command s command) as [after|] eqn:Checked.
    + destruct (replay after tail) as [rest target] eqn:Rest.
      injection Reply as <- <-.
      destruct Premises as [Here Tail].
      apply apply_command_sound in Checked as [Step Covered]; [|assumption].
      econstructor.
      * eapply command_against_supplied_premises; eassumption.
      * eapply IH; eassumption.
    + destruct (replay s tail) as [rest target] eqn:Rest.
      injection Reply as <- <-.
      cbn [accepted_actions]. eapply IH; eassumption.
Qed.

Corollary initial_replay_against_supplied_premises resolve base_ready commands replies final :
  replay start commands = (replies, final) ->
  checked_premises resolve base_ready start commands ->
  execution resolve base_ready initial (accepted_actions commands replies) (model final).
Proof. apply replay_against_supplied_premises, start_covers. Qed.

Theorem replay_preserves_pins s commands replies final :
  covers s -> pins_present (model s) -> replay s commands = (replies, final) ->
  covers final /\ pins_present (model final).
Proof.
  revert s replies final. induction commands as [|command tail IH]; intros s replies final Cover Pins Reply.
  - cbn in Reply. injection Reply as <- <-. auto.
  - cbn [replay] in Reply.
    destruct (replay_one s command) as [accepted target] eqn:One.
    destruct (replay target tail) as [other result] eqn:Rest.
    injection Reply as <- <-.
    apply (replay_one_spec s command _ _ Cover) in One as [Target Sound].
    eapply (IH _ _ _ Target); [|exact Rest].
    destruct accepted; [eapply no_early_disposal; eassumption|].
    destruct Sound as [-> _]. exact Pins.
Qed.

Corollary replay_initial_preserves_pins commands replies final :
  replay start commands = (replies, final) -> covers final /\ pins_present (model final).
Proof.
  apply replay_preserves_pins; [exact start_covers|].
  intros g (i & view & status & At & _). discriminate.
Qed.
End Checker.

From Stdlib Require Extraction ExtrOcamlBasic ExtrOcamlNatInt.
Extraction Language OCaml.
Set Extraction Output Directory ".".
Extraction "invocation_reference.ml" Checker.start Checker.replay_one.
