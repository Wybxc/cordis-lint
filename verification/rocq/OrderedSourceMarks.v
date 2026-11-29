(** Check independently attested source stacks against an existing ordered
    invocation. Marks refine only acceptance, with the physical forward
    interpreted by J.next and the used-guard read treated as a stutter. *)
From Stdlib Require Import List Bool PeanoNat.
Require JointLifecycle JointDirectProjection OrderedContinuationHistory OrderedWitnessAuthority
  SourceScopeRefinement.
Import ListNotations.

Module MarkedOrdered.
Module J := JointLifecycle.JointReplay.
Module D := DirectLifecycle.DirectReplay.
Module C := InvocationReplay.Checker.
Module H := OrderedContinuationHistory.OrderedHistory.
Module W := OrderedWitnessAuthority.OrderedWitness.
Module S := SourceScopeRefinement.SourceFork.
Module DP := JointDirectProjection.DirectProjection.

Record Frame := frame {
  frame_request : nat;
  frame_index : nat;
  frame_call : nat;
  frame_work : nat
}.

Definition forward (at_frame : Frame) :=
  J.OrderedNext (frame_request at_frame) (frame_index at_frame)
    (frame_call at_frame) (frame_work at_frame).

Inductive AttemptKind := Forward | Refusal.

Definition frame_eq : forall a b : Frame, {a = b} + {a <> b}.
Proof. decide equality; apply Nat.eq_dec. Defined.
Definition origin_eq : forall a b : S.Origin, {a = b} + {a <> b}.
Proof. decide equality; apply Nat.eq_dec. Defined.
Definition kind_eq : forall a b : AttemptKind, {a = b} + {a <> b}.
Proof. decide equality. Defined.

Section Marks.
Context {Script Range : Type}.
Context (script_eq : forall a b : Script, {a = b} + {a <> b}).
Context (range_eq : forall a b : Range, {a = b} + {a <> b}).

(** A script may carry content identity as supplied by the host. Range is
    the normalized source point or span, not an inferred runtime position. *)
Record Site := site { script : Script; range : Range }.
Record Path := path { leaf : Site; via : list Site }.

Record SourcePair := source_pair {
  source_registration : Site;
  selected_registration : S.Origin;
  first_path : Path;
  refused_path : Path
}.

Record Mark := mark {
  mark_kind : AttemptKind;
  mark_frame : Frame;
  mark_registration : Site;
  mark_origin : S.Origin;
  mark_path : Path
}.

Definition site_eq : forall a b : Site, {a = b} + {a <> b}.
Proof. decide equality; assumption. Defined.
Definition path_eq : forall a b : Path, {a = b} + {a <> b}.
Proof. decide equality; [apply list_eq_dec|]; apply site_eq. Defined.

Definition expected_path pair kind :=
  match kind with Forward => first_path pair | Refusal => refused_path pair end.

Definition agrees pair kind attempt :=
  C.matches kind_eq (mark_kind attempt) kind &&
  C.matches site_eq (mark_registration attempt) (source_registration pair) &&
  C.matches origin_eq (mark_origin attempt) (selected_registration pair) &&
  C.matches path_eq (mark_path attempt) (expected_path pair kind).

Definition owns_pending_frame state attempt :=
  S.selected_origin state (frame_call (mark_frame attempt)) (mark_origin attempt).

Definition before_first state pair attempt :=
  if agrees pair Forward attempt && owns_pending_frame state attempt
  then J.next state (forward (mark_frame attempt))
  else None.

(** There is no transition for a refusal. Existing physical checks supply
    the exact redeemed work and require the marked invocation to remain
    pending for this source-observation profile. *)
Definition before_refusal state pair first attempt :=
  if agrees pair Refusal attempt && owns_pending_frame state attempt &&
     C.matches frame_eq (mark_frame attempt) (mark_frame first) &&
     C.lookup_matches Nat.eq_dec
       (H.observed_redemption state (frame_request (mark_frame attempt))
         (frame_index (mark_frame attempt)) (frame_call (mark_frame attempt)))
       (frame_work (mark_frame attempt))
  then Some state
  else None.

Lemma agrees_exact pair kind attempt :
  agrees pair kind attempt = true <->
  mark_kind attempt = kind /\ mark_registration attempt = source_registration pair /\
  mark_origin attempt = selected_registration pair /\
  mark_path attempt = expected_path pair kind.
Proof.
  unfold agrees. repeat rewrite andb_true_iff.
  repeat rewrite C.matches_spec. tauto.
Qed.

Theorem first_mark_erasure state pair attempt after :
  before_first state pair attempt = Some after <->
  agrees pair Forward attempt = true /\ owns_pending_frame state attempt = true /\
  J.next state (forward (mark_frame attempt)) = Some after.
Proof.
  unfold before_first.
  destruct (agrees pair Forward attempt), (owns_pending_frame state attempt);
    cbn; intuition discriminate.
Qed.

Theorem refusal_mark_is_exact_stutter state pair first attempt after :
  before_refusal state pair first attempt = Some after <->
  agrees pair Refusal attempt = true /\ owns_pending_frame state attempt = true /\
  mark_frame attempt = mark_frame first /\
  H.observed_redemption state (frame_request (mark_frame attempt))
    (frame_index (mark_frame attempt)) (frame_call (mark_frame attempt)) =
      Some (frame_work (mark_frame attempt)) /\
  after = state.
Proof.
  unfold before_refusal. remember (_ && _ && _ && _) as test eqn:Test.
  assert (Valid : test = true <->
    agrees pair Refusal attempt = true /\ owns_pending_frame state attempt = true /\
    mark_frame attempt = mark_frame first /\
    H.observed_redemption state (frame_request (mark_frame attempt))
      (frame_index (mark_frame attempt)) (frame_call (mark_frame attempt)) =
        Some (frame_work (mark_frame attempt))).
  { rewrite Test, !andb_true_iff, C.matches_spec, C.lookup_matches_spec. tauto. }
  destruct test; split.
  - intros [= <-]. destruct (proj1 Valid eq_refl) as [A [B [F Used]]]. auto.
  - intros (_ & _ & _ & _ & ->). reflexivity.
  - discriminate.
  - intros (A & B & F & Used & _). assert (false = true) by (apply Valid; auto). discriminate.
Qed.

Lemma forward_keeps_direct_holder state at_frame after :
  J.next state (forward at_frame) = Some after -> J.direct after = J.direct state.
Proof.
  intro Accepted. apply DP.combined_step_keeps_exact_direct_state in Accepted.
  unfold forward in Accepted. exact Accepted.
Qed.

(** Both marked cuts are on one existing run. Recover the same previously
    admitted physical holder at both marks without requiring FinishWork
    between them. This covers the synchronous refusal observation. *)
Theorem marked_pair_agrees_on_source_and_same_pending_holder
    before forwarded refused refused_after pair first repeat intervening :
  W.historically_admitted (J.direct before) (frame_call (mark_frame first)) ->
  before_first before pair first = Some forwarded ->
  J.AcceptedTrace forwarded intervening refused ->
  before_refusal refused pair first repeat = Some refused_after ->
  exists call,
    mark_kind first = Forward /\ mark_kind repeat = Refusal /\
    mark_registration first = source_registration pair /\
    mark_registration repeat = source_registration pair /\
    mark_path first = first_path pair /\ mark_path repeat = refused_path pair /\
    mark_frame first = mark_frame repeat /\
    mark_origin first = selected_registration pair /\
    mark_origin repeat = selected_registration pair /\
    W.pending (J.direct before) (frame_call (mark_frame first)) = Some call /\
    W.pending (J.direct refused) (frame_call (mark_frame first)) = Some call /\
    D.handler_owner call = S.source_owner (selected_registration pair) /\
    D.registry_generation call = S.source_registry (selected_registration pair) /\
    D.registration_token call = S.source_registration (selected_registration pair) /\
    J.next before (forward (mark_frame first)) = Some forwarded /\
    (forall proposed_call proposed_work,
      J.next refused (J.OrderedNext (frame_request (mark_frame first))
        (frame_index (mark_frame first)) proposed_call proposed_work) = None) /\
    refused_after = refused.
Proof.
  intros Known First Between Repeat.
  apply first_mark_erasure in First as (FirstSource & FirstOrigin & ForwardStep).
  apply refusal_mark_is_exact_stutter in Repeat
    as (RepeatSource & RefusalOrigin & SameFrame & Redeemed & Stutter).
  apply agrees_exact in FirstSource as (FirstKind & FirstRegistration & FirstStamp & FirstPath).
  apply agrees_exact in RepeatSource as (RepeatKind & RepeatRegistration & RepeatStamp & RepeatPath).
  unfold owns_pending_frame in RefusalOrigin. apply S.selected_origin_spec in RefusalOrigin
    as (call & Pending & Owner & Provider & Registration).
  rewrite SameFrame in Pending, Redeemed. rewrite RepeatStamp in Owner, Provider, Registration.
  pose proof (forward_keeps_direct_holder _ _ _ ForwardStep) as Held.
  assert (PreviouslyUsed : W.historically_admitted (J.direct forwarded)
    (frame_call (mark_frame first))) by now rewrite Held.
  pose proof (proj2 (W.accepted_trace_preserves_call_history _ _ _ _ Between PreviouslyUsed)
    _ Pending) as SameHolder.
  rewrite Held in SameHolder.
  exists call. repeat split; try assumption; try congruence.
  intros proposed_call proposed_work.
  now apply (H.observed_redemption_refuses_a_second_success _ _ _ _ _ _ _ Redeemed).
Qed.

Corollary mixed_frame_cannot_mark_refusal state pair first repeat :
  mark_frame repeat <> mark_frame first ->
  before_refusal state pair first repeat = None.
Proof.
  intros Distinct. destruct (before_refusal state pair first repeat) as [after|] eqn:Checked;
    [|reflexivity].
  apply refusal_mark_is_exact_stutter in Checked as (_ & _ & Same & _). contradiction.
Qed.

Corollary acknowledged_physical_holder_cannot_mark_source_repeat state pair first repeat :
  W.pending (J.direct state) (frame_call (mark_frame repeat)) = None ->
  before_refusal state pair first repeat = None.
Proof.
  intros Closed. destruct (before_refusal state pair first repeat) as [after|] eqn:Checked;
    [|reflexivity].
  apply refusal_mark_is_exact_stutter in Checked as (_ & Owns & _).
  unfold owns_pending_frame in Owns.
  apply S.selected_origin_spec in Owns as (row & Pending & _).
  unfold W.pending in Closed. congruence.
Qed.

(** The exact owned registration is checked by the original selected
    CallEvent, independently of source marks. The source-annotation check
    cannot move either occurrence onto a different pending holder. *)
Theorem marked_pair_refines_actual_selected_admission
    selected admitted before forwarded refused refused_after
    request index call ticket pair first repeat batch pins prior history entry_word intervening :
  mark_frame first = frame request index call ticket ->
  J.AcceptedTrace J.initial history selected ->
  D.active_batch (D.routing_state (J.direct selected)) = Some batch ->
  J.ordered_chain_at (J.pending_ordered selected) request = Some prior ->
  index = length (J.ordered_receipts prior) ->
  J.next selected (J.Lifecycle (D.CallEvent request call
    (S.source_owner (selected_registration pair)) (S.source_registry (selected_registration pair))
    (S.source_registration (selected_registration pair)) pins)) = Some admitted ->
  J.AcceptedTrace admitted entry_word before ->
  before_first before pair first = Some forwarded ->
  J.AcceptedTrace forwarded intervening refused ->
  before_refusal refused pair first repeat = Some refused_after ->
  exists (physical : D.Call) episode item lane snapshot,
    D.episode_at (J.direct selected) (S.source_owner (selected_registration pair)) = Some episode /\
    D.get (D.journal episode) (S.source_registration (selected_registration pair)) = Some item /\
    D.kind item = D.Registry /\
    D.binding item = Some (lane, S.source_registry (selected_registration pair)) /\
    D.handler_owner physical = S.source_owner (selected_registration pair) /\
    D.registry_generation physical = S.source_registry (selected_registration pair) /\
    D.registration_token physical = S.source_registration (selected_registration pair) /\
    W.pending (J.direct admitted) call = Some physical /\
    W.pending (J.direct before) call = Some physical /\
    W.pending (J.direct refused) call = Some physical /\
    D.get (J.ordered_location (J.pending_ordered before)) call = Some (request, index) /\
    J.snapshot (J.lifecycle selected) physical = Some snapshot /\
    J.I.step (J.resolve request snapshot) (fun _ => J.base_ready (J.direct selected))
      (C.model (J.invocation (J.lifecycle selected))) (J.I.Admit call request)
      (C.model (J.invocation (J.lifecycle admitted))) /\
    J.next before (J.OrderedNext request index call ticket) = Some forwarded /\
    H.observed_redemption refused request index call = Some ticket /\
    refused_after = refused.
Proof.
  intros Frame History Lock Chain Index Admit Travel First Between Repeat.
  destruct (W.accepted_admission_has_owned_registration _ _ _ _ _ _ _ _ _ Lock Admit)
    as (_ & _ & episode & item & lane & physical & _ & _ & _ & _ & _ &
      Episode & Item & Kind & Binding & Used & AtAdmission & Owner & Registry & Token).
  destruct (W.accepted_trace_preserves_call_history _ _ _ _ Travel Used) as [Past Back].
  assert (Known : W.historically_admitted (J.direct before) (frame_call (mark_frame first)))
    by now rewrite Frame.
  destruct (marked_pair_agrees_on_source_and_same_pending_holder _ _ _ _ _ _ _ _
    Known First Between Repeat)
    as (present & _ & _ & _ & _ & _ & _ & _ & _ & _ & PresentBefore & PresentRefusal & _ & _ & _ & Move & _ & Stutter).
  rewrite Frame in PresentBefore, PresentRefusal, Move. cbn in PresentBefore, PresentRefusal.
  pose proof (Back _ PresentBefore) as Same.
  rewrite AtAdmission in Same. injection Same as <-.
  pose proof (proj2 (J.ordered_admission_reserves_actual_call_at_next_slot _ _ _ _ _ _ _ _ _ Chain Admit)) as Slot.
  rewrite <- Index in Slot.
  pose proof (W.joined_trace_retains_call_location _ _ _ _ _ Travel Slot) as Kept.
  pose proof (W.joined_trace_from_init_lifetime_safe _ _ History) as Safe.
  destruct (W.accepted_call_projects_exact_invocation _ _ _ _ _ _ _ _ _
    (proj1 Safe) Admit AtAdmission) as (snapshot & Snapshot & RealAdmit & _).
  apply refusal_mark_is_exact_stutter in Repeat as (_ & _ & EqualFrame & Saved & _).
  rewrite EqualFrame, Frame in Saved.
  exists physical, episode, item, lane, snapshot. repeat split; assumption.
Qed.
End Marks.
End MarkedOrdered.

Print Assumptions MarkedOrdered.first_mark_erasure.
Print Assumptions MarkedOrdered.refusal_mark_is_exact_stutter.
Print Assumptions MarkedOrdered.marked_pair_agrees_on_source_and_same_pending_holder.
Print Assumptions MarkedOrdered.marked_pair_refines_actual_selected_admission.
