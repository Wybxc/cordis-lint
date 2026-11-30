(** Candidate coverage and invocation admission provide separate evidence.
    The bridge relates an independently authenticated source plan to an
    accepted physical batch. Existing JointReplay transitions preserve
    the association. The host supplies source and registration identities. *)
From Stdlib Require Import Bool List PeanoNat.
Require DirectLifecycle InvocationLifetime JellyHandoffDecision JointLifecycle
  OrderedBatchTrace OrderedContinuationHistory OrderedWitnessAuthority PublishedObservation.
Import ListNotations.

Module MiddlewareDecision.
Module D := DirectLifecycle.DirectReplay.
Module I := InvocationLifetime.Invocation.
Module J := JointLifecycle.JointReplay.
Module H := OrderedContinuationHistory.OrderedHistory.
Module A := JellyHandoffDecision.HandoffDecision.
Module B := OrderedBatchTrace.
Module W := OrderedWitnessAuthority.OrderedWitness.

Record NextSite := next_site {
  next_source : nat;
  next_slot : nat;
  explicit_input : bool
}.

Record Layer := layer {
  registration_source : nat;
  registration_slot : nat;
  activation_source : nat;
  grant_source : nat;
  body_source : nat;
  priority : nat;
  order_key : list nat;
  continuation : option NextSite
}.

Record Pipeline := pipeline {
  dispatch_source : nat;
  dispatch_slot : nat;
  use_source : nat;
  local_scope_source : nat;
  service_source : nat;
  selector_source : nat;
  layers : list Layer
}.

Definition next_site_eq (left right : NextSite) : {left = right} + {left <> right}.
Proof. decide equality; try apply Nat.eq_dec; apply Bool.bool_dec. Defined.

Definition layer_eq (left right : Layer) : {left = right} + {left <> right}.
Proof.
  decide equality; try apply Nat.eq_dec.
  - decide equality. apply next_site_eq.
  - apply list_eq_dec, Nat.eq_dec.
Defined.

Definition pipeline_eq (left right : Pipeline) : {left = right} + {left <> right}.
Proof. decide equality; try apply Nat.eq_dec; apply list_eq_dec, layer_eq. Defined.

Inductive Role :=
| Registration (plan : Pipeline) (entry : Layer)
| Dispatch (plan : Pipeline) (entry : Layer)
| Successor (plan : Pipeline) (entry : Layer) (at_site : NextSite) (following : Layer).

Definition role_eq (left right : Role) : {left = right} + {left <> right}.
Proof. decide equality; first [apply pipeline_eq | apply layer_eq | apply next_site_eq]. Defined.

Definition role_slot role :=
  match role with
  | Registration _ entry => registration_slot entry
  | Dispatch plan _ => dispatch_slot plan
  | Successor _ _ at_site _ => next_slot at_site
  end.

Definition target role :=
  match role with
  | Registration _ entry | Dispatch _ entry | Successor _ _ _ entry => body_source entry
  end.

Record Observation := observation {
  observed_role : Role;
  facts : A.SlotObservation
}.

Definition covers role row :=
  if role_eq (observed_role row) role then
    match A.expected (facts row) with
    | Some (slot, endpoint) =>
        (slot =? role_slot role) && (endpoint =? target role) &&
        A.authenticated (facts row) &&
        A.exact_facts (A.observed (facts row)) slot endpoint
    | None => false
    end
  else false.

Definition covered observations role :=
  match filter (fun row => role_slot (observed_role row) =? role_slot role) observations with
  | [row] => covers role row
  | _ => false
  end.

Fixpoint successor_roles plan entries :=
  match entries with
  | [] => []
  | entry :: rest =>
      match rest, continuation entry with
      | [], _ => []
      | following :: _, Some at_site =>
          Successor plan entry at_site following :: successor_roles plan rest
      | _ :: _, None => successor_roles plan rest
      end
  end.

Definition demands plan :=
  match layers plan with
  | [] => []
  | first :: _ =>
      Dispatch plan first :: map (Registration plan) (layers plan) ++
        successor_roles plan (layers plan)
  end.

Definition has_distinct_slots rows :=
  let fix distinct slots :=
    match slots with
    | [] => true
    | head :: rest => negb (existsb (Nat.eqb head) rest) && distinct rest
    end in
  distinct (map role_slot rows).

Definition verified complete source_supported plan observations :=
  complete && source_supported &&
  match rev (layers plan) with
  | [] => false
  | last :: _ =>
      match continuation last with
      | Some _ => false
      | None => has_distinct_slots (demands plan) &&
          forallb (covered observations) (demands plan)
      end
  end.

Theorem covered_role_retains_only_exact_authored_endpoint observations role :
  covered observations role = true ->
  exists row, In row observations /\ observed_role row = role /\
    A.expected (facts row) = Some (role_slot role, target role) /\
    A.authenticated (facts row) = true /\
    In (A.C.fact (role_slot role) (A.C.Known (target role))) (A.observed (facts row)) /\
    ~ In (A.C.fact (role_slot role) A.C.Open) (A.observed (facts row)) /\
    forall retained,
      In (A.C.fact (role_slot role) (A.C.Known retained)) (A.observed (facts row)) ->
      retained = target role.
Proof.
  unfold covered. destruct (filter _ observations) as [|row [|? ?]] eqn:Found; try discriminate.
  unfold covers. destruct (role_eq (observed_role row) role) as [Role|]; [|discriminate].
  destruct (A.expected (facts row)) as [[slot endpoint]|] eqn:Expected; [|discriminate].
  rewrite !andb_true_iff, !Nat.eqb_eq. intros (((Slot & Endpoint) & Auth) & Exact).
  subst slot endpoint. apply A.exact_facts_spec in Exact.
  assert (Present : In row (filter (fun row' => role_slot (observed_role row') =? role_slot role) observations))
    by now rewrite Found; left.
  apply filter_In in Present as [Present _]. exists row. tauto.
Qed.

Lemma verified_demands complete supported plan observations :
  verified complete supported plan observations = true ->
  forall role, In role (demands plan) -> covered observations role = true.
Proof.
  unfold verified. rewrite !andb_true_iff. intros (_ & Check).
  destruct (rev (layers plan)) as [|layer' rest]; [discriminate|].
  destruct (continuation layer'); [discriminate|].
  apply andb_true_iff in Check as [_ Check]. exact (proj1 (forallb_forall _ _) Check).
Qed.

Lemma registered_role plan index entry :
  nth_error (layers plan) index = Some entry -> In (Registration plan entry) (demands plan).
Proof.
  intros At. apply nth_error_In in At.
  unfold demands. destruct (layers plan) as [|first rest]; [contradiction|].
  right. apply in_or_app. left. now apply in_map.
Qed.

Lemma head_dispatch_role plan entry :
  nth_error (layers plan) 0 = Some entry -> In (Dispatch plan entry) (demands plan).
Proof.
  unfold demands. destruct (layers plan); cbn; [discriminate|].
  intros [= ->]. now left.
Qed.

Lemma adjacent_successor_role plan entries index from at_site to :
  nth_error entries index = Some from ->
  continuation from = Some at_site ->
  nth_error entries (S index) = Some to ->
  In (Successor plan from at_site to) (successor_roles plan entries).
Proof.
  revert entries. induction index as [|prior IH]; intros entries At Site Following;
    destruct entries as [|first tail]; try discriminate At.
  - destruct tail as [|second rest]; [discriminate Following|].
    injection At as <-. injection Following as <-. cbn. rewrite Site. now left.
  - destruct tail as [|second rest]; [destruct prior; discriminate Following|].
    change (In (Successor plan from at_site to)
      (match continuation first with
       | Some current => Successor plan first current second :: successor_roles plan (second :: rest)
       | None => successor_roles plan (second :: rest)
       end)).
    destruct (continuation first); [right|]; apply (IH (second :: rest)); assumption.
Qed.

Lemma successor_role plan index from at_site to :
  nth_error (layers plan) index = Some from ->
  continuation from = Some at_site ->
  nth_error (layers plan) (S index) = Some to ->
  In (Successor plan from at_site to) (demands plan).
Proof.
  intros At Site Next.
  pose proof (adjacent_successor_role plan _ _ _ _ _ At Site Next) as Authored.
  unfold demands. destruct (layers plan); [destruct index; discriminate|].
  right. apply in_or_app. now right.
Qed.

(** Independent runtime observations supply the dispatch, registration and
    forwarding identities. *)
Record Interpretation := interpretation {
  dispatch_origin : Pipeline -> nat -> nat -> Prop;
  registered_origin : Pipeline -> Layer -> nat -> D.Registered -> Prop;
  forwarded_origin : Pipeline -> Layer -> NextSite -> nat -> nat -> nat -> nat -> Prop
}.

Inductive BoundBatch (meaning : Interpretation) (plan : Pipeline)
    (request : nat) (at_seal : J.CombinedState) : list nat -> Prop :=
| bound_batch before provider queue events :
    H.seen (J.direct before) request ->
    dispatch_origin meaning plan request provider ->
    J.ordered_chain_at (J.pending_ordered before) request = Some (J.ordered_chain false []) ->
    Forall2 (fun source admitted =>
      registered_origin meaning plan source provider (D.admitted_registration admitted))
      (layers plan) queue ->
    D.AdmissionPrefix request provider queue events ->
    J.AcceptedTrace before
      (map J.Lifecycle events ++ [J.Lifecycle (D.RouteEnd request true)]) at_seal ->
    BoundBatch meaning plan request at_seal (map J.ordered_call (B.reserved_bodies events)).

Definition sealed_calls book request calls :=
  exists chain, J.ordered_chain_at book request = Some chain /\
    J.route_sealed chain = true /\ map J.ordered_call (J.ordered_receipts chain) = calls.

Lemma bound_batch_seals_exact_calls meaning plan request at_seal calls :
  BoundBatch meaning plan request at_seal calls ->
  H.seen (J.direct at_seal) request /\ sealed_calls (J.pending_ordered at_seal) request calls.
Proof.
  intros [before provider queue events Open Dispatch Chain Origins Prefix Run].
  split.
  - exact (H.accepted_history_keeps_used_request _ _ _ _ Run Open).
  - pose proof (B.accepted_admission_prefix_seals_exact_reserved_body_vector
      _ _ _ _ _ _ _ Prefix Chain Run) as Sealed.
    eexists. split; [exact Sealed|]. auto.
Qed.

Lemma selected_layer_origin meaning plan request provider entries queue events index call :
  Forall2 (fun source admitted =>
    registered_origin meaning plan source provider (D.admitted_registration admitted)) entries queue ->
  D.AdmissionPrefix request provider queue events ->
  nth_error (map J.ordered_call (B.reserved_bodies events)) index = Some call ->
  exists entry registration pins,
    nth_error entries index = Some entry /\
    registered_origin meaning plan entry provider registration /\
    nth_error events index = Some (D.CallEvent request call (D.registered_owner registration)
      provider (D.registered_token registration) pins).
Proof.
  intros Origins Prefix. revert entries Origins index call.
  induction Prefix as [|registered rest call' pins events _ _ IH];
    intros entries Origins index call Call;
    inversion Origins as [|entry selected remainder remaining Origin Tail]; subst.
  - destruct index; discriminate.
  - destruct index as [|index]; cbn [B.reserved_bodies flat_map map app nth_error J.ordered_call] in Call.
    + injection Call as <-. exists entry, (D.admitted_registration registered), pins. auto.
    + destruct (IH _ Tail _ _ Call) as (source & registration & observed & At & Auth & Event).
      exists source, registration, observed. auto.
Qed.

Theorem batch_position_is_source_registration meaning plan request at_seal calls index call :
  BoundBatch meaning plan request at_seal calls ->
  nth_error calls index = Some call ->
  exists entry provider registration pins before events,
    J.AcceptedTrace before (map J.Lifecycle events ++ [J.Lifecycle (D.RouteEnd request true)]) at_seal /\
    dispatch_origin meaning plan request provider /\
    nth_error (layers plan) index = Some entry /\
    registered_origin meaning plan entry provider registration /\
    nth_error events index = Some (D.CallEvent request call (D.registered_owner registration)
      provider (D.registered_token registration) pins).
Proof.
  intros [before provider queue events _ Dispatch _ Origins Prefix Run] At.
  destruct (selected_layer_origin _ _ _ _ _ _ _ _ _ Origins Prefix At)
    as (entry & registration & pins & Found & Origin & Command).
  now exists entry, provider, registration, pins, before, events.
Qed.

(** A sealed request cannot be reopened. Body transitions preserve its
    numbered call identities and never resurrect a discarded slot. *)
Module P := PublishedObservation.SealedReads.

Definition retains (old entry : J.OrderedReceipt) :=
  J.ordered_call entry = J.ordered_call old /\
  (J.body_phase old = J.DiscardedBody -> entry = old).

Lemma retains_refl entry : retains entry entry.
Proof. now split. Qed.

Lemma retains_trans first middle latest :
  retains first middle -> retains middle latest -> retains first latest.
Proof. unfold retains. intros (Same & Dead) (Current & Stay). split; [congruence|].
  intro Phase. specialize (Dead Phase). subst middle. now apply Stay.
Qed.

Lemma initial_history entries : Forall2 retains entries entries.
Proof. induction entries; constructor; auto using retains_refl. Qed.

Lemma updated_history baseline current index entry replacement :
  Forall2 retains baseline current ->
  nth_error current index = Some entry ->
  retains entry replacement ->
  Forall2 retains baseline (I.replace_at index replacement current).
Proof.
  intros Held. revert index entry.
  induction Held as [|first current left rest Same Held IH]; intros [|index] entry Found Preserve;
    cbn [nth_error I.replace_at] in *; try discriminate.
  - injection Found as <-. constructor; [eapply retains_trans; eassumption|exact Held].
  - constructor; [exact Same|eapply IH; eassumption].
Qed.

Definition retained_chain book request baseline :=
  exists chain, J.ordered_chain_at book request = Some chain /\
    J.route_sealed chain = true /\ Forall2 retains baseline (J.ordered_receipts chain).

Lemma inspect_retained_position baseline current index previous :
  Forall2 retains baseline current ->
  nth_error baseline index = Some previous ->
  exists entry, nth_error current index = Some entry /\ retains previous entry.
Proof.
  intros Held. revert index previous.
  induction Held; intros [|index] previous Found; try discriminate.
  - injection Found as <-. now exists y.
  - eapply IHHeld; eassumption.
Qed.

Lemma retained_chain_begin book request chain :
  J.ordered_chain_at book request = Some chain ->
  J.route_sealed chain = true ->
  retained_chain book request (J.ordered_receipts chain).
Proof. intros At Sealed. exists chain. auto using initial_history. Qed.

Lemma retained_calls baseline chain :
  Forall2 retains baseline chain ->
  map J.ordered_call chain = map J.ordered_call baseline.
Proof.
  induction 1 as [|before current tail rest [Same _] Held IH]; cbn; congruence.
Qed.

Lemma update_other book request changed chain baseline :
  request <> changed -> retained_chain book request baseline ->
  retained_chain (J.update_ordered book changed chain) request baseline.
Proof.
  intros Different (old & At & Sealed & History).
  exists old. split; [|auto].
  unfold J.ordered_chain_at, J.update_ordered in *. cbn [J.ordered_chains].
  now rewrite P.get_put_other.
Qed.

Lemma replace_retained book request changed chain index entry replacement baseline :
  J.ordered_chain_at book changed = Some chain ->
  J.receipt_at chain index = Some entry -> retains entry replacement ->
  retained_chain book request baseline ->
  retained_chain (J.replace_receipt book changed chain index replacement) request baseline.
Proof.
  intros At Slot Preserved History. unfold J.replace_receipt.
  destruct (Nat.eq_dec request changed) as [->|Other]; [|now apply update_other].
  destruct History as (previous & Before & Sealed & Entries).
  rewrite At in Before. injection Before as <-.
  eexists. split.
  - unfold J.ordered_chain_at, J.update_ordered. cbn [J.ordered_chains]. apply D.get_put_same.
  - cbn [J.route_sealed J.ordered_receipts]. split; [exact Sealed|].
    eapply updated_history; eassumption.
Qed.

Lemma retained_chain_reserve book request changed call after baseline :
  J.reserve_ordered book changed call = Some after ->
  retained_chain book request baseline ->
  retained_chain after request baseline.
Proof.
  intros Reserve (old & At & Sealed & Entries).
  unfold J.reserve_ordered in Reserve.
  destruct (Nat.eq_dec request changed) as [->|Other].
  - rewrite At, Sealed in Reserve. discriminate.
  - destruct (J.ordered_chain_at book changed) as [chain|].
    + apply D.guarded_accept in Reserve as [_ ->].
      exists old. split; [|auto].
      unfold J.ordered_chain_at in *. cbn [J.ordered_chains].
      now rewrite P.get_put_other.
    + injection Reserve as <-. exists old. auto.
Qed.

Lemma retained_chain_seal book request changed baseline :
  retained_chain book request baseline ->
  retained_chain (J.seal_ordered book changed) request baseline.
Proof.
  intros (old & At & Sealed & Entries). unfold J.seal_ordered.
  destruct (Nat.eq_dec request changed) as [->|Other].
  - rewrite At. eexists. split.
    + unfold J.ordered_chain_at, J.update_ordered. cbn [J.ordered_chains]. apply D.get_put_same.
    + cbn [J.route_sealed J.ordered_receipts]. auto.
  - destruct (J.ordered_chain_at book changed).
    + apply update_other; [exact Other|]. exists old. auto.
    + exists old. auto.
Qed.

Lemma replacement_retains_call before call phase work :
  J.ordered_call before = call -> J.body_phase before <> J.DiscardedBody ->
  retains before (J.ordered_receipt call phase work).
Proof. intros Same NotDiscarded. split; [now symmetry|contradiction]. Qed.

Lemma pending_not_discarded entry :
  J.body_pending entry = true -> J.body_phase entry <> J.DiscardedBody.
Proof. unfold J.body_pending. now destruct (J.body_phase entry). Qed.

Lemma plan_preserves_retained_chain state book command after request baseline :
  J.ordered_plan state book command = Some after ->
  (forall caller ticket lane mode result selected,
    command <> J.Route request caller ticket lane mode result selected) ->
  retained_chain book request baseline ->
  retained_chain after request baseline.
Proof.
  intros Step NoOpen Held. destruct command; cbn [J.ordered_plan] in Step.
  all: try solve [injection Step as <-; exact Held].
  all: try solve [apply D.guarded_accept in Step as [_ ->]; exact Held].
  - destruct command; cbn [J.ordered_plan] in Step.
    all: try solve [injection Step as <-; exact Held].
    all: try solve [apply D.guarded_accept in Step as [_ ->]; exact Held].
    + eapply retained_chain_reserve; eassumption.
    + injection Step as <-. now apply retained_chain_seal.
  - apply D.guarded_accept in Step as [_ ->]. destruct mode, result; try exact Held.
    apply update_other; [intros ->; eapply NoOpen; reflexivity|exact Held].
  - unfold J.enter_ordered in Step.
    destruct (J.order_slot book request0 index call) as [[chain entry]|] eqn:Slot in Step;
      [|discriminate]. cbn [D.then_check] in Step.
    apply D.guarded_accept in Step as [Guard ->].
    apply J.checked_ordered_slot in Slot as (At & Entry & _ & Call).
    apply andb_true_iff in Guard as [Guard _]. apply andb_true_iff in Guard as [Pending _].
    eapply replace_retained; [exact At|exact Entry| |exact Held].
    now apply replacement_retains_call, pending_not_discarded.
  - unfold J.forward_ordered in Step.
    destruct (J.order_slot book request0 index call) as [[chain entry]|] eqn:Slot in Step;
      [|discriminate]. cbn [D.then_check] in Step.
    destruct (J.body_phase entry) eqn:Phase, (J.forwarded_work entry); try discriminate.
    apply D.guarded_accept in Step as [_ ->].
    apply J.checked_ordered_slot in Slot as (At & Entry & _ & Call).
    eapply replace_retained; [exact At|exact Entry| |exact Held].
    apply replacement_retains_call; [exact Call|congruence].
  - unfold J.discard_ordered in Step.
    destruct (J.order_slot book request0 index call) as [[chain entry]|] eqn:Slot in Step;
      [|discriminate]. cbn [D.then_check] in Step.
    apply D.guarded_accept in Step as [Guard ->].
    apply J.checked_ordered_slot in Slot as (At & Entry & _ & Call).
    apply andb_true_iff in Guard as [Pending _].
    eapply replace_retained; [exact At|exact Entry| |exact Held].
    now apply replacement_retains_call, pending_not_discarded.
Qed.

Theorem sealed_route_keeps_reserved_calls_and_discarded_slots before word after request baseline :
  J.AcceptedTrace before word after ->
  H.seen (J.direct before) request ->
  retained_chain (J.pending_ordered before) request baseline ->
  retained_chain (J.pending_ordered after) request baseline.
Proof.
  intros Run. induction Run as [s|s command rest middle latest Accepted Tail IH];
    intros Opened Held; [exact Held|].
  apply IH.
  - eapply H.joined_step_preserves_seen; eassumption.
  - eapply plan_preserves_retained_chain;
      [exact (proj2 (J.accepted_ordered_projection _ _ _ Accepted))| |exact Held].
    intros caller ticket lane mode result selected Shape.
    eapply H.joined_route_is_fresh; [exact Accepted| |exact Opened].
    repeat eexists; exact Shape.
Qed.

Lemma sealed_call_lookup book request calls chain index entry :
  sealed_calls book request calls ->
  J.ordered_chain_at book request = Some chain ->
  J.receipt_at chain index = Some entry ->
  nth_error calls index = Some (J.ordered_call entry).
Proof.
  intros (original & At & _ & <-) Lookup Receipt.
  rewrite Lookup in At. injection At as <-.
  rewrite nth_error_map. unfold J.receipt_at in Receipt. now rewrite Receipt.
Qed.

Theorem accepted_history_keeps_bound_call_vector meaning plan request sealed calls word before :
  BoundBatch meaning plan request sealed calls ->
  J.AcceptedTrace sealed word before ->
  H.seen (J.direct before) request /\ sealed_calls (J.pending_ordered before) request calls.
Proof.
  intros Bound Run.
  destruct (bound_batch_seals_exact_calls _ _ _ _ _ Bound) as
    (Opened & first & At & Sealed & <-).
  split; [exact (H.accepted_history_keeps_used_request _ _ _ _ Run Opened)|].
  pose proof (retained_chain_begin _ _ _ At Sealed) as History.
  destruct (sealed_route_keeps_reserved_calls_and_discarded_slots _ _ _ _ _ Run Opened History)
    as (latest & Current & Fixed & Kept).
  exists latest. auto using retained_calls.
Qed.

Lemma accepted_entry_is_in_sealed_vector before after request calls index call :
  sealed_calls (J.pending_ordered before) request calls ->
  J.next before (J.OrderedEnter request index call) = Some after ->
  nth_error calls index = Some call.
Proof.
  intros Vector Enter.
  apply J.ordered_entry_needs_exact_reservation_and_live_authority in Enter as
    (chain & entry & view & status & At & Slot & <- & _).
  eapply sealed_call_lookup; eassumption.
Qed.

Lemma accepted_forward_is_in_sealed_vector before after request calls index call ticket :
  sealed_calls (J.pending_ordered before) request calls ->
  J.next before (J.OrderedNext request index call ticket) = Some after ->
  nth_error calls index = Some call.
Proof.
  intros Vector Next.
  apply J.accepted_ordered_projection in Next as [_ Book].
  cbn [J.plain_command J.ordered_plan] in Book. unfold J.forward_ordered in Book.
  destruct (J.order_slot (J.pending_ordered before) request index call) as [[chain entry]|] eqn:Slot in Book;
    [|discriminate].
  apply J.checked_ordered_slot in Slot as (At & Receipt & _ & <-).
  eapply sealed_call_lookup; eassumption.
Qed.

(** Entry at index zero checks the dispatch role. For any entry it also
    checks the exact registration role recovered from the sealed call vector. *)
Theorem verified_entry_has_exact_registration
    complete supported plan observations meaning request sealed calls word before after index call :
  verified complete supported plan observations = true ->
  BoundBatch meaning plan request sealed calls ->
  J.AcceptedTrace sealed word before ->
  J.next before (J.OrderedEnter request index call) = Some after ->
  exists entry provider registration pins opening events,
    J.AcceptedTrace opening (map J.Lifecycle events ++ [J.Lifecycle (D.RouteEnd request true)]) sealed /\
    dispatch_origin meaning plan request provider /\
    nth_error (layers plan) index = Some entry /\
    registered_origin meaning plan entry provider registration /\
    nth_error events index = Some (D.CallEvent request call (D.registered_owner registration)
      provider (D.registered_token registration) pins) /\
    covered observations (Registration plan entry) = true /\
    (index = 0 -> covered observations (Dispatch plan entry) = true).
Proof.
  intros Verified Bound Run Enter.
  destruct (accepted_history_keeps_bound_call_vector _ _ _ _ _ _ _ Bound Run) as [_ Vector].
  pose proof (accepted_entry_is_in_sealed_vector _ _ _ _ _ _ Vector Enter) as At.
  destruct (batch_position_is_source_registration _ _ _ _ _ _ _ Bound At) as
    (entry & provider & registration & pins & opening & events & Batch & Dispatch & Source & Origin & Event).
  exists entry, provider, registration, pins, opening, events.
  repeat split; try assumption.
  - eapply verified_demands; [exact Verified|eapply registered_role; eassumption].
  - intros ->. eapply verified_demands; [exact Verified|apply head_dispatch_role; exact Source].
Qed.

(** The source-to-runtime origin accompanies the actual first redemption.
    An accepted continuation and a later entry identify the next position in
    the same sealed batch. *)
Theorem verified_successor_follows_exact_authored_next
    complete supported plan observations meaning request sealed calls entry_word before after
    between successor_before successor_after index call ticket successor entry at_site :
  verified complete supported plan observations = true ->
  BoundBatch meaning plan request sealed calls ->
  J.AcceptedTrace sealed entry_word before ->
  J.next before (J.OrderedNext request index call ticket) = Some after ->
  J.AcceptedTrace after between successor_before ->
  J.next successor_before (J.OrderedEnter request (S index) successor) = Some successor_after ->
  nth_error (layers plan) index = Some entry ->
  continuation entry = Some at_site ->
  forwarded_origin meaning plan entry at_site request index call ticket ->
  exists following,
    nth_error (layers plan) (S index) = Some following /\
    nth_error calls index = Some call /\ nth_error calls (S index) = Some successor /\
    covered observations (Successor plan entry at_site following) = true /\
    forwarded_origin meaning plan entry at_site request index call ticket /\
    H.observed_redemption successor_before request index call = Some ticket /\
    forall competing_call competing_work,
      J.next successor_before (J.OrderedNext request index competing_call competing_work) = None.
Proof.
  intros Verified Bound Run Next Wait Enter Entry Site Authored.
  destruct (accepted_history_keeps_bound_call_vector _ _ _ _ _ _ _ Bound Run) as (Open & Before).
  pose proof (accepted_forward_is_in_sealed_vector _ _ _ _ _ _ _ Before Next) as Owner.
  assert (Travel : J.AcceptedTrace sealed
    (entry_word ++ J.OrderedNext request index call ticket :: between) successor_before).
  { eapply W.accepted_trace_append; [exact Run|].
    econstructor; eassumption. }
  destruct (accepted_history_keeps_bound_call_vector _ _ _ _ _ _ _ Bound Travel) as [_ Tail].
  pose proof (accepted_entry_is_in_sealed_vector _ _ _ _ _ _ Tail Enter) as Following.
  destruct (batch_position_is_source_registration _ _ _ _ _ _ _ Bound Following) as
    (later & _ & _ & _ & _ & _ & _ & _ & Source & _).
  pose proof (H.accepted_next_records_redemption _ _ _ _ _ _ Next) as Redeemed.
  assert (OpenAfter : H.seen (J.direct after) request)
    by (eapply H.joined_step_preserves_seen; eassumption).
  pose proof (H.accepted_history_preserves_exact_redemption _ _ _ _ _ _ _ Wait OpenAfter Redeemed)
    as StillRedeemed.
  apply H.observed_redemption_exact in StillRedeemed.
  exists later. repeat split; try assumption.
  - eapply verified_demands; [exact Verified|eapply successor_role; eassumption].
  - intros competing_call competing_work.
    eapply H.observed_redemption_refuses_a_second_success; eassumption.
Qed.

Lemma accepted_discard_marks_receipt before after request index call :
  J.next before (J.OrderedDiscard request index call) = Some after ->
  exists chain, J.ordered_chain_at (J.pending_ordered after) request = Some chain /\
    J.route_sealed chain = true /\
    J.receipt_at chain index = Some (J.ordered_receipt call J.DiscardedBody None).
Proof.
  intros Discard. apply J.accepted_ordered_projection in Discard as [_ Book].
  cbn [J.plain_command J.ordered_plan] in Book. unfold J.discard_ordered in Book.
  destruct (J.order_slot (J.pending_ordered before) request index call) as [[chain prior]|] eqn:Slot in Book;
    [|discriminate].
  apply J.checked_ordered_slot in Slot as (_ & At & Sealed & _).
  apply D.guarded_accept in Book as [_ ->].
  eexists. split.
  - unfold J.replace_receipt, J.ordered_chain_at, J.update_ordered. cbn [J.ordered_chains].
    apply D.get_put_same.
  - cbn [J.route_sealed]. split; [exact Sealed|].
    unfold J.receipt_at in *. cbn [J.ordered_receipts]. eapply I.replace_at_same; eassumption.
Qed.

Theorem accepted_discard_is_permanent before after request index call word later :
  H.seen (J.direct before) request ->
  J.next before (J.OrderedDiscard request index call) = Some after ->
  J.AcceptedTrace after word later ->
  J.next later (J.OrderedEnter request index call) = None.
Proof.
  intros Seen Discard Run.
  assert (Opened : H.seen (J.direct after) request)
    by (eapply H.joined_step_preserves_seen; eassumption).
  destruct (accepted_discard_marks_receipt _ _ _ _ _ Discard) as (chain & At & Sealed & Slot).
  pose proof (retained_chain_begin _ _ _ At Sealed) as History.
  destruct (sealed_route_keeps_reserved_calls_and_discarded_slots _ _ _ _ _ Run Opened History)
    as (latest & Current & Fixed & Held).
  destruct (inspect_retained_position _ _ _ _ Held Slot) as (entry & Entry & [_ Same]).
  specialize (Same eq_refl). subst entry.
  destruct (J.next later (J.OrderedEnter request index call)) as [result|] eqn:Enter; [|reflexivity].
  apply J.ordered_entry_needs_exact_reservation_and_live_authority in Enter as
    (opened & entry & view & status & Lookup & Receipt & _ & Reserved & _).
  rewrite Current in Lookup. injection Lookup as <-.
  unfold J.receipt_at in Receipt. rewrite Entry in Receipt. injection Receipt as <-. discriminate.
Qed.

Theorem entered_slot_without_forwarding_blocks_next_body
    before request preceding predecessor successor chain :
  J.ordered_chain_at (J.pending_ordered before) request = Some chain ->
  J.receipt_at chain preceding = Some predecessor ->
  J.body_phase predecessor = J.EnteredBody ->
  J.forwarded_work predecessor = None ->
  J.next before (J.OrderedEnter request (S preceding) successor) = None.
Proof.
  intros Chain At Entered Work.
  destruct (J.next before (J.OrderedEnter request (S preceding) successor)) as [result|] eqn:Next;
    [|reflexivity].
  apply J.ordered_entry_needs_exact_reservation_and_live_authority in Next as
    (opened & entry & view & status & Lookup & Receipt & _ & _
      & [Zero | (previous & prior & ticket & Index & Prior & _ & Forwarded)] & _).
  - discriminate.
  - injection Index as <-. rewrite Chain in Lookup. injection Lookup as <-.
    rewrite At in Prior. injection Prior as <-. congruence.
Qed.

Module Examples.
Definition permission := layer 10 1 11 12 13 100 [112] (Some (next_site 14 4 true)).
Definition audit := layer 20 2 21 22 23 10 [97] (Some (next_site 24 5 false)).
Definition terminal := layer 30 3 31 32 33 0 [116] None.
Definition tool := pipeline 40 0 41 42 43 44 [permission; audit; terminal].

Definition closed_row role :=
  observation role
    (A.slot_observation (Some (role_slot role, target role)) true
      [A.C.fact (role_slot role) (A.C.Known (target role))]).

Definition selected := map closed_row (demands tool).

Example covers_both_continuation_roles :
  verified true true tool selected = true.
Proof. reflexivity. Qed.

Example missing_audit_successor_is_unknown :
  verified true true tool (firstn 5 selected) = false.
Proof. reflexivity. Qed.

Example replacing_audited_successor_with_terminal_fails :
  let swapped := Successor tool permission (next_site 14 4 true) terminal in
  verified true true tool (closed_row swapped ::
    filter (fun row => negb (role_slot (observed_role row) =? 4)) selected) = false.
Proof. reflexivity. Qed.

Example competing_observation_at_same_source_role_fails :
  verified true true tool (closed_row (Registration tool audit) :: selected) = false.
Proof. reflexivity. Qed.
End Examples.

Print Assumptions covered_role_retains_only_exact_authored_endpoint.
Print Assumptions batch_position_is_source_registration.
Print Assumptions sealed_route_keeps_reserved_calls_and_discarded_slots.
Print Assumptions verified_entry_has_exact_registration.
Print Assumptions verified_successor_follows_exact_authored_next.
Print Assumptions accepted_discard_is_permanent.
Print Assumptions entered_slot_without_forwarding_blocks_next_body.

End MiddlewareDecision.
