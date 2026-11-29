(** Exact managed bucket membership at accepted atomic visibility
    cuts, projected from a chronological physical replay. *)
From Stdlib Require Import List PeanoNat Bool Permutation.
From Cordis Require Import Contrib.
Require DirectLifecycle SchedulerSweep PublishedObservation ManagedUpdateReplay.
Import ListNotations.

Module ChronologicalBucket.
Module M := ManagedUpdateReplay.ManagedUpdate.
Module D := DirectLifecycle.DirectReplay.
Module Sweep := SchedulerSweep.Sweep.

Local Notation "'let?' x ':=' value 'in' body" :=
  (D.then_check value (fun x => body))
  (at level 10, x name, value at level 100, body at level 200).

Record Source := source { lane : nat; provider : nat; position : nat }.
Definition source_eq (x y : Source) : {x = y} + {x <> y}.
Proof. decide equality; apply Nat.eq_dec. Defined.
Definition exact_source x y := if source_eq x y then true else false.
Definition same_binding x y := Nat.eqb (lane x) (lane y) && Nat.eqb (provider x) (provider y).

Definition AuthorizedSource := (Source * option (nat * nat))%type.
Record Watch := watch { owner : nat; inputs : list Source; output : nat }.
Definition source_bindings sources := map (fun input => (lane input, provider input)) sources.
Inductive VisibilityCut := Published (owner : nat) | Closed (owners : list nat).
Inductive Announcement :=
| Opened (id owner : nat) (sources : list (nat * nat)) (contents : M.Buckets)
| Refreshed (id revision : nat) (contents : M.Buckets)
| Retired (id : nat).

Definition read_data_positions (s : D.State) known input :=
  let relevant := flat_map (fun '(owner, e) =>
    if D.active e then
      filter (fun t => match D.get known (fst t) with
        | Some origin => exact_source origin input
        | None => false
        end) (D.journal e)
    else []) (D.episodes s) in
  filter (fun token => D.has relevant token) (rev (D.used_tokens s)).


Definition read_buckets s known sources := map (read_data_positions s known) sources.

Lemma has_token_reflects {A} (rows : D.Map A) token :
  D.has rows token = true <-> exists item, In (token, item) rows.
Proof.
  unfold D.has, D.get.
  induction rows as [|[id item] rest IH]; cbn [find fst option_map snd In].
  - firstorder discriminate.
  - destruct (token =? id) eqn:Same.
    + apply Nat.eqb_eq in Same as ->. split; [intros _; exists item; now left|reflexivity].
    + apply Nat.eqb_neq in Same. destruct (find (fun row => token =? fst row) rest);
        cbn [option_map] in IH |- *; split.
      * intros _. destruct (proj1 IH eq_refl) as [found At]. exists found; now right.
      * reflexivity.
      * discriminate.
      * intros (found & [Contrary|At]); [injection Contrary as <- _; contradiction|].
        exact (proj2 IH (ex_intro _ found At)).
Qed.

Theorem read_bucket_contains_exact_eligible_data_token s known input token :
  In token (read_data_positions s known input) <->
  In token (D.used_tokens s) /\
  exists actor e item,
    In (actor, e) (D.episodes s) /\ D.active e = true /\
    In (token, item) (D.journal e) /\ D.get known token = Some input.
Proof.
  unfold read_data_positions. rewrite filter_In, <- in_rev, has_token_reflects.
  split.
  - intros [Used (item & At)]. split; [exact Used|].
    apply in_flat_map in At as ((actor, e) & Member & Candidate).
    cbn [fst snd] in Candidate. destruct (D.active e) eqn:Visible; [|contradiction].
    apply filter_In in Candidate as [Owned Location]. cbn [fst] in Location.
    destruct (D.get known token) as [actual|] eqn:Record; [|discriminate].
    unfold exact_source in Location. destruct (source_eq actual input) as [->|]; [|discriminate].
    now exists actor, e, item.
  - intros [Used (actor & e & item & Member & Visible & Owned & Record)].
    split; [exact Used|]. exists item. apply in_flat_map. exists (actor, e).
    cbn [fst snd]. split; [exact Member|]. rewrite Visible.
    apply filter_In. split; [exact Owned|]. cbn [fst]. rewrite Record. unfold exact_source.
    now destruct (source_eq input input).
Qed.

Definition touched_by (s : D.State) known contributor (input : Source) :=
  match D.episode_at s contributor with
  | None => false
  | Some episode => existsb (fun '(token, _) =>
      match D.get known token with Some origin => same_binding origin input | None => false end)
      (D.journal episode)
  end.

Definition active_watch_with (current : D.Episode -> bool) (s : D.State) (w : Watch) :=
  match D.episode_at s (owner w) with
  | Some e => D.active e && forallb (fun input => D.active_id s (provider input)) (inputs w) && current e
  | None => false
  end.

Definition active_watch s w := active_watch_with (D.current s) s w.

Definition expected_for_with current s known managed cut '(id, w) :=
  let contents := read_buckets s known (inputs w) in
  let touched g := existsb (touched_by s known g) (inputs w) in
  let refresh accepted :=
    if active_watch_with current s w then
      if M.same_buckets (M.tokens accepted) contents then []
      else [Refreshed id (S (M.revision accepted)) contents]
    else [Retired id] in
  match cut, D.get managed id with
  | Published g, None =>
      if Nat.eqb g (owner w) then [Opened id (owner w) (source_bindings (inputs w)) contents] else []
  | Published g, Some accepted =>
      if negb (M.closed accepted) && touched g then refresh accepted else []
  | Closed _, None => []
  | Closed owners, Some accepted =>
      if M.closed accepted then [] else
      if D.member (owner w) owners then [Retired id] else
      if existsb (fun input => D.member (provider input) owners) (inputs w) ||
        existsb touched owners then refresh accepted else []
  end.

Definition expected_for s := expected_for_with (D.current s) s.
Definition expected_with current s positions declared managed cut :=
  flat_map (expected_for_with current s positions managed cut) declared.
Definition expected s := expected_with (D.current s) s.

Definition announcement_eq (x y : Announcement) : {x = y} + {x <> y}.
Proof.
  decide equality; first [apply M.buckets_eq | apply list_eq_dec, D.view_pair_eq | apply Nat.eq_dec].
Defined.

Fixpoint take (announcement : Announcement) reported :=
  match reported with
  | [] => None
  | item :: rest => if announcement_eq announcement item then Some rest
    else option_map (cons item) (take announcement rest)
  end.

Definition projected_command e :=
  match e with
  | Opened id owner sources tokens => M.Register id owner (map snd sources) tokens
  | Refreshed id rev tokens => M.Revision id rev tokens
  | Retired id => M.Close id
  end.

Lemma take_reflects announcement before after :
  take announcement before = Some after -> Permutation before (announcement :: after).
Proof.
  revert after. induction before as [|item rest IH]; intros after; cbn [take]; [discriminate|].
  destruct (announcement_eq announcement item) as [<-|].
  - intros [= <-]; reflexivity.
  - destruct (take announcement rest) as [tail|] eqn:At; [|discriminate].
    cbn [option_map]. intros [= <-].
    transitivity (item :: announcement :: tail); [constructor; now apply IH|apply perm_swap].
Qed.

Definition Payload := (nat * list nat)%type.
Definition payload_eq (x y : Payload) : {x = y} + {x <> y}.
Proof. decide equality; [apply list_eq_dec|]; apply Nat.eq_dec. Defined.

Inductive Observation := Missing | Conflict | Value (code : list nat).
Definition observation_eq (x y : Observation) : {x = y} + {x <> y}.
Proof. decide equality; apply list_eq_dec, Nat.eq_dec. Defined.
Definition observe_priority (payloads : D.Map Payload) tokens :=
  let entries := flat_map (fun token =>
    match D.get payloads token with Some data => [((0, 0), data)] | None => [] end) tokens in
  match Contrib.resolve nat nat Payload Nat.eq_dec Nat.eq_dec payload_eq (fun _ => true) fst entries 0 0 with
  | RAbsent => Missing
  | RConflict => Conflict
  | ROne _ (_, value) => Value value
  end.

Definition observe_buckets values (groups : M.Buckets) := map (observe_priority values) groups.
Definition observations_eq := list_eq_dec observation_eq.

Theorem every_group_observes_one_physical_state s positions payloads sources ordinal coordinate :
  nth_error sources ordinal = Some coordinate ->
  nth_error (read_buckets s positions sources) ordinal =
    Some (read_data_positions s positions coordinate) /\
  nth_error (observe_buckets payloads (read_buckets s positions sources)) ordinal =
    Some (observe_priority payloads (read_data_positions s positions coordinate)).
Proof.
  intro At. unfold read_buckets, observe_buckets. now rewrite !nth_error_map, At.
Qed.

Theorem a_watch_announces_at_most_once_per_physical_cut s positions managed cut id intent :
  length (expected_for s positions managed cut (id, intent)) <= 1.
Proof.
  unfold expected_for, expected_for_with. destruct cut; destruct (D.get managed id) as [registered|]; cbn [fst snd].
  all: repeat match goal with |- context [if ?guard then _ else _] => destruct guard end;
    cbn [length]; auto with arith.
Qed.


Definition visibility_eq (x y : VisibilityCut) : {x = y} + {x <> y}.
Proof. decide equality; try apply list_eq_dec; apply Nat.eq_dec. Defined.
Definition watch_allowed_with (current : D.Episode -> bool) s owner target :=
  match D.episode_at s owner with
  | Some a =>
      match D.phase a, D.get (D.view a) (lane target) with
      | D.Activating, Some g => Nat.eqb g (provider target) && D.active_id s g && current a
      | _, _ => false
      end
  | None => false
  end.

Definition watch_allowed s := watch_allowed_with (D.current s) s.

(** Outgoing announcements are complete as a multiset. The sole additional
    synchronous event is retirement of a closed watch's published draft. *)
Inductive Frame :=
| Idle
| Closing (root : nat) (rest seen : list nat)
| Pending (cut : VisibilityCut)
| Enclosed (remaining : list Announcement) (retire : option (nat * nat)).

Section Compose.
Context {Physical PhysicalCommand : Type}.
(** The original constructor remains the direct/lexical policy. The policy
    constructor supplies an extension's exact current and stale planner. *)
Inductive Adapter :=
| adapter (physical_start : Physical)
    (physical_state : Physical -> D.State)
    (physical_step : Physical -> PhysicalCommand -> option Physical)
    (physical_label : PhysicalCommand -> option D.Command)
    (physical_complete : PhysicalCommand -> bool)
    (physical_own : nat -> nat -> Source -> option (nat * nat) -> PhysicalCommand)
    (physical_provide : nat -> nat -> PhysicalCommand)
    (can_watch : Physical -> nat -> nat -> option (nat * nat) -> bool)
| policy_adapter (physical_start : Physical)
    (physical_state : Physical -> D.State)
    (physical_step : Physical -> PhysicalCommand -> option Physical)
    (physical_label : PhysicalCommand -> option D.Command)
    (physical_complete : PhysicalCommand -> bool)
    (physical_own : nat -> nat -> Source -> option (nat * nat) -> PhysicalCommand)
    (physical_provide : nat -> nat -> PhysicalCommand)
    (can_watch : Physical -> nat -> nat -> option (nat * nat) -> bool)
    (physical_current : Physical -> D.Episode -> bool)
    (physical_sweep : Physical -> option (list nat)).

Definition physical_start model :=
  match model with
  | adapter field _ _ _ _ _ _ _ | policy_adapter field _ _ _ _ _ _ _ _ _ => field
  end.

Definition physical_state model :=
  match model with
  | adapter _ field _ _ _ _ _ _ | policy_adapter _ field _ _ _ _ _ _ _ _ => field
  end.

Definition physical_step model :=
  match model with
  | adapter _ _ field _ _ _ _ _ | policy_adapter _ _ field _ _ _ _ _ _ _ => field
  end.

Definition physical_label model :=
  match model with
  | adapter _ _ _ field _ _ _ _ | policy_adapter _ _ _ field _ _ _ _ _ _ => field
  end.

Definition physical_complete model :=
  match model with
  | adapter _ _ _ _ field _ _ _ | policy_adapter _ _ _ _ field _ _ _ _ _ => field
  end.

Definition physical_own model :=
  match model with
  | adapter _ _ _ _ _ field _ _ | policy_adapter _ _ _ _ _ field _ _ _ _ => field
  end.

Definition physical_provide model :=
  match model with
  | adapter _ _ _ _ _ _ field _ | policy_adapter _ _ _ _ _ _ field _ _ _ => field
  end.

Definition can_watch model :=
  match model with
  | adapter _ _ _ _ _ _ _ field | policy_adapter _ _ _ _ _ _ _ field _ _ => field
  end.

Definition physical_current model physical :=
  match model with
  | adapter _ inspect _ _ _ _ _ _ => D.current (inspect physical)
  | policy_adapter _ _ _ _ _ _ _ _ current _ => current physical
  end.

Definition physical_sweep model physical :=
  match model with
  | adapter _ inspect _ _ _ _ _ _ => Some (Sweep.itinerary (inspect physical))
  | policy_adapter _ _ _ _ _ _ _ _ _ plan => plan physical
  end.

Definition planned_roots model physical :=
  match physical_sweep model physical with Some roots => roots | None => [] end.

Record State := state {
  base : Physical;
  positions : D.Map Source;
  payloads : D.Map Payload;
  intents : D.Map Watch;
  managed : M.State;
  frame : Frame
}.
Definition initial (model : Adapter) := state (physical_start model) [] [] [] M.initial Idle.
Definition with_base state next frame :=
  {|base := next; positions := positions state; payloads := payloads state; intents := intents state;
    managed := managed state; frame := frame|}.
Definition with_managed state next frame :=
  {|base := base state; positions := positions state; payloads := payloads state; intents := intents state;
    managed := next; frame := frame|}.
Definition reopen s frame := with_managed s (managed s) frame.

Inductive Command :=
| Lifecycle (command : PhysicalCommand)
| OwnData (owner token : nat) (source : Source) (data : Payload) (authority : option (nat * nat))
| DeriveProvide (owner output watch : nat) (sources : list AuthorizedSource)
| StartSweep
| VisibilityBegin (kind : VisibilityCut)
| VisibilityEnd
| Announce (event : Announcement)
| AttemptInput (watch revision draft : nat) (values : list Observation)
| Reactive (command : M.Command).

Definition is_data_label item :=
  match item with
  | Some (D.Own _ _ item | D.OwnOrdered _ _ item _) =>
      match D.kind item with D.Data => true | _ => false end
  | _ => false
  end.

Definition watch_at s id :=
  let? intent := (D.get (intents s) id) in
  let? watch := (D.get (managed s) id) in
  Some (intent, watch).

Definition current_intent model s id :=
  match D.get (intents s) id with
  | Some plan => active_watch_with (physical_current model (base s)) (physical_state model (base s)) plan
  | None => false
  end.

Definition lease_declaration model s id :=
  let? plan := (D.get (intents s) id) in
  let physical := physical_state model (base s) in
  let? e := (D.episode_at physical (owner plan)) in
  D.episode_definition physical e.

Definition reactive_guard model s action :=
  match action with
  | M.DraftEventAt id _ (M.Lease ticket M.Start) =>
      current_intent model s id &&
        match lease_declaration model s id with
        | Some d => ticket <? D.max_effects d
        | None => false
        end
  | M.DraftEventAt id _ (M.Show _ | M.Call _ | M.Lease _ M.Prepared) =>
      current_intent model s id
  | _ => true
  end.

Definition active_watch_drained (s : State) generation :=
  forallb (fun '(id, plan) =>
    if Nat.eqb (owner plan) generation then
      match D.get (managed s) id with
      | None => true
      | Some entry => M.closed entry &&
          forallb (fun '(_, d) => M.phase_is d M.Finished) (M.drafts entry)
      end
    else true) (intents s).

Definition root_begin_guard_with d (plan : option (list nat)) instance :=
  match D.get (D.instances d) instance with
  | Some x =>
      match D.root_scope x with
      | Some _ => match plan with Some [] => true | _ => false end
      | None => true
      end
  | None => true
  end.

Definition root_begin_guard d := root_begin_guard_with d (Some (Sweep.itinerary d)).

Definition physical_guard model s command label :=
  negb (is_data_label label) &&
  (negb (physical_complete model command) || M.complete (managed s)) &&
  match label with
  | Some (D.Begin i _ _) => root_begin_guard_with (physical_state model (base s))
      (physical_sweep model (base s)) i
  | Some (D.Clean g) => active_watch_drained s g
  | _ => true
  end.

Definition due_retire s event :=
  match event with
  | Retired id =>
      let? w := (D.get (managed s) id) in option_map (pair id) (M.published w)
  | _ => None
  end.

Definition accept_announcement s remaining event :=
  let? pending := (take event remaining) in
  let? m := (M.next (managed s) (projected_command event)) in
  Some (with_managed s m (Enclosed pending (due_retire s event))).

Definition checked_attempt model s id rev draft value :=
  let? pair := (watch_at s id) in
  let '(intent, active) := pair in
  let tokens := read_buckets (physical_state model (base s)) (positions s) (inputs intent) in
  if current_intent model s id && M.same_buckets (M.tokens active) tokens &&
    (if observations_eq (observe_buckets (payloads s) tokens) value then true else false)
  then
    let? m := (M.next (managed s) (M.Attempt id rev draft)) in
    Some (with_managed s m Idle)
  else None.

Definition requested_root (d : D.State) instance :=
  let? x := (D.get (D.instances d) instance) in
  let? g := (D.current_generation x) in
  let? e := (D.episode_at d g) in
  if D.open_phase e then Some g else None.

Definition after_closed_mark rest seen :=
  match rest with
  | [] => Pending (Closed seen)
  | root :: rest => Closing root rest seen
  end.

Definition after_idle_event d (event : option D.Command) :=
  match event with
  | Some (D.Request instance _) =>
      match requested_root d instance with
      | Some g => Closing g [] []
      | None => Idle
      end
  | Some (D.Fault g) => Closing g [] []
  | Some (D.Publish g) => Pending (Published g)
  | _ => Idle
  end.

Definition source_allowed model s actor (input : AuthorizedSource) :=
  watch_allowed_with (physical_current model (base s)) (physical_state model (base s)) actor (fst input) &&
  can_watch model (base s) actor (lane (fst input)) (snd input).

Definition next (model : Adapter) (s : State) command :=
  match frame s, command with
  | Idle, Lifecycle c =>
      let physical := physical_label model c in
      match physical with
      | Some (D.Close _ _) => None
      | _ =>
          if physical_guard model s c physical then
            let? d := (physical_step model (base s) c) in
            Some (with_base s d (after_idle_event (physical_state model (base s)) physical))
          else None
      end
  | Idle, StartSweep =>
      match physical_sweep model (base s) with
      | Some (root :: rest) => Some (reopen s (Closing root rest []))
      | _ => None
      end
  | Closing root rest seen, Lifecycle c =>
      match physical_label model c with
      | Some (D.Close g closed) =>
          if Nat.eqb root g then
            let? d := (physical_step model (base s) c) in
            Some (with_base s d (after_closed_mark rest (seen ++ closed)))
          else None
      | _ => None
      end
  | Pending boundary, VisibilityBegin reported =>
      if visibility_eq boundary reported then
        Some (reopen s (Enclosed (expected_with (physical_current model (base s)) (physical_state model (base s))
          (positions s) (intents s) (managed s) boundary) None))
      else None
  | Enclosed [] None, VisibilityEnd => Some (reopen s Idle)
  | Enclosed remaining None, Announce event => accept_announcement s remaining event
  | Enclosed remaining (Some (current_watch, draft)), Reactive (M.DraftEventAt reported_watch reported_draft M.Retire) =>
      if Nat.eqb current_watch reported_watch && Nat.eqb draft reported_draft then
        let? m := (M.next (managed s) (M.DraftEventAt current_watch draft M.Retire)) in
        Some (with_managed s m (Enclosed remaining None))
      else None
  | Idle, OwnData owner token target data auth =>
      let? d := (physical_step model (base s) (physical_own model owner token target auth)) in
      Some (state d (D.put (positions s) token target) (D.put (payloads s) token data) (intents s)
        (managed s) Idle)
  | Idle, DeriveProvide owner target id sources =>
      if negb (D.has (intents s) id) && D.nonempty sources && forallb (source_allowed model s owner) sources then
        let? d := (physical_step model (base s) (physical_provide model owner target)) in
        Some (state d (positions s) (payloads s) (D.put (intents s) id (watch owner (map fst sources) target))
          (managed s) Idle)
      else None
  | Idle, AttemptInput id rev draft value => checked_attempt model s id rev draft value
  | Idle, Reactive action =>
      match action with
      | M.DraftEventAt _ _ _ | M.Complete =>
          if reactive_guard model s action then
            let? m := (M.next (managed s) action) in
            Some (with_managed s m Idle)
          else None
      | _ => None
      end
  | _, _ => None
  end.

Definition replay_one model s command :=
  match next model s command with Some after => (true, after) | None => (false, s) end.

Theorem accepted_root_begin_requires_an_idle_swept_view model s command after i g captured x slot :
  physical_label model command = Some (D.Begin i g captured) ->
  D.get (D.instances (physical_state model (base s))) i = Some x ->
  D.root_scope x = Some slot ->
  next model s (Lifecycle command) = Some after ->
  frame s = Idle /\ planned_roots model (base s) = [].
Proof.
  intros Label Instance Root Accepted. unfold next in Accepted.
  destruct (frame s) as [|root rest seen|cut|events retiring] eqn:Frame;
    rewrite ?Label in Accepted; try discriminate.
  - unfold physical_guard, root_begin_guard_with in Accepted. rewrite Instance, Root in Accepted.
    destruct (physical_sweep model (base s)) as [[|root rest]|] eqn:Plan.
    + split; [reflexivity|now unfold planned_roots; rewrite Plan].
    + rewrite andb_false_r in Accepted. discriminate.
    + rewrite andb_false_r in Accepted. discriminate.
  - destruct events, retiring as [[id draft]|]; discriminate.
Qed.

Theorem accepted_full_physical_completion model s command after :
  next model s (Lifecycle command) = Some after ->
  physical_complete model command = true -> physical_label model command = None ->
  frame s = Idle /\ M.complete (managed s) = true /\
  physical_step model (base s) command = Some (base after).
Proof.
  unfold next. intros Accepted Complete NoEvent.
  destruct (frame s) as [|root rest seen|cut|events retiring] eqn:Frame;
    rewrite ?NoEvent in Accepted; try discriminate.
  unfold physical_guard, is_data_label in Accepted. rewrite Complete in Accepted.
  cbn in Accepted. destruct (M.complete (managed s)) eqn:Managed; [|discriminate].
  destruct (physical_step model (base s) command) as [d|] eqn:Step; [|discriminate].
  cbn [D.then_check] in Accepted. injection Accepted as <-.
  - repeat split; reflexivity.
  - destruct events, retiring as [[id draft]|]; discriminate.
Qed.

Theorem accepted_reactive_lease_start_uses_physical_bound model s watch draft ticket after :
  next model s (Reactive (M.DraftEventAt watch draft (M.Lease ticket M.Start))) = Some after ->
  exists d,
    lease_declaration model s watch = Some d /\
    current_intent model s watch = true /\
    ticket < D.max_effects d /\
    M.next (managed s) (M.DraftEventAt watch draft (M.Lease ticket M.Start)) = Some (managed after).
Proof.
  unfold next. destruct (frame s) as [|root rest seen|[g|ids]|[|announcement pending] [[due_watch due_draft]|]];
    try discriminate.
  cbn [reactive_guard].
  destruct (current_intent model s watch) eqn:Current; cbn [andb]; [|discriminate].
  destruct (lease_declaration model s watch) as [d|] eqn:Declaration; [|discriminate].
  destruct (ticket <? D.max_effects d) eqn:Bound; [|discriminate].
  destruct (M.next (managed s) (M.DraftEventAt watch draft (M.Lease ticket M.Start))) as [m|] eqn:Step;
    cbn [D.then_check]; [|discriminate].
  intros [= <-]. apply Nat.ltb_lt in Bound. exists d. repeat split; assumption || reflexivity.
Qed.

Theorem accepted_data_keeps_joint_step_position_and_payload model s actor token target payload auth after :
  next model s (OwnData actor token target payload auth) = Some after ->
  physical_step model (base s) (physical_own model actor token target auth) = Some (base after) /\
  D.get (positions after) token = Some target /\ D.get (payloads after) token = Some payload.
Proof.
  unfold next. destruct (frame s) as [|root rest seen|[g|ids]|[|announcement pending] [[due_watch due_draft]|]]; try discriminate.
  destruct (physical_step _ _ _) as [updated|] eqn:Accepted; [|discriminate].
  cbn [D.then_check]. intros [= <-]. cbn [base positions payloads].
  repeat split; try apply D.get_put_same; assumption || reflexivity.
Qed.

Theorem accepted_derive_is_an_authorized_physical_provision model s actor target id supplied after :
  next model s (DeriveProvide actor target id supplied) = Some after ->
  supplied <> [] /\
  (forall coordinate auth, In (coordinate, auth) supplied ->
    watch_allowed_with (physical_current model (base s)) (physical_state model (base s)) actor coordinate = true /\
    can_watch model (base s) actor (lane coordinate) auth = true) /\
  physical_step model (base s) (physical_provide model actor target) = Some (base after) /\
  D.get (intents after) id = Some (watch actor (map fst supplied) target).
Proof.
  unfold next. destruct (frame s) as [|root rest seen|[g|ids]|[|announcement pending] [[due_watch due_draft]|]]; try discriminate.
  destruct (negb (D.has (intents s) id) && D.nonempty supplied &&
    forallb (source_allowed model s actor) supplied) eqn:Guard; [|discriminate].
  destruct (physical_step _ _ _) as [updated|] eqn:Accepted; [|discriminate].
  cbn [D.then_check]. intros [= <-].
  rewrite !andb_true_iff in Guard. destruct Guard as [[_ Nonempty] Authorized].
  split; [intro Empty; now rewrite Empty in Nonempty|]. split.
  - intros coordinate auth At. rewrite forallb_forall in Authorized.
    specialize (Authorized _ At). unfold source_allowed in Authorized. now apply andb_true_iff in Authorized.
  - split; [reflexivity|apply D.get_put_same].
Qed.

Theorem accepted_attempt_has_current_exact_physical_membership_and_priority model s id rev draft observed after :
  next model s (AttemptInput id rev draft observed) = Some after ->
  exists plan active,
    D.get (intents s) id = Some plan /\ D.get (managed s) id = Some active /\
    current_intent model s id = true /\
    M.tokens active = read_buckets (physical_state model (base s)) (positions s) (inputs plan) /\
    observe_buckets (payloads s) (M.tokens active) = observed /\
    M.next (managed s) (M.Attempt id rev draft) = Some (managed after).
Proof.
  unfold next. destruct (frame s) as [|root rest seen|[g|ids]|[|announcement pending] [[due_watch due_draft]|]]; try discriminate.
  unfold checked_attempt, watch_at.
  destruct (D.get (intents s) id) as [plan|] eqn:Intent; [|discriminate].
  cbn [D.then_check]. destruct (D.get (managed s) id) as [active|] eqn:Managed; [|discriminate].
  cbn [D.then_check].
  destruct (current_intent model s id) eqn:Current; [|discriminate].
  cbn [andb].
  unfold M.same_buckets.
  destruct (M.buckets_eq (M.tokens active)
    (read_buckets (physical_state model (base s)) (positions s) (inputs plan))) as [Exact|]; [|discriminate].
  destruct (observations_eq
    (observe_buckets (payloads s) (read_buckets (physical_state model (base s)) (positions s) (inputs plan)))
    observed) as [Observed|]; [|discriminate].
  destruct (M.next (managed s) (M.Attempt id rev draft)) as [next_managed|] eqn:Taken; [|discriminate].
  cbn [D.then_check]. intros [= <-]. exists plan, active. rewrite Exact.
  repeat split; assumption || reflexivity.
Qed.

Definition cut_opened s boundary model :=
  Enclosed (expected_with (physical_current model (base s)) (physical_state model (base s))
    (positions s) (intents s) (managed s) boundary) None.

Theorem cut_starts_only_after_exact_accepted_physical_group model s boundary after :
  next model s (VisibilityBegin boundary) = Some after ->
  frame s = Pending boundary /\ frame after = cut_opened s boundary model.
Proof.
  unfold next. destruct (frame s) as [|root remaining seen|cut|[|event rest] [[id draft]|]] eqn:Before; try discriminate.
  destruct cut as [generation|closed]; destruct (visibility_eq _ boundary) as [<-|]; try discriminate;
    intros [= <-]; split; reflexivity.
Qed.

Inductive InsideCut :=
| RecordAnnouncement (event : Announcement)
| RecordRetirement (watch draft : nat).

Definition inside_command event :=
  match event with
  | RecordAnnouncement announcement => Announce announcement
  | RecordRetirement id draft => Reactive (M.DraftEventAt id draft M.Retire)
  end.
Fixpoint reports (events : list InsideCut) :=
  match events with
  | [] => []
  | RecordAnnouncement announcement :: rest => announcement :: reports rest
  | RecordRetirement _ _ :: rest => reports rest
  end.

Fixpoint run model s commands :=
  match commands with
  | [] => Some s
  | command :: rest => D.then_check (next model s command) (fun after => run model after rest)
  end.

Fixpoint close_marks (model : Adapter) (commands : list PhysicalCommand) :=
  match commands with
  | [] => Some []
  | command :: rest =>
      match physical_label model command with
      | Some (D.Close g closed) => option_map (cons (g, closed)) (close_marks model rest)
      | _ => None
      end
  end.

Lemma closing_frame_checks_next_root model s command root rest seen after :
  frame s = Closing root rest seen ->
  next model s (Lifecycle command) = Some after ->
  exists closed,
    physical_label model command = Some (D.Close root closed) /\
    physical_step model (base s) command = Some (base after) /\
    frame after = after_closed_mark rest (seen ++ closed).
Proof.
  intros Mode. unfold next. rewrite Mode.
  destruct (physical_label model command) as [label|] eqn:Label; [destruct label|]; try discriminate.
  match goal with |- context [root =? ?g] =>
    destruct (root =? g) eqn:Matches; [apply Nat.eqb_eq in Matches; subst g|discriminate]
  end.
  destruct (physical_step model (base s) command) as [d|] eqn:Step; [|discriminate].
  cbn [D.then_check]. intros [= <-]. eexists. repeat split; reflexivity.
Qed.

Lemma accepted_close_keeps_physical_step model s command root closed after :
  physical_label model command = Some (D.Close root closed) ->
  next model s (Lifecycle command) = Some after ->
  physical_step model (base s) command = Some (base after).
Proof.
  intros Label Step.
  destruct (frame s) as [|g rest seen|cue|[|event pending] [[id draft]|]] eqn:Mode;
    try solve [unfold next in Step; rewrite Mode in Step; try rewrite Label in Step; discriminate].
  pose proof (closing_frame_checks_next_root _ _ _ _ _ _ _ Mode Step) as (_ & _ & Accepted & _).
  exact Accepted.
Qed.

Lemma sweep_origin_preserves_base model s after :
  next model s StartSweep = Some after -> base after = base s.
Proof.
  unfold next. destruct (frame s) as [|g rest seen|cue|[|event pending] [[id draft]|]]; try discriminate.
  destruct (physical_sweep model (base s)) as [[|root rest]|]; try discriminate.
  intros [= <-]. reflexivity.
Qed.

Lemma closing_word_consumes_scheduler_plan model s commands roots seen before reported :
  frame s = after_closed_mark roots seen ->
  run model s (map Lifecycle commands) = Some before ->
  frame before = Pending (Closed reported) ->
  exists marks,
    close_marks model commands = Some marks /\
    map fst marks = roots /\ reported = seen ++ concat (map snd marks).
Proof.
  revert s roots seen.
  induction commands as [|command commands IH]; intros s roots seen Mode Trace Cut.
  - cbn [map run] in Trace. inversion Trace; subst before.
    rewrite Mode in Cut. destruct roots as [|root rest]; cbn [after_closed_mark] in Cut; [|discriminate].
    inversion Cut; subst reported. exists []. cbn [close_marks map concat]. now rewrite app_nil_r.
  - destruct roots as [|root rest].
    + cbn [map run after_closed_mark] in *. unfold next in Trace. now rewrite Mode in Trace.
    + cbn [after_closed_mark] in Mode. cbn [map run] in Trace.
      destruct (next model s (Lifecycle command)) as [middle|] eqn:Step; [|discriminate].
      pose proof (closing_frame_checks_next_root _ _ _ _ _ _ _ Mode Step)
        as (closed & Label & _ & Frame).
      cbn [D.then_check] in Trace.
      destruct (IH _ _ _ Frame Trace Cut) as (marks & Tail & Order & Reported).
      exists ((root, closed) :: marks). cbn [close_marks map fst snd concat].
      rewrite Label, Tail, Order, Reported, app_assoc. repeat split.
Qed.

Theorem accepted_sweep_consumes_exact_recomputed_roots model s started commands before reported :
  next model s StartSweep = Some started ->
  run model started (map Lifecycle commands) = Some before ->
  frame before = Pending (Closed reported) ->
  exists marks,
    close_marks model commands = Some marks /\
    map fst marks = planned_roots model (base s) /\
    reported = concat (map snd marks).
Proof.
  intros Origin Marks Cut. unfold next in Origin.
  destruct (frame s) as [|root rest seen|cue|[|event pending] [[id draft]|]]; try discriminate.
  destruct (physical_sweep model (base s)) as [[|g rest]|] eqn:Plan; try discriminate.
  inversion Origin; subst started.
  unfold planned_roots. rewrite Plan.
  eapply closing_word_consumes_scheduler_plan with (seen := []); try eassumption. reflexivity.
Qed.

Lemma announcement_consumes_exactly_one model s event remaining due after :
  frame s = Enclosed remaining due ->
  next model s (Announce event) = Some after ->
  exists rest, Permutation remaining (event :: rest) /\
    frame after = Enclosed rest (due_retire s event).
Proof.
  intro Mode. assert (Apply : next model s (Announce event) =
    match due with Some _ => None | None => accept_announcement s remaining event end).
  { unfold next. rewrite Mode. destruct remaining, due as [[watch_id draft_id]|]; reflexivity. }
  rewrite Apply. destruct due; [discriminate|].
  unfold accept_announcement. destruct (take event remaining) as [rest|] eqn:Removed; [|discriminate].
  cbn [D.then_check]. destruct (M.next (managed s) (projected_command event)); [|discriminate].
  cbn [D.then_check]. intros [= <-]. exists rest. split; [now apply take_reflects|reflexivity].
Qed.

Lemma exact_due_retirement_frames_announcements model s id draft remaining due after :
  frame s = Enclosed remaining due ->
  next model s (Reactive (M.DraftEventAt id draft M.Retire)) = Some after ->
  due = Some (id, draft) /\ frame after = Enclosed remaining None.
Proof.
  intros Mode. unfold next. rewrite Mode.
  destruct remaining as [|e tail], due as [[other other_draft]|]; try discriminate.
  all: destruct ((other =? id) && (other_draft =? draft)) eqn:Match; [|discriminate].
  all: destruct (M.next (managed s) (M.DraftEventAt other other_draft M.Retire)); [|discriminate].
  all: cbn [D.then_check]; intros [= <-];
    apply andb_true_iff in Match as [Owner Draft];
    apply Nat.eqb_eq in Owner, Draft; subst; split; reflexivity.
Qed.

Lemma enclosed_run_keeps_exact_announcements model first (events : list InsideCut) final remaining due :
  frame first = Enclosed remaining due ->
  run model first (map inside_command events) = Some final ->
  exists rest next_due, frame final = Enclosed rest next_due /\
    Permutation remaining (reports events ++ rest).
Proof.
  revert first remaining due. induction events as [|event tail IH]; intros first remaining due Mode Accepted;
    cbn [run map] in Accepted.
  - intros. inversion Accepted; subst final. exists remaining, due. split; [assumption|reflexivity].
  - destruct event as [event|id draft]; cbn [inside_command] in Accepted.
    + destruct (next model first (Announce event)) eqn:Event; [|discriminate].
      apply (announcement_consumes_exactly_one _ _ _ _ _ _ Mode) in Event as (middle & Exact & Frame).
      cbn [D.then_check] in Accepted.
      destruct (IH _ _ _ Frame Accepted) as (rest & later & Final & Tail).
      exists rest, later. split; [exact Final|].
      cbn [reports app]. transitivity (event :: middle); [exact Exact|constructor; exact Tail].
    + destruct (next model first (Reactive (M.DraftEventAt id draft M.Retire))) eqn:RetiredStep; [|discriminate].
      apply (exact_due_retirement_frames_announcements _ _ _ _ _ _ _ Mode) in RetiredStep as [_ Frame].
      cbn [D.then_check] in Accepted.
      exact (IH _ _ _ Frame Accepted).
Qed.

Theorem completed_visibility_cut_has_every_and_only_required_announcement
    model s boundary entered (events : list InsideCut) before_end after :
  next model s (VisibilityBegin boundary) = Some entered ->
  run model entered (map inside_command events) = Some before_end ->
  next model before_end VisibilityEnd = Some after ->
  Permutation (expected_with (physical_current model (base s)) (physical_state model (base s)) (positions s) (intents s)
    (managed s) boundary) (reports events) /\ frame after = Idle.
Proof.
  intros Begin Word EndCut.
  apply cut_starts_only_after_exact_accepted_physical_group in Begin as [_ EnclosedFrame].
  unfold cut_opened in EnclosedFrame.
  destruct (enclosed_run_keeps_exact_announcements _ _ _ _ _ _ EnclosedFrame Word)
    as (remaining & due & FinalFrame & Reports).
  unfold next in EndCut. rewrite FinalFrame in EndCut.
  destruct remaining, due as [[watch_id draft]|]; try discriminate.
  inversion EndCut; subst after. rewrite app_nil_r in Reports. split; [exact Reports|reflexivity].
Qed.


End Compose.
Module CutWitness.
Definition owns_data generation token (target : Source) (_ : option (nat * nat)) :=
  D.Own generation token (D.owned D.Data (Some (lane target, provider target)) None None).
Definition derive_output generation output := D.Provide generation output false.
Definition witness_model : @Adapter D.State D.Command :=
  adapter D.initial (fun s => s) D.next (@Some D.Command) (fun _ => false)
    owns_data derive_output (fun _ _ _ _ => true).
Local Abbreviation Command := (Command (PhysicalCommand := D.Command)).
Definition plain commands : list Command := map Lifecycle commands.
Definition done_visibility cue announcements : list Command :=
  [VisibilityBegin cue] ++ map Announce announcements ++ [VisibilityEnd].
Definition provider_events :=
  plain [D.Declare 0 (D.declaration 1 [] [(10, Some 1)] []);
    D.Root 0 0 0; D.Begin 0 0 []; D.Effect 0; D.Provide 0 10 false; D.EffectEnd 0 true; D.Publish 0]
    ++ done_visibility (Published 0) [].
Definition derived_events reports :=
  plain [D.Declare 1 (D.declaration 1 [D.dependency 10 false false] [(20, Some 1)] []);
    D.Root 1 1 1; D.Begin 1 1 [(10, 0)]; D.Effect 1] ++
  [DeriveProvide 1 20 0 [(source 10 0 7, None)]] ++ plain [D.EffectEnd 1 true; D.Publish 1]
    ++ done_visibility (Published 1) reports.
Definition contribution position :=
  plain [D.Declare 2 (D.declaration 1 [D.dependency 10 false false] [] []);
    D.Root 2 2 2; D.Begin 2 2 [(10, 0)]; D.Effect 2] ++
  [OwnData 2 4 (source 10 0 position) (9, [65]) None] ++ plain [D.EffectEnd 2 true; D.Publish 2].
Definition closing := plain [D.Request 2 D.Dispose; D.Close 2 [2]].
Definition observed_revision (s : @State D.State) := option_map M.revision (D.get (managed s) 0).
Definition joined position declared provided lost :=
  option_map observed_revision (run witness_model (initial witness_model)
    (provider_events ++ derived_events declared ++ contribution position ++
    done_visibility (Published 2) provided ++ closing ++ done_visibility (Closed [2]) lost)).

Theorem actual_joined_membership_witness_rejects_omitted_watch_epoch_and_neighbors :
  joined 7 [Opened 0 1 [(10, 0)] [[]]] [Refreshed 0 1 [[4]]] [Refreshed 0 2 [[]]] = Some (Some 2) /\
  joined 7 [] [Refreshed 0 1 [[4]]] [Refreshed 0 2 [[]]] = None /\
  joined 7 [Opened 0 1 [(10, 0)] [[]]] [] [] = None /\
  joined 7 [Opened 0 1 [(10, 0)] [[]]] [Refreshed 0 1 [[4]]] [] = None /\
  joined 8 [Opened 0 1 [(10, 0)] [[]]] [] [] = Some (Some 0) /\
  joined 8 [Opened 0 1 [(10, 0)] [[]]] [Refreshed 0 1 [[4]]] [Refreshed 0 2 [[]]] = None.
Proof. vm_compute. repeat split. Qed.
End CutWitness.

Module GroupWitness.
Import CutWitness.
Definition one_source := source 10 0 7.
Definition other_source := source 11 1 8.
Definition provider generation service :=
  plain [D.Begin generation generation []; D.Effect generation; D.Provide generation service false;
    D.EffectEnd generation true; D.Publish generation] ++ done_visibility (Published generation) [].
Definition reader :=
  [D.dependency 10 false false; D.dependency 11 false false].
Definition stage_sources :=
  plain [D.Declare 0 (D.declaration 1 [] [(10, Some 1)] []);
    D.Declare 1 (D.declaration 1 [] [(11, Some 1)] []);
    D.Declare 2 (D.declaration 1 reader [(20, Some 1)] []);
    D.Declare 3 (D.declaration 2 reader [] []);
    D.Root 0 0 0; D.Root 1 1 1; D.Root 2 2 2; D.Root 3 3 3] ++ provider 0 10 ++ provider 1 11.
Definition publish_watch sources :=
  plain [D.Begin 2 2 [(10, 0); (11, 1)]; D.Effect 2] ++
  [DeriveProvide 2 20 0 (map (fun input => (input, None)) sources)] ++
  plain [D.EffectEnd 2 true; D.Publish 2] ++
  done_visibility (Published 2) [Opened 0 2 (source_bindings sources) [[]; []]].
Definition simultaneous :=
  plain [D.Begin 3 3 [(10, 0); (11, 1)]; D.Effect 3] ++
  [OwnData 3 4 one_source (1, [65]) None] ++
  plain [D.EffectEnd 3 true; D.Effect 3] ++
  [OwnData 3 5 other_source (9, [66]) None] ++
  plain [D.EffectEnd 3 true; D.Publish 3].
Definition observed_revision_and_buckets (s : @State D.State) :=
  option_map (fun watch => (M.revision watch, M.tokens watch)) (D.get (managed s) 0).
Definition after_inputs sources contents observed :=
  option_map observed_revision_and_buckets (run witness_model (initial witness_model)
    (stage_sources ++ publish_watch sources ++ simultaneous ++
    done_visibility (Published 3) [Refreshed 0 1 contents] ++ [AttemptInput 0 1 0 observed])).

Theorem simultaneous_inputs_have_one_revision_and_reject_torn_attempts :
  after_inputs [one_source; other_source] [[4]; [5]] [Value [65]; Value [66]] =
    Some (Some (1, [[4]; [5]])) /\
  after_inputs [one_source; other_source] [[4]; []] [Value [65]; Missing] = None /\
  after_inputs [one_source; other_source] [[4]; [5]] [Value [66]; Value [65]] = None /\
  after_inputs [one_source; one_source] [[4]; [4]] [Value [65]; Value [65]] =
    Some (Some (1, [[4]; [4]])).
Proof. vm_compute. repeat split. Qed.
End GroupWitness.

End ChronologicalBucket.

Print Assumptions ChronologicalBucket.read_bucket_contains_exact_eligible_data_token.
Print Assumptions ChronologicalBucket.accepted_reactive_lease_start_uses_physical_bound.

Print Assumptions ChronologicalBucket.accepted_data_keeps_joint_step_position_and_payload.
Print Assumptions ChronologicalBucket.accepted_derive_is_an_authorized_physical_provision.
Print Assumptions ChronologicalBucket.accepted_attempt_has_current_exact_physical_membership_and_priority.
Print Assumptions ChronologicalBucket.accepted_sweep_consumes_exact_recomputed_roots.
Print Assumptions ChronologicalBucket.cut_starts_only_after_exact_accepted_physical_group.
Print Assumptions ChronologicalBucket.completed_visibility_cut_has_every_and_only_required_announcement.
Print Assumptions ChronologicalBucket.CutWitness.actual_joined_membership_witness_rejects_omitted_watch_epoch_and_neighbors.

Print Assumptions ChronologicalBucket.every_group_observes_one_physical_state.
Print Assumptions ChronologicalBucket.a_watch_announces_at_most_once_per_physical_cut.
Print Assumptions ChronologicalBucket.GroupWitness.simultaneous_inputs_have_one_revision_and_reject_torn_attempts.
Print Assumptions ChronologicalBucket.accepted_root_begin_requires_an_idle_swept_view.
