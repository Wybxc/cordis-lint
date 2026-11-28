(** One selected provider generation exposes several independent positions.
    A position identifies a canonical structural key within that generation.
    Multicast retains insertion order, while its neighbors use the upstream
    contribution observations. *)
From Stdlib Require Import List Bool PeanoNat Permutation.
From Cordis Require Import Service Listeners Contrib EventBus.
Require StructuralKeys ContributionMembers DirectLifecycle ScopedSelection.
Import ListNotations.

Module ManagedProtocol.
Module K := StructuralKeys.StructuralKey.
Module C := ContributionMembers.ContributionMember.
Module D := DirectLifecycle.DirectReplay.

Definition Entry := C.MemberEntry.
Definition token (entry : Entry) := fst (fst entry).
Definition position (entry : Entry) := snd (fst entry).
Definition payload (entry : Entry) := snd (snd entry).
Definition withdraw := remove_first Entry C.entries_eq.

(** Contrib stores newest first. An ordered observer reverses only its
    position, so its order matches EventBus's append convention. *)
Definition hooks eligible path state : ESt nat :=
  map (fun entry => (token entry, payload entry)) (rev (C.entries_at eligible path state)).
Definition multicast eligible path state := map snd (hooks eligible path state).

Definition event_service := EventBus nat Nat.eq_dec.
Theorem multicast_observes_upstream_emit eligible path state reader :
  let audience := hooks eligible path state in
  @run event_service (Emit nat) reader audience =
    Some (audience, id, multicast eligible path state).
Proof. reflexivity. Qed.

Lemma visible_path_iff path entry :
  K.visible_at nat 0 path entry = true <-> position entry = path.
Proof.
  unfold K.visible_at, visible_to, neqb, position, ename.
  destruct (K.path_eq_dec (snd (fst entry)) path); intuition discriminate.
Qed.

Lemma foreign_path_is_invisible path entry :
  position entry <> path -> K.visible_at nat 0 path entry = false.
Proof.
  intros Apart. destruct (K.visible_at nat 0 path entry) eqn:Seen; [|reflexivity].
  apply visible_path_iff in Seen; contradiction.
Qed.

Lemma filter_paths_commute eligible path state :
  C.entries_at eligible path state =
    filter (fun entry => eligible (token entry) && K.visible_at nat 0 path entry) state.
Proof.
  induction state as [|entry state IH]; [reflexivity|].
  unfold C.entries_at, C.visible_entries, token in *.
  cbn [filter]. destruct (eligible (fst (fst entry))) eqn:Active;
    destruct (K.visible_at nat 0 path entry) eqn:At;
    cbn [filter andb]; now rewrite ?At, ?IH.
Qed.

Lemma priority_reads_this_path eligible path state :
  C.priority_register eligible path state =
  C.selection (classify nat K.KeyPath C.Payload
    (Contrib.top nat K.KeyPath C.Payload Nat.eq_dec K.path_eq_dec C.payload_eq fst
      (C.erase_tokens (C.entries_at eligible path state)))).
Proof.
  unfold C.priority_register, C.resolve_path, resolve, C.entries_at, C.erase_tokens.
  f_equal; f_equal; f_equal.
  induction (C.visible_entries eligible state) as [|entry tail IH]; [reflexivity|].
  cbn [map filter C.erase_token].
  assert (Same : visible_to nat K.KeyPath C.Payload Nat.eq_dec K.path_eq_dec
    (fun _ => true) 0 path (C.erase_token entry) = K.visible_at nat 0 path entry).
  { unfold K.visible_at, visible_to, C.erase_token, ename. reflexivity. }
  rewrite Same. destruct (K.visible_at nat 0 path entry); cbn [map]; now rewrite IH.
Qed.

Lemma callback_reads_this_path eligible path state :
  C.selected_callback eligible path state =
  C.selection (classify nat K.KeyPath C.Payload
    (Contrib.top nat K.KeyPath C.Payload Nat.eq_dec K.path_eq_dec C.payload_eq fst
      (C.entries_at eligible path state))).
Proof. reflexivity. Qed.

Record Observation := observed {
  selected : C.Selection;
  audience : list nat;
  priority : C.Selection;
  counts : list (nat * nat)
}.

(** This bundles the four observations so that one exact separation result
    can be used with any member policy. Each declared member uses its own
    observer for this state and position. *)
Definition observe eligible path state := observed
  (C.selected_callback eligible path state) (multicast eligible path state)
  (C.priority_register eligible path state) (C.multiset eligible path state).

Lemma exact_path_determines_observation eligible path before after :
  C.entries_at eligible path before = C.entries_at eligible path after ->
  observe eligible path before = observe eligible path after.
Proof.
  intros Same. unfold observe, multicast, hooks, C.multiset, C.values_at.
  rewrite !callback_reads_this_path, !priority_reads_this_path, Same. reflexivity.
Qed.

Theorem insert_preserves_all_foreign_observations eligible path entry before :
  position entry <> path ->
  observe eligible path (entry :: before) = observe eligible path before.
Proof.
  intros Apart. apply exact_path_determines_observation.
  rewrite !filter_paths_commute. cbn [filter].
  rewrite (foreign_path_is_invisible _ _ Apart), andb_false_r. reflexivity.
Qed.

Theorem withdraw_preserves_all_foreign_observations eligible path entry before :
  position entry <> path ->
  observe eligible path (withdraw entry before) = observe eligible path before.
Proof.
  intros Apart. apply exact_path_determines_observation.
  rewrite !filter_paths_commute. unfold withdraw.
  induction before as [|first rest IH]; [reflexivity|].
  cbn [remove_first].
  destruct (C.entries_eq first entry) as [->|Other]; cbn [filter].
  - rewrite (foreign_path_is_invisible _ _ Apart), andb_false_r. reflexivity.
  - now rewrite IH.
Qed.

Corollary distinct_boxed_members_preserve_foreign_observations eligible writer reader written query t r v state :
  writer <> reader ->
  let entry := K.callback_entry nat t (K.method_path writer written) r v in
  observe eligible (K.method_path reader query) (entry :: state) =
    observe eligible (K.method_path reader query) state /\
  observe eligible (K.method_path reader query) (withdraw entry state) =
    observe eligible (K.method_path reader query) state.
Proof.
  intros Apart. cbn zeta.
  split; [apply insert_preserves_all_foreign_observations | apply withdraw_preserves_all_foreign_observations];
    now apply K.distinct_boxed_namespaces_are_disjoint.
Qed.

Corollary multicast_and_boxed_members_are_independent eligible method key multicast_id t r v state :
  let marked := K.callback_entry nat t (K.multicast_path multicast_id) r v in
  let boxed := K.callback_entry nat t (K.method_path method key) r v in
  observe eligible (K.method_path method key) (marked :: state) =
    observe eligible (K.method_path method key) state /\
  observe eligible (K.method_path method key) (withdraw marked state) =
    observe eligible (K.method_path method key) state /\
  observe eligible (K.multicast_path multicast_id) (boxed :: state) =
    observe eligible (K.multicast_path multicast_id) state /\
  observe eligible (K.multicast_path multicast_id) (withdraw boxed state) =
    observe eligible (K.multicast_path multicast_id) state.
Proof.
  cbn zeta. repeat split;
    first [apply insert_preserves_all_foreign_observations | apply withdraw_preserves_all_foreign_observations];
    discriminate.
Qed.

(** A shared namespace and the same projected structural key are aliasing,
    so readers intentionally see precisely the same candidates. *)
Theorem shared_callback_aliases_observe_identically eligible left_namespace right_namespace
    left_key right_key state :
  left_namespace = right_namespace -> left_key = right_key ->
  C.selected_callback eligible (K.method_path left_namespace left_key) state =
    C.selected_callback eligible (K.method_path right_namespace right_key) state.
Proof. now intros -> ->. Qed.

(** The same handler can be registered twice in a shared slot. The two
    tokens tie independently, and deleting one leaves its sibling selectable. *)
Theorem shared_slot_tie_survives_payload_equality eligible identity key left right rank handler :
  left <> right -> eligible left = true -> eligible right = true ->
  let path := K.method_path identity key in
  let a := K.callback_entry nat left path rank handler in
  let b := K.callback_entry nat right path rank handler in
  C.selected_callback eligible path [a; b] = C.Conflict /\
  C.selected_callback eligible path (withdraw a [a; b]) = C.Value handler.
Proof.
  intros Distinct Left Right. cbn zeta.
  set (path := K.method_path identity key).
  set (a := K.callback_entry nat left path rank handler).
  set (b := K.callback_entry nat right path rank handler).
  assert (Apart : a <> b).
  { intros Equal. apply Distinct. exact (f_equal token Equal). }
  unfold withdraw. rewrite rf_head.
  rewrite !callback_reads_this_path.
  assert (Pair : C.entries_at eligible path [a; b] = [a; b]).
  { unfold C.entries_at, C.visible_entries; cbn [filter a b K.callback_entry fst snd].
    rewrite Left, Right. cbn [filter].
    assert (SeenA : K.visible_at nat 0 path a = true) by apply C.visible_exact_path.
    assert (SeenB : K.visible_at nat 0 path b = true) by apply C.visible_exact_path.
    now rewrite SeenA, SeenB. }
  assert (Single : C.entries_at eligible path [b] = [b]).
  { unfold C.entries_at, C.visible_entries; cbn [filter b K.callback_entry fst snd].
    rewrite Right. cbn [filter].
    assert (Seen : K.visible_at nat 0 path b = true) by apply C.visible_exact_path.
    now rewrite Seen. }
  rewrite Pair, Single.
  assert (PairTop : Contrib.top nat K.KeyPath C.Payload Nat.eq_dec K.path_eq_dec C.payload_eq fst [a; b] = [a; b]).
  { unfold Contrib.top.
    change (nodup C.entries_eq (filter (fun entry => Nat.eqb (fst (snd entry)) (list_max [rank; rank]))
      [a; b]) = [a; b]).
    replace (list_max [rank; rank]) with rank by (cbn [list_max fold_right]; now rewrite Nat.max_0_r, Nat.max_id).
    unfold a, b; cbn [filter K.callback_entry fst snd]. rewrite Nat.eqb_refl.
    apply nodup_fixed_point. constructor; [|repeat constructor; tauto].
    cbn [In]. intuition. }
  assert (SingleTop : Contrib.top nat K.KeyPath C.Payload Nat.eq_dec K.path_eq_dec C.payload_eq fst [b] = [b]).
  { unfold Contrib.top.
    change (nodup C.entries_eq (filter (fun entry => Nat.eqb (fst (snd entry)) (list_max [rank])) [b]) = [b]).
    replace (list_max [rank]) with rank by (cbn [list_max fold_right]; now rewrite Nat.max_0_r).
    unfold b; cbn [filter K.callback_entry fst snd]. now rewrite Nat.eqb_refl. }
  now rewrite PairTop, SingleTop.
Qed.

Lemma foreign_token_filter_is_identity t state :
  ~ In t (map token state) ->
  filter (fun entry => negb (Nat.eqb (token entry) t)) state = state.
Proof.
  induction state as [|entry state IH]; [reflexivity|].
  cbn [map In filter]. intros Absent.
  assert (Different : Nat.eqb (token entry) t = false).
  { apply Nat.eqb_neq. intros Same. now apply Absent; left. }
  rewrite Different. cbn [negb]. f_equal. apply IH. intuition.
Qed.

Theorem withdrawal_is_exact_token_deletion entry state :
  NoDup (map token state) -> In entry state ->
  withdraw entry state = filter (fun other => negb (Nat.eqb (token other) (token entry))) state.
Proof.
  unfold withdraw. induction state as [|first state IH]; [contradiction|].
  cbn [remove_first filter]. intros Unique Present.
  inversion Unique as [|first_token rest NoRepeat Tail].
  destruct (C.entries_eq first entry) as [->|Different].
  - rewrite Nat.eqb_refl. cbn [negb]. symmetry. now apply foreign_token_filter_is_identity.
  - destruct Present as [Equal|Present]; [contradiction|].
    assert (Other : Nat.eqb (token first) (token entry) = false).
    { apply Nat.eqb_neq. intros Equal. apply NoRepeat. rewrite Equal. now apply in_map. }
    rewrite Other. cbn [negb]. f_equal. auto.
Qed.

Theorem insert_appends_ordered_audience_like_eventbus eligible path t rank handler state :
  eligible t = true ->
  ~ In t (map token state) ->
  let entry := K.callback_entry nat t path rank handler in
  @run event_service (On nat handler) t (hooks eligible path state) =
  Some (hooks eligible path (entry :: state), remove_tok nat t, []).
Proof.
  intros Active Fresh; cbn zeta.
  assert (New : EventBus.mem nat t (hooks eligible path state) = false).
  { unfold EventBus.mem. apply Bool.not_true_iff_false. intros Seen.
    apply existsb_exists in Seen as (hook & Listed & Same).
    apply Nat.eqb_eq in Same. apply Fresh.
    unfold hooks in Listed. apply in_map_iff in Listed as (entry & <- & Eligible).
    apply (Permutation_in _ (Permutation_sym (Permutation_rev _))) in Eligible.
    rewrite filter_paths_commute in Eligible. apply filter_In in Eligible as [Present _].
    cbn [fst] in Same. rewrite <- Same. exact (in_map token state entry Present). }
  change (erun nat Nat.eq_dec (On nat handler) t (hooks eligible path state) =
    Some (hooks eligible path (K.callback_entry nat t path rank handler :: state), remove_tok nat t, [])).
  unfold erun. rewrite New. unfold hooks.
  rewrite !filter_paths_commute. cbn [filter].
  change (eligible (token (K.callback_entry nat t path rank handler)) = true) in Active. rewrite Active; cbn [andb].
  rewrite C.visible_exact_path. cbn [rev]. now rewrite map_app.
Qed.

Theorem withdraw_preserves_ordered_audience_like_eventbus eligible path entry state :
  NoDup (map token state) -> In entry state ->
  hooks eligible path (withdraw entry state) =
  remove_tok nat (token entry) (hooks eligible path state).
Proof.
  intros Distinct Live.
  rewrite (withdrawal_is_exact_token_deletion _ _ Distinct Live).
  unfold hooks. rewrite !filter_paths_commute, EventBus.filter_comm, <- filter_rev.
  unfold remove_tok. rewrite filter_map_swap. reflexivity.
Qed.

(** Route observations use registration tokens as payloads here. Call
    outcomes are supplied by the admitted handlers and do not enter this
    selector. The incoming candidate list is in registration order. *)
Definition admission_token (entry : D.Admission) :=
  D.registered_token (D.admitted_registration entry).
Definition ranked_quote path (candidate : D.Admission * nat) :=
  let t := admission_token (fst candidate) in K.callback_entry nat t path (snd candidate) t.
Definition route_state path candidates := rev (map (ranked_quote path) candidates).
Definition encoded_route (result : D.RouteResult * list D.Admission) :=
  match result with
  | (D.RouteValue, [entry]) => C.Value (admission_token entry)
  | (D.RouteConflict, _) => C.Conflict
  | _ => C.Missing
  end.

Lemma quote_tokens path candidates :
  map token (map (ranked_quote path) candidates) = map (fun row => admission_token (fst row)) candidates.
Proof. now rewrite map_map. Qed.

Lemma filtered_quotes path rank candidates :
  filter (fun entry => Nat.eqb (fst (snd entry)) rank) (map (ranked_quote path) candidates) =
  map (ranked_quote path) (ScopedSelection.top_at rank candidates).
Proof.
  unfold ScopedSelection.top_at. rewrite filter_map_swap. reflexivity.
Qed.

Lemma quoted_peak path candidates :
  list_max (map (fun entry => fst (snd entry)) (map (ranked_quote path) candidates)) =
  ScopedSelection.peak candidates.
Proof.
  rewrite map_map.
  change (list_max (map snd candidates) = ScopedSelection.peak candidates).
  induction candidates as [|entry rest IH]; [reflexivity|].
  change (Nat.max (snd entry) (list_max (map snd rest)) =
    Nat.max (snd entry) (ScopedSelection.peak rest)).
  now rewrite IH.
Qed.

Lemma quoted_path_is_visible path candidate :
  K.visible_at nat 0 path (ranked_quote path candidate) = true.
Proof. apply C.visible_exact_path. Qed.

Lemma only_routes_at_path path candidates :
  C.entries_at (fun _ => true) path (map (ranked_quote path) candidates) =
  map (ranked_quote path) candidates.
Proof.
  induction candidates as [|head tail IH]; [reflexivity|].
  rewrite filter_paths_commute in *. cbn [andb] in IH.
  cbn [map filter andb]. now rewrite quoted_path_is_visible, IH.
Qed.

Lemma nodup_map_codomain {A B : Type} (fn : A -> B) xs :
  NoDup (map fn xs) -> NoDup xs.
Proof.
  induction xs as [|x xs IH]; [constructor|].
  cbn [map]. intros Distinct. inversion Distinct as [|head tail New Rest].
  constructor; [intros Listed; apply New; now apply in_map | now apply IH].
Qed.

Lemma classify_quoted_top path candidates :
  C.selection (classify nat K.KeyPath C.Payload (map (ranked_quote path) (ScopedSelection.top candidates))) =
  encoded_route (D.choose_registrations D.Selection candidates).
Proof. unfold D.choose_registrations. now destruct (ScopedSelection.top candidates) as [|[entry rank] [|[other other_rank] rest]]. Qed.

Theorem routing_selection_agrees_with_pinned_contrib path candidates :
  NoDup (map (fun row => admission_token (fst row)) candidates) ->
  C.selected_callback (fun _ => true) path (route_state path candidates) =
  encoded_route (D.choose_registrations D.Selection candidates).
Proof.
  intros Tokens. unfold route_state.
  rewrite (C.selected_callback_permutation _ _ _ _ (Permutation_sym (Permutation_rev _))).
  rewrite callback_reads_this_path, only_routes_at_path. unfold Contrib.top.
  change (C.selection (classify nat K.KeyPath C.Payload (nodup C.entries_eq
    (filter (fun entry => Nat.eqb (fst (snd entry))
      (list_max (map (fun item => fst (snd item)) (map (ranked_quote path) candidates))))
      (map (ranked_quote path) candidates)))) =
    encoded_route (D.choose_registrations D.Selection candidates)).
  rewrite quoted_peak, filtered_quotes.
  rewrite nodup_fixed_point.
  - apply classify_quoted_top.
  - rewrite <- filtered_quotes. apply NoDup_filter.
    apply (nodup_map_codomain token). now rewrite quote_tokens.
Qed.

Theorem routing_broadcast_agrees_with_ordered_eventbus path candidates decision chosen reader :
  D.choose_registrations D.Broadcast candidates = (decision, chosen) ->
  let audience := hooks (fun _ => true) path (route_state path candidates) in
  @run event_service (Emit nat) reader audience = Some (audience, id, D.admission_tokens chosen).
Proof.
  intros Result. cbn zeta. rewrite multicast_observes_upstream_emit.
  unfold multicast, hooks, route_state.
  assert (Filtered : C.entries_at (fun _ => true) path (rev (map (ranked_quote path) candidates)) =
    rev (map (ranked_quote path) candidates)).
  { rewrite filter_paths_commute, filter_rev.
    pose proof (only_routes_at_path path candidates) as Exact.
    rewrite filter_paths_commute in Exact. cbn [andb] in Exact |- *.
    exact (f_equal (@rev Entry) Exact). }
  rewrite Filtered, rev_involutive.
  destruct candidates as [|first rest]; inversion Result; subst decision chosen; [reflexivity|].
  unfold D.admission_tokens. cbn [map]. rewrite !map_map. reflexivity.
Qed.

Lemma indexed_candidates_have_exact_tokens s req slot key row :
  D.get (flat_map (fun '(owner, episode) => D.registration_candidates s req slot owner episode)
    (D.episodes s)) key = Some row ->
  admission_token (fst row) = key.
Proof.
  intros At. apply D.get_recorded in At.
  apply in_flat_map in At as ([owner episode] & _ & Listed).
  unfold D.registration_candidates in Listed.
  destruct (forallb (D.active_id s) (D.call_pins s owner (D.route_generation req) episode));
    [|contradiction].
  apply in_flat_map in Listed as ([owned_token item] & _ & Recorded).
  destruct (D.matching_registration req slot item); [|contradiction].
  destruct Recorded as [Exact|[]]. now inversion Exact.
Qed.

Definition keep_found {A} (find_at : nat -> option A) key :=
  match find_at key with Some row => [row] | None => [] end.

Lemma retained_keys_are_original {A} find_at (key_of : A -> nat) keys :
  (forall key row, find_at key = Some row -> key_of row = key) ->
  incl (map key_of (flat_map (keep_found find_at) keys)) keys.
Proof.
  intros Exact key Present.
  apply in_map_iff in Present as (row & <- & Present).
  apply in_flat_map in Present as (index & InKeys & Present).
  unfold keep_found in Present. destruct (find_at index) as [found|] eqn:At; [|contradiction].
  destruct Present as [->|[]]. now rewrite (Exact _ _ At).
Qed.

Lemma retained_keys_are_unique {A} find_at (key_of : A -> nat) keys :
  (forall key row, find_at key = Some row -> key_of row = key) ->
  NoDup keys ->
  NoDup (map key_of (flat_map (keep_found find_at) keys)).
Proof.
  intros Exact. induction 1 as [|head rest Fresh Unique IH]; [constructor|].
  cbn [flat_map]. unfold keep_found at 1.
  destruct (find_at head) as [row|] eqn:At; [|exact IH].
  cbn [app map]. constructor; [|exact IH].
  rewrite (Exact _ _ At). intros Present. apply Fresh.
  exact (retained_keys_are_original _ _ _ Exact _ Present).
Qed.

Theorem eligible_registration_tokens_are_exact_and_unique s req slot :
  NoDup (D.used_tokens s) ->
  NoDup (map (fun row => admission_token (fst row)) (D.eligible_registrations s req slot)).
Proof.
  intros Unique. unfold D.eligible_registrations.
  apply (retained_keys_are_unique (D.get _) (fun row => admission_token (fst row))).
  - intros key row Found. exact (indexed_candidates_have_exact_tokens _ _ _ _ _ Found).
  - now apply NoDup_rev.
Qed.

Lemma accepted_action_preserves_used_token_uniqueness s command after :
  NoDup (D.used_tokens s) ->
  D.next s command = Some after ->
  NoDup (D.used_tokens after).
Proof.
  intros Unique Accepted.
  destruct command; cbn [D.next] in Accepted.
  all: try (destruct (D.active_batch (D.routing_state s)) eqn:Batch in Accepted;
    [discriminate|]).
  all: cbv [D.ordinary_next D.declare D.install D.request D.begin_generation D.charge_effect
    D.end_effect D.stage_provision D.spawn_child D.own_ordered_entry D.own_entry D.note_fault D.mark_starting D.schedule_startup
    D.start_startup_job D.reserve_startup_lease D.provide_from_startup D.end_startup_job
    D.mark_startup_done D.publish_generation D.close_generation D.start_route D.select_registrations
    D.routing_complete D.admit_routed_call D.admit_call D.admit_provider_call D.admit_local_scope D.finish_route D.cleanup D.claim_entry
    D.complete_undo D.finish D.remove] in Accepted.
  all: repeat first
    [ progress cbn [D.then_check] in Accepted
    | lazymatch type of Accepted with
      | D.then_check ?input _ = Some _ => let Lookup := fresh "LookedUp" in destruct input eqn:Lookup
      | D.guarded ?test _ = Some _ =>
          let Guard := fresh "Guard" in apply D.guarded_accept in Accepted as [Guard ->]
      | (if ?test then _ else _) = Some _ => destruct test
      | (match ?test with Some _ => _ | None => _ end) = Some _ => destruct test
      | (match ?test with _ :: _ => _ | [] => _ end) = Some _ => destruct test
      | (match ?test with (_, _) => _ end) = Some _ => destruct test
      | (match ?test with D.Dispose => _ | D.Restart => _ end) = Some _ => destruct test
      | (match ?test with D.Registry => _ | _ => _ end) = Some _ => destruct test
      | Some _ = Some _ => injection Accepted as <-
      | None = Some _ => discriminate
      end ].
  all: try exact Unique.
  all: try solve [match goal with
    | |- context [if ?test then _ else _] => destruct test; exact Unique
    end].
  all: try solve [match goal with
    | Guard : context [D.member ?t (D.used_tokens ?before)] |- _ =>
      change (NoDup (t :: D.used_tokens before)); constructor; [|exact Unique];
      apply D.member_false_spec, negb_true_iff;
      repeat rewrite andb_true_iff in Guard; tauto
    end].
  all: match goal with
    | Admission : D.then_check (D.episode_at ?before ?handler) _ = Some _ |- _ =>
        destruct (D.episode_at before handler); [|discriminate];
        cbn [D.then_check] in Admission;
        apply D.guarded_accept in Admission as [_ ->]; exact Unique
    | Entry : D.guarded ?test _ = Some _ |- _ =>
        apply D.guarded_accept in Entry as [Guard ->];
        cbn [D.with_routing D.add_token D.used_tokens];
        constructor; [|exact Unique];
        apply D.member_false_spec, negb_true_iff;
        repeat rewrite andb_true_iff in Guard; tauto
  end.
Qed.

Theorem accepted_prefix_has_unique_used_tokens commands after :
  D.run_checked D.initial commands = Some after -> NoDup (D.used_tokens after).
Proof.
  assert (Invariant : forall s, NoDup (D.used_tokens s) ->
    D.run_checked s commands = Some after -> NoDup (D.used_tokens after)).
  {
    induction commands as [|command rest IH]; cbn [D.run_checked].
    - intros s Unique [= <-]. exact Unique.
    - intros s Unique. destruct (D.next s command) as [next|] eqn:Step; [|discriminate].
      cbn [D.then_check]. apply IH. eapply accepted_action_preserves_used_token_uniqueness;
        eassumption.
  }
  apply Invariant. constructor.
Qed.

Theorem accepted_route_has_upstream_member_observation prefix s after request slot decision reported path reader :
  D.run_checked D.initial prefix = Some s ->
  D.next s (D.Select request slot decision reported) = Some after ->
  exists req chosen,
    D.get (D.pending_routes (D.routing_state s)) request = Some req /\
    reported = D.admission_tokens chosen /\
    let candidates := D.eligible_registrations s req slot in
    let state := route_state path candidates in
    match D.route_mode req with
    | D.Selection => C.selected_callback (fun _ => true) path state = encoded_route (decision, chosen)
    | D.Broadcast =>
        let audience := hooks (fun _ => true) path state in
        @run event_service (Emit nat) reader audience = Some (audience, id, reported)
    | D.Middleware => D.choose_middleware (D.order_keys (D.routing_state s)) candidates = (decision, chosen)
    end.
Proof.
  intros Prefix Accepted.
  pose proof (accepted_prefix_has_unique_used_tokens _ _ Prefix) as Distinct.
  apply D.selected_admission_batch_is_exact in Accepted as (req & chosen & Pending & Chosen & Tokens & _).
  exists req, chosen. split; [exact Pending|]. split; [exact Tokens|].
  cbn zeta. unfold D.choose_routed_registrations in Chosen. destruct (D.route_mode req).
  - rewrite <- Chosen. apply routing_selection_agrees_with_pinned_contrib.
    now apply eligible_registration_tokens_are_exact_and_unique.
  - rewrite Tokens. exact (routing_broadcast_agrees_with_ordered_eventbus path _ _ _ reader Chosen).
  - exact Chosen.
Qed.

End ManagedProtocol.
