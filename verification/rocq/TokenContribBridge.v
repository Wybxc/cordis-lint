(** Relate the executable downstream representation to upstream token
    ownership, with a separate immutable initializer bag. *)
From Stdlib Require Import List Bool PeanoNat Permutation.
From Cordis Require Import Prelude Service Contrib Listeners.
From Cordis Require TokenContrib EventBus.
Require Import Extract.
Import ListNotations.

Module TokenBridge.

Local Notation Owned := (TokenContrib.Owned nat nat PriorityValue).
Local Notation OwnedState := (list Owned).
Local Notation unique := (TokenContrib.tokens_unique nat nat PriorityValue).
Local Notation withdraw := (TokenContrib.withdraw_token nat nat PriorityValue).
Local Notation untag := (TokenContrib.erase_owned nat nat PriorityValue).
Local Notation remove := (remove_first Entries Extract.entry_eq).

Definition token_service : Service :=
  TokenContrib.TokenContrib nat nat PriorityValue Nat.eq_dec Nat.eq_dec value_eq
    (fun _ => true) fst.
Definition logical_put (a : Put) : Entries := ((1, put_slot a), put_data a).
Definition encoded_put (a : Put) token : Entries := ((S token, put_slot a), put_data a).

Definition encode_owned (cell : Owned) : Entries :=
  let '(token, ((_, slot), value)) := cell in ((S token, slot), value).
Definition serialize initial (owned : OwnedState) := map encode_owned owned ++ initial.
Definition owned_dynamic (item : Owned) : Prop := fst (fst (snd item)) = 1.
Definition initializer_entry (entry : Entries) : Prop := is_initial entry = true.

Record related concrete initial owned : Prop := {
  initial_shape : Forall initializer_entry initial;
  owned_shape : Forall owned_dynamic owned;
  stored_bag : Permutation concrete (serialize initial owned)
}.

Fixpoint split_store (concrete : list Entries) : list Entries * OwnedState :=
  match concrete with
  | [] => ([], [])
  | ((tag, slot), data) :: rest =>
      let '(initial, owned) := split_store rest in
      match tag with
      | 0 => (((0, slot), data) :: initial, owned)
      | S token => (initial, (token, ((1, slot), data)) :: owned)
      end
  end.

Theorem every_concrete_store_has_a_split concrete :
  let '(initial, owned) := split_store concrete in related concrete initial owned.
Proof.
  induction concrete as [|[[tag slot] data] rest IH].
  - constructor; constructor.
  - cbn [split_store] in *.
    destruct (split_store rest) as [initial owned] eqn:Tail. simpl in *.
    destruct IH as [Initial Dynamic Contents].
    destruct tag as [|token].
    + constructor.
      * constructor; [reflexivity|exact Initial].
      * exact Dynamic.
      * change (Permutation (((0, slot), data) :: rest)
          (map encode_owned owned ++ ((0, slot), data) :: initial)).
        exact (Permutation_trans (perm_skip _ Contents) (Permutation_middle _ _ _)).
    + constructor.
      * exact Initial.
      * constructor; [reflexivity|exact Dynamic].
      * exact (perm_skip _ Contents).
Qed.

Theorem reference_put_projects_to_token_put a token concrete initial owned :
  related concrete initial owned ->
  ~ In token (map fst owned) ->
  @run reference_service a token concrete =
    Some (encoded_put a token :: concrete, remove (encoded_put a token), None) /\
  @run token_service (Contribute (logical_put a)) token owned =
    Some ((token, logical_put a) :: owned, withdraw token, None) /\
  related (encoded_put a token :: concrete) initial ((token, logical_put a) :: owned).
Proof.
  intros [Initial Dynamic Contents] Fresh.
  split; [apply put_sets_actual_entry|]. split.
  - exact (TokenContrib.fresh_put_accepted nat nat PriorityValue Nat.eq_dec Nat.eq_dec
      value_eq (fun _ => true) fst (logical_put a) token owned Fresh).
  - constructor; [exact Initial|constructor; [reflexivity|exact Dynamic]|].
    exact (perm_skip _ Contents).
Qed.

Lemma remove_distinct_head wanted head tail :
  head <> wanted -> remove wanted (head :: tail) = head :: remove wanted tail.
Proof.
  intro Different. cbn [remove_first].
  destruct (Extract.entry_eq head wanted); congruence.
Qed.

Lemma token_withdraw_at_head token entry tail :
  withdraw token ((token, entry) :: tail) = withdraw token tail.
Proof.
  unfold TokenContrib.withdraw_token, EventBus.remove_tok.
  cbn [filter fst]. now rewrite Nat.eqb_refl.
Qed.

Lemma withdraw_absent token owned :
  ~ In token (map fst owned) -> withdraw token owned = owned.
Proof.
  intro Absent. apply TokenContrib.withdraw_token_when_absent.
  destruct (TokenContrib.token_live nat nat PriorityValue token owned) eqn:Live; [|reflexivity].
  apply TokenContrib.token_live_iff in Live. contradiction.
Qed.

Lemma exact_withdrawal_from_serialized a token initial owned :
  unique owned ->
  In (token, logical_put a) owned ->
  remove (encoded_put a token) (serialize initial owned) = serialize initial (withdraw token owned).
Proof.
  induction owned as [|[other entry] rest IH]; [contradiction|].
  intros Unique Live. unfold TokenContrib.tokens_unique in Unique. cbn [map fst] in Unique.
  inversion Unique as [|? ? Fresh UniqueTail]; subst.
  destruct (Nat.eq_dec token other) as [Same|Different].
  - subst other. destruct Live as [At|Later].
    + inversion At; subst entry.
      unfold serialize. cbn [map app encode_owned logical_put].
      rewrite rf_head, token_withdraw_at_head, withdraw_absent by exact Fresh.
      reflexivity.
    + exfalso. apply Fresh. exact (in_map fst rest (token, logical_put a) Later).
  - assert (TailLive : In (token, logical_put a) rest).
    { destruct Live as [At|Later]; [injection At as Bad _; congruence|exact Later]. }
    unfold serialize. cbn [map app].
    rewrite remove_distinct_head.
    2:{ intro Same. apply Different. destruct entry as [[tag slot] value].
        cbn [encode_owned encoded_put] in Same. injection Same as Eq _ _. congruence. }
    rewrite (TokenContrib.withdraw_token_other nat nat PriorityValue _ _ _ _ Different).
    cbn [map app]. f_equal. now apply IH.
Qed.

Lemma withdrawn_entries_were_owned (owned : OwnedState) token item :
  In item (withdraw token owned) -> In item owned.
Proof.
  unfold TokenContrib.withdraw_token, EventBus.remove_tok.
  now rewrite filter_In; intros [Member _].
Qed.

Theorem exact_live_inverse_transports a token concrete initial owned :
  related concrete initial owned ->
  unique owned ->
  In (token, logical_put a) owned ->
  related (remove (encoded_put a token) concrete) initial (withdraw token owned).
Proof.
  intros [Initial Dynamic Contents] Unique Live. constructor; [exact Initial| |].
  - rewrite Forall_forall in *. intros item Member.
    apply Dynamic. eapply withdrawn_entries_were_owned; exact Member.
  - rewrite <- (exact_withdrawal_from_serialized a token initial owned Unique Live).
    now apply rf_respects.
Qed.

Lemma initializer_erases_identically entry :
  initializer_entry entry -> erase_entry entry = entry.
Proof. destruct entry as [[tag slot] value]. destruct tag; [reflexivity|discriminate]. Qed.

Lemma encode_erases_to_logical_entry item :
  owned_dynamic item -> erase_entry (encode_owned item) = snd item.
Proof.
  destruct item as [token [[tag slot] value]].
  unfold owned_dynamic. cbn [fst snd]. intros ->. reflexivity.
Qed.

Lemma serialized_erasures initial owned :
  Forall initializer_entry initial -> Forall owned_dynamic owned ->
  erase (serialize initial owned) = untag owned ++ initial.
Proof.
  intros Initial Dynamic. unfold erase, serialize, TokenContrib.erase_owned.
  rewrite map_app, map_map. f_equal.
  - apply map_ext_in. intros item Member. apply encode_erases_to_logical_entry.
    eapply Forall_forall; eauto.
  - induction Initial as [|entry rest Shape Shapes IH]; [reflexivity|].
    cbn [map]. now rewrite (initializer_erases_identically _ Shape), IH.
Qed.

Theorem erased_state_keeps_initial_and_dynamic_bags concrete initial owned :
  related concrete initial owned ->
  Permutation (erase concrete) (untag owned ++ initial).
Proof.
  intros [Initial Dynamic Contents].
  rewrite <- (serialized_erasures _ _ Initial Dynamic).
  now apply Permutation_map.
Qed.

Theorem reference_live_inverse_erases_via_upstream a token concrete initial owned :
  related concrete initial owned ->
  unique owned ->
  In (token, logical_put a) owned ->
  Permutation (erase (remove (encoded_put a token) concrete))
    (remove (logical_put a) (untag owned) ++ initial).
Proof.
  intros Related Unique Live.
  eapply Permutation_trans.
  - apply erased_state_keeps_initial_and_dynamic_bags.
    exact (exact_live_inverse_transports a token concrete initial owned Related Unique Live).
  - apply Permutation_app_tail.
    exact (TokenContrib.withdraw_live_token_erases_to_one_copy nat nat PriorityValue
      Nat.eq_dec Nat.eq_dec value_eq owned token (logical_put a) Unique Live).
Qed.

Lemma uniform_partition {A} (predicate : A -> bool) expected values :
  Forall (fun x => predicate x = expected) values ->
  filter predicate values = (if expected then values else []) /\
  filter (fun x => negb (predicate x)) values = (if expected then [] else values).
Proof.
  destruct expected; induction 1 as [|value rest Equal Tail [One Other]];
    cbn [filter]; try rewrite Equal, One, Other; split; reflexivity.
Qed.

Lemma dynamic_bag_has_no_initial_entries owned :
  Forall owned_dynamic owned ->
  Forall (fun entry => is_initial entry = false) (untag owned).
Proof.
  rewrite !Forall_forall. intros Dynamic entry Member.
  apply in_map_iff in Member as (item & <- & Owned).
  unfold owned_dynamic in Dynamic.
  unfold is_initial. now rewrite (Dynamic _ Owned).
Qed.

Definition with_initializer_fallback initial slot (answer : Res nat PriorityValue) :=
  match answer with
  | RAbsent => lookup_entries initial 0 slot
  | ready => ready
  end.

Theorem upstream_read_and_initializer_preserve_host_observation raw initial owned slot token :
  related raw initial owned ->
  @run token_service (Read 1 slot) token owned =
    Some (owned, id, Some (lookup_entries (untag owned) 1 slot)) /\
  observe_slot raw slot =
    with_initializer_fallback initial slot (lookup_entries (untag owned) 1 slot).
Proof.
  intros [Initial Dynamic Contents].
  split; [reflexivity|].
  rewrite (observe_slot_permutation _ _ _ Contents).
  unfold observe_slot. rewrite (serialized_erasures _ _ Initial Dynamic).
  destruct (uniform_partition is_initial true initial Initial) as [StaticOnly NoDynamic].
  destruct (uniform_partition is_initial false (untag owned)
    (dynamic_bag_has_no_initial_entries _ Dynamic)) as [NoInitial LiveOnly].
  assert (InitialOnly : filter is_initial (untag owned ++ initial) = initial).
  { rewrite filter_app. exact (f_equal2 (@app Entries) NoInitial StaticOnly). }
  assert (DynamicOnly : filter (fun entry => negb (is_initial entry)) (untag owned ++ initial) = untag owned).
  { rewrite filter_app. etransitivity; [exact (f_equal2 (@app Entries) LiveOnly NoDynamic)|apply app_nil_r]. }
  pose proof (f_equal (fun entries => lookup_entries entries 1 slot) DynamicOnly) as SameAnswer.
  rewrite SameAnswer. unfold with_initializer_fallback.
  destruct (lookup_entries (untag owned) 1 slot); try reflexivity.
  exact (f_equal (fun entries => lookup_entries entries 0 slot) InitialOnly).
Qed.

End TokenBridge.

Print Assumptions TokenBridge.every_concrete_store_has_a_split.
Print Assumptions TokenBridge.reference_put_projects_to_token_put.
Print Assumptions TokenBridge.exact_live_inverse_transports.
Print Assumptions TokenBridge.erased_state_keeps_initial_and_dynamic_bags.
Print Assumptions TokenBridge.reference_live_inverse_erases_via_upstream.
Print Assumptions TokenBridge.upstream_read_and_initializer_preserve_host_observation.

Module SplitExamples.
Import TokenBridge.

Definition baseline : list Entries := [((0, 7), (0, 31))].
Definition contribution : Put := (false, (7, (5, 42))).

Definition put_and_partial_unload :=
  match @run reference_service contribution 10 baseline with
  | Some (once, first_inverse, _) =>
      match @run reference_service contribution 11 once with
      | Some (both, second_inverse, _) =>
          let partly := first_inverse both in
          Some (split_store both, split_store partly, observe_slot partly 7,
                observe_slot (second_inverse partly) 7)
      | None => None
      end
  | None => None
  end.

Example equal_contributions_withdraw_separately_and_restore_initial_value :
  put_and_partial_unload =
    Some ((baseline, [(11, logical_put contribution); (10, logical_put contribution)]),
          (baseline, [(11, logical_put contribution)]),
          ROne 1 (5, 42), ROne 0 (0, 31)).
Proof. vm_compute. reflexivity. Qed.

Example reusing_a_token_requires_the_explicit_freshness_boundary :
  let occupied := encoded_put contribution 10 :: baseline in
  let '(initial, owned) := split_store occupied in
  (exists next, @run reference_service contribution 10 occupied = Some next) /\
  @run token_service (Contribute (logical_put contribution)) 10 owned = None.
Proof. vm_compute. split; [now eexists|reflexivity]. Qed.

End SplitExamples.

Print Assumptions SplitExamples.equal_contributions_withdraw_separately_and_restore_initial_value.
Print Assumptions SplitExamples.reusing_a_token_requires_the_explicit_freshness_boundary.
