(** An extensional Map/Set bucket projection for the managed contribution store.
    A bucket has the insertion order of its fresh object identities. The
    upstream list conses each contribution, so bucket lookup reverses it.
    An omitted slot and an empty slot have the same observations. *)
From Stdlib Require Import List Bool PeanoNat Permutation.
From Cordis Require Import Service Contrib Listeners EventBus.
Require ContributionMembers ManagedProtocol MiddlewareOrder ScopedSelection StructuralKeys.
Import ListNotations.

Module ContributionBuckets.
Module C := ContributionMembers.ContributionMember.
Module M := ManagedProtocol.ManagedProtocol.
Module O := MiddlewareOrder.OrderedMiddleware.
Module K := StructuralKeys.StructuralKey.

Definition Buckets := K.KeyPath -> list C.MemberEntry.
Definition physical_bucket (state : list C.MemberEntry) key :=
  rev (C.entries_at (fun _ => true) key state).
Definition represents (buckets : Buckets) state :=
  forall key, buckets key = physical_bucket state key.
Theorem extracted_tokens_follow_the_physical_bucket buckets state key :
  represents buckets state ->
  C.bucket_tokens state key = map M.token (buckets key).
Proof. intros Represented. rewrite Represented. reflexivity. Qed.

Definition same_key (entry : C.MemberEntry) key := K.path_eq_dec (M.position entry) key.
Definition without token (entries : list C.MemberEntry) :=
  filter (fun entry => negb (Nat.eqb (M.token entry) token)) entries.
Definition append_owned (buckets : Buckets) entry : Buckets := fun key =>
  if same_key entry key then buckets key ++ [entry] else buckets key.
Definition withdraw_owned (buckets : Buckets) entry : Buckets := fun key =>
  if same_key entry key then without (M.token entry) (buckets key) else buckets key.

Lemma append_bucket state entry key :
  physical_bucket (entry :: state) key = append_owned (physical_bucket state) entry key.
Proof.
  unfold physical_bucket at 1. rewrite M.filter_paths_commute. cbn [filter andb].
  unfold append_owned, same_key.
  destruct (K.path_eq_dec (M.position entry) key) as [Same|Different].
  - apply M.visible_path_iff in Same. rewrite Same. cbn [rev].
    unfold physical_bucket. now rewrite M.filter_paths_commute.
  - rewrite (M.foreign_path_is_invisible _ _ Different). unfold physical_bucket.
    now rewrite M.filter_paths_commute.
Qed.

Theorem map_set_insert_refines_actual_contrib buckets state token key priority value :
  represents buckets state ->
  let entry := K.callback_entry nat token key priority value in
  let inserted := append_owned buckets entry in
  let inverse := remove_first C.MemberEntry C.entries_eq entry in
  C.put state token key priority value = Some (entry :: state, inverse) /\
  represents inserted (entry :: state).
Proof.
  intros Before. cbn zeta. split; [apply C.put_uses_exact_owned_inverse|].
  intros sought. rewrite append_bucket. unfold append_owned. now rewrite Before.
Qed.


Lemma token_erase_bucket state entry key :
  NoDup (map M.token state) -> In entry state ->
  physical_bucket (M.withdraw entry state) key = without (M.token entry) (physical_bucket state key).
Proof.
  intros Fresh Live. rewrite (M.withdrawal_is_exact_token_deletion _ _ Fresh Live).
  unfold physical_bucket, without. rewrite !M.filter_paths_commute, filter_rev.
  now rewrite EventBus.filter_comm.
Qed.

Lemma foreign_bucket_contains_no_owned_token state entry key :
  NoDup (map M.token state) -> In entry state -> M.position entry <> key ->
  ~ In (M.token entry) (map M.token (physical_bucket state key)).
Proof.
  intros Distinct Live Different Found.
  apply in_map_iff in Found as (other & Same & Indexed).
  unfold physical_bucket in Indexed. apply (Permutation_in _ (Permutation_sym (Permutation_rev _))) in Indexed.
  rewrite M.filter_paths_commute in Indexed.
  apply filter_In in Indexed as [Stored Visible]. cbn [andb] in Visible.
  apply M.visible_path_iff in Visible.
  assert (SameEntry : other = entry).
  { clear Different Visible. revert entry other Stored Live Same Distinct.
    induction state as [|head rest IH]; [contradiction|].
    intros entry other [<-|Stored] [<-|Live] Same Distinct; [reflexivity| | |].
    all: inversion Distinct as [|? ? Unseen Tail].
    - exfalso. apply Unseen. rewrite Same. now apply in_map.
    - exfalso. apply Unseen. rewrite <- Same. now apply in_map.
    - eapply IH; eassumption. }
  subst other; contradiction.
Qed.

Theorem map_set_withdraw_refines_exact_contrib_inverse buckets state entry :
  represents buckets state -> NoDup (map M.token state) -> In entry state ->
  represents (withdraw_owned buckets entry) (M.withdraw entry state).
Proof.
  intros Before Distinct Live key. rewrite token_erase_bucket by assumption.
  unfold withdraw_owned, same_key. rewrite Before.
  destruct (K.path_eq_dec (M.position entry) key) as [Same|Other]; [reflexivity|].
  unfold without. symmetry. apply M.foreign_token_filter_is_identity.
  eapply foreign_bucket_contains_no_owned_token; eassumption.
Qed.

Theorem stale_revoker_is_noop buckets entry :
  (forall key, ~ In (M.token entry) (map M.token (buckets key))) ->
  forall key, withdraw_owned buckets entry key = buckets key.
Proof.
  intros Absent key. unfold withdraw_owned, same_key, without.
  destruct (K.path_eq_dec (M.position entry) key); [apply M.foreign_token_filter_is_identity, Absent|reflexivity].
Qed.

Definition eligible_tokens active (bucket : list C.MemberEntry) :=
  filter (fun entry => active (M.token entry)) bucket.

Theorem active_bucket_is_actual_upstream_observer_input buckets state active key :
  represents buckets state ->
  eligible_tokens active (buckets key) = rev (C.entries_at active key state).
Proof.
  intros Before. rewrite Before. unfold eligible_tokens, physical_bucket.
  rewrite filter_rev, !M.filter_paths_commute.
  apply f_equal. clear Before. induction state as [|entry tail IH]; [reflexivity|].
  cbn [filter andb].
  destruct (K.visible_at nat 0 key entry) eqn:Visible, (active (M.token entry)) eqn:Eligible;
    cbn [filter andb]; rewrite ?Eligible; first [exact IH | f_equal; exact IH].
Qed.

Corollary bucket_broadcast_is_actual_eventbus_hooks buckets state active key :
  represents buckets state ->
  map (fun entry => (M.token entry, M.payload entry)) (eligible_tokens active (buckets key)) =
  M.hooks active key state.
Proof. intros Before; unfold M.hooks; now rewrite (active_bucket_is_actual_upstream_observer_input _ _ _ _ Before). Qed.

Definition semantic_ranked (entry : C.MemberEntry) := (M.payload entry, fst (snd entry)).
Definition semantic (bucket : list C.MemberEntry) := map semantic_ranked bucket.
Definition count_by_value (items : list (nat * nat)) value := count_occ Nat.eq_dec (map fst items) value.
Definition unique_max (items : list (nat * nat)) : C.Selection :=
  match ScopedSelection.top items with [] => C.Missing | [(value, _)] => C.Value value | _ => C.Conflict end.
Definition chain (tie_key : nat -> list nat) (items : list (nat * nat)) :=
  let coordinate item := (snd item, tie_key (fst item)) in
  if O.distinct (map coordinate items) then Some (O.sort coordinate items) else None.

Lemma map_rank_top (entries : list C.MemberEntry) :
  ScopedSelection.top (semantic entries) =
    map semantic_ranked (filter (fun entry => Nat.eqb (fst (snd entry))
       (list_max (map (fun record => fst (snd record)) entries))) entries).
Proof.
  unfold semantic, ScopedSelection.top, ScopedSelection.top_at.
  assert (Peak : forall records : list C.MemberEntry,
    ScopedSelection.peak (map semantic_ranked records) = list_max (map (fun entry => fst (snd entry)) records)).
  { induction records as [|head tail IH]; [reflexivity|].
    change (Nat.max (fst (snd head)) (ScopedSelection.peak (map semantic_ranked tail)) =
      Nat.max (fst (snd head)) (list_max (map (fun entry => fst (snd entry)) tail))).
    now rewrite IH. }
  rewrite Peak, filter_map_swap. reflexivity.
Qed.

Lemma member_tokens_count_occurrences (entries : list C.MemberEntry) :
  NoDup (map M.token entries) -> NoDup entries.
Proof.
  induction entries as [|head tail IH]; [constructor|].
  cbn [map]. intros Distinct. inversion Distinct as [|? ? Fresh All].
  constructor; [|now apply IH]. intros Present. apply Fresh. now apply in_map.
Qed.

Theorem unique_max_erases_tokens_but_not_registrations active key state :
  NoDup (map M.token state) ->
  unique_max (semantic (C.entries_at active key state)) = C.selected_callback active key state.
Proof.
  intros Distinct. rewrite M.callback_reads_this_path. unfold unique_max.
  rewrite map_rank_top. unfold Contrib.top. fold C.entries_eq.
  assert (Unique : NoDup (C.entries_at active key state)).
  { rewrite M.filter_paths_commute. apply NoDup_filter, member_tokens_count_occurrences, Distinct. }
  rewrite nodup_fixed_point by now apply NoDup_filter.
  destruct (filter _ _) as [|[[token position] [rank value]] [|other rest]]; reflexivity.
Qed.

Theorem semantic_observers_respect_permutation tie_key left right :
  Permutation left right ->
  (forall value, count_by_value left value = count_by_value right value) /\
  unique_max left = unique_max right /\ chain tie_key left = chain tie_key right.
Proof.
  intros Same. split.
  - intros value. apply (proj1 (@Permutation_count_occ nat Nat.eq_dec _ _)), Permutation_map, Same.
  - split.
    + unfold unique_max. pose proof (proj2 (ScopedSelection.top_permutation _ _ Same)) as PermTop.
      destruct (ScopedSelection.top left) as [|[value rank] [|other tail]].
      * now rewrite (Permutation_nil PermTop).
      * now rewrite (Permutation_length_1_inv PermTop).
      * apply Permutation_length in PermTop.
        destruct (ScopedSelection.top right) as [|[x y] [|? ?]]; cbn [length] in PermTop;
          try discriminate; reflexivity.
    + unfold chain.
      rewrite (O.conflict_depends_only_on_contributions _ _ (Permutation_map _ Same)).
      destruct (O.distinct _ ) eqn:Distinct; [|reflexivity].
      f_equal. apply O.distinct_order_coordinates_fix_exact_receipts; [exact Same|].
      now rewrite (O.conflict_depends_only_on_contributions _ _ (Permutation_map _ Same)).
Qed.

Theorem exact_withdrawal_erases_to_one_semantic_copy entry state :
  In entry state ->
  Permutation (semantic state) (semantic_ranked entry :: semantic (M.withdraw entry state)).
Proof.
  intros Live. unfold semantic, M.withdraw.
  exact (Permutation_map semantic_ranked (rf_perm C.MemberEntry C.entries_eq entry state Live)).
Qed.

Theorem exact_withdrawal_decrements_value_count_once entry state :
  In entry state ->
  count_by_value (semantic state) (M.payload entry) =
  S (count_by_value (semantic (M.withdraw entry state)) (M.payload entry)).
Proof.
  intros Live. pose proof (exact_withdrawal_erases_to_one_semantic_copy _ _ Live) as Bag.
  apply (Permutation_map fst) in Bag.
  apply (proj1 (@Permutation_count_occ nat Nat.eq_dec _ _)) with (x := M.payload entry) in Bag.
  cbn [map semantic_ranked fst count_occ] in Bag. destruct (Nat.eq_dec (M.payload entry) (M.payload entry));
    [exact Bag|contradiction].
Qed.

Theorem active_bucket_withdraws_owned_token_in_place buckets active entry key :
  eligible_tokens active (withdraw_owned buckets entry key) =
  if same_key entry key then without (M.token entry) (eligible_tokens active (buckets key))
  else eligible_tokens active (buckets key).
Proof.
  unfold eligible_tokens, withdraw_owned, without.
  destruct (same_key entry key); [apply EventBus.filter_comm|reflexivity].
Qed.

Lemma filter_preserves_unique_tokens (keep : C.MemberEntry -> bool) state :
  NoDup (map M.token state) -> NoDup (map M.token (filter keep state)).
Proof.
  induction state as [|first rest IH]; [constructor|].
  cbn [map filter]. intros Distinct. inversion Distinct as [|? ? Fresh Tail].
  destruct (keep first); [|now apply IH]. cbn [map]. constructor; [|now apply IH].
  intros Present. apply Fresh. apply in_map_iff in Present as (other & <- & Indexed).
  apply filter_In in Indexed as [Live _]. now apply in_map.
Qed.

Theorem same_key_active_withdrawal_decrements_count_of_exact_value buckets state entry active key :
  represents buckets state ->
  NoDup (map M.token state) ->
  In entry state -> M.position entry = key -> active (M.token entry) = true ->
  count_by_value (semantic (eligible_tokens active (buckets key))) (M.payload entry) =
  S (count_by_value (semantic (eligible_tokens active (withdraw_owned buckets entry key))) (M.payload entry)).
Proof.
  intros Represents Unique Live Key Active.
  rewrite active_bucket_withdraws_owned_token_in_place.
  unfold same_key. destruct (K.path_eq_dec (M.position entry) key) as [Same|]; [|contradiction].
  rewrite (active_bucket_is_actual_upstream_observer_input _ _ _ _ Represents).
  assert (Located : In entry (rev (C.entries_at active key state))).
  { apply (Permutation_in _ (Permutation_rev _)). rewrite M.filter_paths_commute. apply filter_In.
    split; [exact Live|]. apply andb_true_iff. split; [exact Active|]. now apply M.visible_path_iff. }
  assert (LocalUnique : NoDup (map M.token (rev (C.entries_at active key state)))).
  { rewrite M.filter_paths_commute, map_rev. now apply NoDup_rev, filter_preserves_unique_tokens. }
  unfold without. rewrite <- (M.withdrawal_is_exact_token_deletion _ _ LocalUnique Located).
  now apply exact_withdrawal_decrements_value_count_once.
Qed.

Theorem absent_identity_survives_fresh_unrelated_append buckets retired new :
  M.token retired <> M.token new ->
  (forall key, ~ In (M.token retired) (map M.token (buckets key))) ->
  forall key, withdraw_owned (append_owned buckets new) retired key = append_owned buckets new key.
Proof.
  intros Other Absent. apply stale_revoker_is_noop.
  intros key. unfold append_owned. destruct (same_key new key); [|apply Absent].
  rewrite map_app, in_app_iff. cbn [map In]. intros [Still|[Equal|[]]]; [exact (Absent key Still)|].
  apply Other. now symmetry.
Qed.

Theorem active_bucket_count_observation_is_existing_multiset buckets state active key :
  represents buckets state ->
  C.counted (map M.payload (eligible_tokens active (buckets key))) = C.multiset active key state.
Proof.
  intros Before. rewrite (active_bucket_is_actual_upstream_observer_input _ _ _ _ Before).
  unfold C.multiset, C.values_at. apply C.counted_permutation, Permutation_map.
  symmetry. apply Permutation_rev.
Qed.

Theorem active_bucket_selected_callback_is_existing_resolution buckets state active key :
  represents buckets state -> NoDup (map M.token state) ->
  unique_max (semantic (eligible_tokens active (buckets key))) = C.selected_callback active key state.
Proof.
  intros Before Unique. rewrite (active_bucket_is_actual_upstream_observer_input _ _ _ _ Before).
  rewrite <- (unique_max_erases_tokens_but_not_registrations active key state Unique).
  pose proof (Permutation_sym (Permutation_rev (C.entries_at active key state))) as Reverse.
  pose proof (semantic_observers_respect_permutation (fun _ => []) _ _ (Permutation_map semantic_ranked Reverse))
    as (_ & Selection & _).
  exact Selection.
Qed.

Theorem fresh_upstream_insert_and_actual_inverse_preserve_token_uniqueness state entry :
  NoDup (map M.token state) -> ~ In (M.token entry) (map M.token state) ->
  NoDup (map M.token (entry :: state)) /\ NoDup (map M.token (M.withdraw entry (entry :: state))).
Proof.
  intros Unique Fresh. split; [now constructor|]. unfold M.withdraw. now rewrite rf_head.
Qed.

End ContributionBuckets.
Print Assumptions ContributionBuckets.map_set_insert_refines_actual_contrib.
Print Assumptions ContributionBuckets.map_set_withdraw_refines_exact_contrib_inverse.
Print Assumptions ContributionBuckets.stale_revoker_is_noop.
Print Assumptions ContributionBuckets.active_bucket_is_actual_upstream_observer_input.
Print Assumptions ContributionBuckets.bucket_broadcast_is_actual_eventbus_hooks.
Print Assumptions ContributionBuckets.unique_max_erases_tokens_but_not_registrations.
Print Assumptions ContributionBuckets.semantic_observers_respect_permutation.
Print Assumptions ContributionBuckets.exact_withdrawal_decrements_value_count_once.
Print Assumptions ContributionBuckets.same_key_active_withdrawal_decrements_count_of_exact_value.
Print Assumptions ContributionBuckets.absent_identity_survives_fresh_unrelated_append.
Print Assumptions ContributionBuckets.active_bucket_count_observation_is_existing_multiset.
Print Assumptions ContributionBuckets.active_bucket_selected_callback_is_existing_resolution.
Print Assumptions ContributionBuckets.fresh_upstream_insert_and_actual_inverse_preserve_token_uniqueness.
