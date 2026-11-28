(** Pure data and selected callbacks share the token-owned contribution bag.
    Owners passed to the observation describe the currently visible tokens. *)
From Stdlib Require Import List Bool PeanoNat Permutation.
From Cordis Require Import Service Listeners Contrib ContribOrder.
Require Import StructuralKeys ScopedSelection.
Import ListNotations.

Module ContributionMember.
Module Key := StructuralKey.

Definition MemberEntry := Key.CallbackEntry nat.
Definition entries_eq := Key.callback_entry_eq nat Nat.eq_dec.
Definition Payload := Key.HandlerValue nat.
Definition payload_eq := Key.handler_value_eq nat Nat.eq_dec.
Definition service := Key.owned_callbacks nat Nat.eq_dec.
Definition erase_token (entry : MemberEntry) : MemberEntry :=
  ((0, snd (fst entry)), snd entry).
Definition erase_tokens := map erase_token.

Definition visible_entries (active : nat -> bool) : list MemberEntry -> list MemberEntry :=
  filter (fun entry => active (fst (fst entry))).
Definition entries_at (active : nat -> bool) path state :=
  filter (Key.visible_at nat 0 path) (visible_entries active state).
Definition resolve_path :=
  resolve nat Key.KeyPath Payload Nat.eq_dec Key.path_eq_dec payload_eq (fun _ => true) fst.

Inductive Selection := Missing | Value (value : nat) | Conflict.

Definition selection (result : @Res nat Payload) : Selection :=
  match result with
  | RAbsent => Missing
  | ROne _ (_, value) => Value value
  | RConflict => Conflict
  end.

Definition priority_register active path state :=
  selection (resolve_path (erase_tokens (visible_entries active state)) 0 path).
Definition selected_callback active path state :=
  selection (resolve_path (visible_entries active state) 0 path).

Definition bucket_tokens state path :=
  map (fun entry => fst (fst entry)) (rev (entries_at (fun _ => true) path state)).

Definition values_at active path state :=
  map (fun entry => snd (snd entry)) (entries_at active path state).
Definition counted (values : list nat) : list (nat * nat) :=
  map (fun value => (value, count_occ Nat.eq_dec values value))
    (isort Nat.leb (nodup Nat.eq_dec values)).
Definition multiset active path state := counted (values_at active path state).

Theorem priority_register_permutation active path left right :
  Permutation left right -> priority_register active path left = priority_register active path right.
Proof.
  intros Order; unfold priority_register, erase_tokens, visible_entries.
  f_equal. apply resolve_perm, Permutation_map, filter_perm, Order.
Qed.

Lemma visible_exact_path token path rank value :
  Key.visible_at nat 0 path (Key.callback_entry nat token path rank value) = true.
Proof.
  unfold Key.visible_at, visible_to, neqb, Key.callback_entry, ename.
  cbn [fst snd]. destruct (Key.path_eq_dec path path); [reflexivity|contradiction].
Qed.

Theorem equal_rank_pair_resolves_by_value active path rank left_token right_token left right :
  active left_token = true -> active right_token = true ->
  priority_register active path
    [Key.callback_entry nat left_token path rank left; Key.callback_entry nat right_token path rank right] =
  if Nat.eq_dec left right then Value left else Conflict.
Proof.
  intros Left Right. unfold priority_register, visible_entries.
  cbn [filter Key.callback_entry fst snd].
  rewrite Left, Right. cbn [filter erase_tokens map erase_token fst snd Key.callback_entry].
  unfold resolve_path, resolve.
  cbn [filter].
  assert (Seen : forall token value, visible_to nat Key.KeyPath Payload Nat.eq_dec Key.path_eq_dec
    (fun _ => true) 0 path (erase_token (Key.callback_entry nat token path rank value)) = true).
  { intros; apply visible_exact_path. }
  rewrite !Seen.
  unfold Contrib.top. cbn [map list_max eval fst snd filter erase_token Key.callback_entry].
  assert (Peak : list_max [rank; rank] = rank).
  { change (Nat.max rank (Nat.max rank 0) = rank). now rewrite Nat.max_0_r, Nat.max_id. }
  rewrite Peak, Nat.eqb_refl.
  change (selection (classify nat Key.KeyPath Payload
    (nodup entries_eq [((0, path), (rank, left)); ((0, path), (rank, right))])) =
    (if Nat.eq_dec left right then Value left else Conflict)).
  cbn [nodup]. destruct (in_dec entries_eq ((0, path), (rank, left)) [((0, path), (rank, right))])
    as [[Equal|Absurd]|Different]; try contradiction.
  - inversion Equal; subst. destruct (Nat.eq_dec left left); [reflexivity|contradiction].
  - destruct (Nat.eq_dec left right) as [->|NotEqual]; [contradict Different; now left|reflexivity].
Qed.

Theorem selected_callback_permutation active path left right :
  Permutation left right -> selected_callback active path left = selected_callback active path right.
Proof.
  intros Order; unfold selected_callback, visible_entries.
  f_equal. apply resolve_perm, filter_perm, Order.
Qed.

Lemma counted_permutation left right :
  Permutation left right -> counted left = counted right.
Proof.
  intros Order. unfold counted.
  assert (Same : isort Nat.leb (nodup Nat.eq_dec left) = isort Nat.leb (nodup Nat.eq_dec right)).
  { apply isort_perm_eq.
    - intros a b. repeat rewrite Nat.leb_le. apply Nat.le_ge_cases.
    - intros a b c. repeat rewrite Nat.leb_le. apply Nat.le_trans.
    - intros a b. repeat rewrite Nat.leb_le. apply Nat.le_antisymm.
    - apply NoDup_Permutation; try apply NoDup_nodup.
      intros value. repeat rewrite nodup_In. split; intros Member.
      + exact (Permutation_in value Order Member).
      + exact (Permutation_in value (Permutation_sym Order) Member). }
  rewrite Same. apply map_ext. intros value. f_equal.
  apply (proj1 (@Permutation_count_occ nat Nat.eq_dec left right)), Order.
Qed.

Theorem multiset_permutation active path left right :
  Permutation left right -> multiset active path left = multiset active path right.
Proof.
  intros Order; unfold multiset, values_at, entries_at, visible_entries.
  apply counted_permutation, Permutation_map, filter_perm, filter_perm, Order.
Qed.

Theorem multiset_counts_exact_occurrences active path entries value count :
  In (value, count) (multiset active path entries) <->
  In value (values_at active path entries) /\ count = count_occ Nat.eq_dec (values_at active path entries) value.
Proof.
  unfold multiset, counted. rewrite in_map_iff.
  split.
  - intros (v & Eq & Present); injection Eq as -> <-.
    split; [|reflexivity].
    apply (proj1 (nodup_In Nat.eq_dec _ _)).
    exact (Permutation_in _ (isort_perm _ _) Present).
  - intros [Present ->]. exists value; split; [reflexivity|].
    apply (proj2 (nodup_In Nat.eq_dec _ _)) in Present.
    exact (Permutation_in _ (Permutation_sym (isort_perm _ _)) Present).
Qed.

Definition put state token path priority value :=
  let entry := Key.callback_entry nat token path priority value in
  match crun nat Key.KeyPath Payload Nat.eq_dec Key.path_eq_dec payload_eq (fun _ => true) fst
      (Contribute entry) token state with
  | Some (next, undo, _) => Some (next, undo)
  | None => None
  end.

Theorem put_agrees_with_upstream_run state token path priority value :
  put state token path priority value =
  option_map (fun '((next, undo), _) => (next, undo))
    (@run service (Key.register nat Nat.eq_dec token path priority value) token state).
Proof. reflexivity. Qed.

Theorem put_uses_exact_owned_inverse state token path priority value :
  let entry := Key.callback_entry nat token path priority value in
  let undo := remove_first MemberEntry entries_eq entry in
  put state token path priority value = Some (entry :: state, undo) /\
  undo (entry :: state) = state.
Proof. cbn zeta. split; [reflexivity|apply rf_head]. Qed.

Theorem erase_tokens_commutes_with_live_withdrawal entry state :
  In entry state ->
  Permutation (erase_tokens (remove_first MemberEntry entries_eq entry state))
    (remove_first MemberEntry entries_eq (erase_token entry) (erase_tokens state)).
Proof.
  intros Live. unfold erase_tokens.
  apply Permutation_cons_inv with (a := erase_token entry).
  transitivity (map erase_token state).
  - symmetry. exact (Permutation_map erase_token (rf_perm MemberEntry entries_eq entry state Live)).
  - apply rf_perm, in_map, Live.
Qed.

Theorem data_write_preserves_other_member
    writer member token key priority value state :
  writer <> member ->
  let entry := Key.callback_entry nat token (Key.method_path writer key) priority value in
  Key.project_method nat (Key.SelectedMember member) (entry :: state) =
  Key.project_method nat (Key.SelectedMember member) state.
Proof. apply Key.method_insert_preserves_other_method. Qed.

Theorem data_withdraw_preserves_other_member
    writer member token key priority value state :
  writer <> member ->
  let entry := Key.callback_entry nat token (Key.method_path writer key) priority value in
  Key.project_method nat (Key.SelectedMember member) (remove_first MemberEntry entries_eq entry state) =
  Key.project_method nat (Key.SelectedMember member) state.
Proof. apply Key.method_withdraw_preserves_other_method. Qed.

(** Candidate IDs supply provider identity to the same finite maximum/tie
    selector used by the scoped verification. *)
Definition provider candidates :=
  let winners := ScopedSelection.top candidates in
  match winners with [] => Missing | [(generation, _)] => Value generation | _ => Conflict end.

End ContributionMember.

From Stdlib Require Extraction ExtrOcamlBasic ExtrOcamlNatInt.
Extraction Language OCaml.
Set Extraction Output Directory ".".
Extraction "data_reference.ml"
  StructuralKey.decode StructuralKey.method_path
  ContributionMember.put ContributionMember.priority_register
  ContributionMember.multiset ContributionMember.selected_callback ContributionMember.provider
  ContributionMember.bucket_tokens.
