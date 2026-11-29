(** A cataloged callback namespace has one bag of owned registrations.
    Its directory is the metadata multiset of eligible entries. Dispatch
    chooses at a key from the same eligible entries. The caller supplies
    eligibility, just as the runtime checks a binding's active lineage
    and each owner generation's full active view before observing it.

    The model assumes one live entry per token. It describes the member
    algebra and does not check metadata payloads in lifecycle traces. *)

From Stdlib Require Import List Bool PeanoNat Permutation Lia.
From Cordis Require Import Services.EventBus.
Import ListNotations.

Module CatalogedCallback.
Section Members.
  Context {Token Key Metadata Handler : Type}.
  Context (token_eq : forall x y : Token, {x = y} + {x <> y}).
  Context (key_eq : forall x y : Key, {x = y} + {x <> y}).

  Record Entry := registration {
    token : Token;
    position : Key;
    priority : nat;
    metadata : Metadata;
    handler : Handler;
  }.

  Definition Bag := list Entry.
  Definition Owned (bag : Bag) := NoDup (map token bag).
  Definition add (entry : Entry) (bag : Bag) : Bag := entry :: bag.

  Definition keeps (id : Token) (entry : Entry) : bool :=
    if token_eq (token entry) id then false else true.
  Definition withdraw (id : Token) (bag : Bag) : Bag := filter (keeps id) bag.

  Definition eligible (active : Token -> bool) (bag : Bag) : Bag :=
    filter (fun entry => active (token entry)) bag.
  Definition at_key (key : Key) (entry : Entry) : bool :=
    if key_eq (position entry) key then true else false.
  Definition candidates active key bag := filter (at_key key) (eligible active bag).

  (** The list represents a multiset, including repeated equal metadata. *)
  Definition catalog active bag := map metadata (eligible active bag).

  Definition peak (entries : Bag) := list_max (map priority entries).
  Definition top (entries : Bag) :=
    filter (fun entry => Nat.eqb (priority entry) (peak entries)) entries.

  Inductive Selection := Absent | Selected (entry : Entry) | Conflict.
  Definition classify (entries : Bag) : Selection :=
    match entries with [] => Absent | [entry] => Selected entry | _ => Conflict end.
  Definition select active key bag := classify (top (candidates active key bag)).

  Theorem candidate_and_catalog_share_eligibility active bag entry :
    In entry (candidates active (position entry) bag) <->
    In entry bag /\ active (token entry) = true.
  Proof.
    unfold candidates, eligible. rewrite !filter_In. unfold at_key.
    destruct (key_eq (position entry) (position entry)); [tauto | contradiction].
  Qed.

  Theorem catalog_metadata_is_exact active bag value :
    In value (catalog active bag) <->
    exists entry, In entry bag /\ active (token entry) = true /\ metadata entry = value.
  Proof.
    unfold catalog, eligible. rewrite in_map_iff.
    split.
    - intros (entry & Value & Live). apply filter_In in Live as [InBag Active].
      now exists entry.
    - intros (entry & InBag & Active & Value). exists entry; split; [exact Value|].
      now apply filter_In.
  Qed.

  Theorem selected_callback_is_catalog_candidate active key bag entry :
    select active key bag = Selected entry ->
    In entry bag /\ active (token entry) = true /\ position entry = key /\
    In (metadata entry) (catalog active bag).
  Proof.
    unfold select. destruct (top (candidates active key bag)) as [|best [|second rest]] eqn:Winners;
      cbn [classify]; try discriminate.
    intros [= <-].
    assert (InTop : In best (top (candidates active key bag))) by (rewrite Winners; now left).
    unfold top in InTop. apply filter_In in InTop as [Candidate _].
    unfold candidates in Candidate. apply filter_In in Candidate as [Eligible AtKey].
    unfold eligible in Eligible. apply filter_In in Eligible as [InBag Active].
    unfold at_key in AtKey. destruct (key_eq (position best) key) as [KeyMatches | Different];
      [|discriminate].
    repeat split; try assumption. apply catalog_metadata_is_exact.
    now exists best.
  Qed.

  Lemma keeps_exact id entry : keeps id entry = true <-> token entry <> id.
  Proof. unfold keeps. destruct (token_eq _ _); split; congruence. Qed.

  Lemma fresh_add_owned entry bag :
    ~ In (token entry) (map token bag) -> Owned bag -> Owned (add entry bag).
  Proof. unfold Owned, add. now constructor. Qed.

  Theorem withdraw_has_only_other_tokens id bag entry :
    In entry (withdraw id bag) <-> In entry bag /\ token entry <> id.
  Proof. unfold withdraw. now rewrite filter_In, keeps_exact. Qed.

  Lemma no_token_identity id bag :
    ~ In id (map token bag) -> withdraw id bag = bag.
  Proof.
    induction bag as [|entry rest IH]; cbn [map withdraw filter]; [reflexivity|].
    intro Absent. assert (Other : keeps id entry = true).
    { apply keeps_exact. intro Same. apply Absent. now left. }
    rewrite Other. f_equal. apply IH. intro Present. apply Absent. now right.
  Qed.

  Lemma withdraw_preserves_ownership id bag : Owned bag -> Owned (withdraw id bag).
  Proof.
    unfold Owned, withdraw, keeps.
    rewrite <- (filter_map_swap (fun candidate => if token_eq candidate id then false else true) token).
    apply NoDup_filter.
  Qed.

  Theorem withdraw_removes_exactly_one_entry bag entry :
    Owned bag -> In entry bag ->
    exists prefix suffix, bag = prefix ++ entry :: suffix /\
      withdraw (token entry) bag = prefix ++ suffix.
  Proof.
    unfold Owned. intros Unique Present.
    destruct (in_split entry bag Present) as (prefix & suffix & ->).
    exists prefix, suffix. split; [reflexivity|].
    rewrite map_app in Unique. cbn [map] in Unique.
    pose proof (NoDup_remove_2 _ _ _ Unique) as Other.
    rewrite <- map_app in Other.
    unfold withdraw at 1. rewrite filter_app. cbn [filter].
    assert (Removed : keeps (token entry) entry = false).
    { unfold keeps. destruct (token_eq (token entry) (token entry)); [reflexivity|contradiction]. }
    rewrite Removed.
    change (withdraw (token entry) prefix ++ withdraw (token entry) suffix = prefix ++ suffix).
    rewrite map_app in Other. rewrite !no_token_identity; [reflexivity|..];
      intro PresentElsewhere; apply Other, in_or_app; auto.
  Qed.

  Theorem withdraw_commutes_with_observers active key id bag :
    eligible active (withdraw id bag) = withdraw id (eligible active bag) /\
    candidates active key (withdraw id bag) = withdraw id (candidates active key bag).
  Proof.
    split.
    - unfold eligible, withdraw. apply EventBus.filter_comm.
    - unfold candidates, eligible, withdraw.
      rewrite (EventBus.filter_comm (fun entry => active (token entry)) (keeps id)).
      apply EventBus.filter_comm.
  Qed.

  Theorem withdraw_visible_removes_one_metadata_occurrence active bag entry :
    Owned bag -> In entry bag -> active (token entry) = true ->
    Permutation (catalog active bag) (metadata entry :: catalog active (withdraw (token entry) bag)).
  Proof.
    intros Unique Present Active.
    destruct (withdraw_removes_exactly_one_entry bag entry Unique Present)
      as (prefix & suffix & Whole & Removed).
    rewrite Removed, Whole. unfold catalog, eligible. rewrite !filter_app, !map_app.
    cbn [filter]. rewrite Active. cbn [map].
    symmetry. apply Permutation_middle.
  Qed.

  Theorem withdraw_hidden_preserves_metadata active bag entry :
    Owned bag -> In entry bag -> active (token entry) = false ->
    catalog active (withdraw (token entry) bag) = catalog active bag.
  Proof.
    intros Unique Present Inactive.
    destruct (withdraw_removes_exactly_one_entry bag entry Unique Present)
      as (prefix & suffix & Whole & Removed).
    rewrite Removed, Whole. unfold catalog, eligible. rewrite !filter_app.
    cbn [filter]. now rewrite Inactive.
  Qed.

  Corollary withdraw_visible_decrements_exact_count
      (metadata_eq : forall x y : Metadata, {x = y} + {x <> y}) active bag entry :
    Owned bag -> In entry bag -> active (token entry) = true ->
    count_occ metadata_eq (catalog active bag) (metadata entry) =
    S (count_occ metadata_eq (catalog active (withdraw (token entry) bag)) (metadata entry)).
  Proof.
    intros Unique Present Active.
    pose proof (withdraw_visible_removes_one_metadata_occurrence active bag entry Unique Present Active) as Removed.
    apply (proj1 (Permutation_count_occ metadata_eq _ _)) with (x := metadata entry) in Removed.
    rewrite Removed. cbn [count_occ].
    destruct (metadata_eq (metadata entry) (metadata entry)); [reflexivity|contradiction].
  Qed.

  Lemma token_identifies_entry bag first second :
    Owned bag -> In first bag -> In second bag -> token first = token second -> first = second.
  Proof.
    unfold Owned. induction bag as [|head tail IH]; [contradiction|].
    intros Unique [<-|First] [<-|Second] TokenEq; [reflexivity| | |].
    all: inversion Unique as [|? ? Fresh Rest].
    - exfalso. apply Fresh. rewrite TokenEq. now apply in_map.
    - exfalso. apply Fresh. rewrite <- TokenEq. now apply in_map.
    - now apply IH.
  Qed.

  Theorem withdraw_preserves_other_key_selection active key bag entry :
    Owned bag -> In entry bag -> position entry <> key ->
    select active key (withdraw (token entry) bag) = select active key bag.
  Proof.
    intros Unique Present Other.
    unfold select. rewrite (proj2 (withdraw_commutes_with_observers active key (token entry) bag)).
    rewrite no_token_identity; [reflexivity|].
    intros Found. apply in_map_iff in Found as (other & SameToken & Candidate).
    apply filter_In in Candidate as [Eligible AtKey]. unfold at_key in AtKey.
    destruct (key_eq (position other) key) as [AtKey'|Different]; [|discriminate].
    apply filter_In in Eligible as [InBag _].
    rewrite (token_identifies_entry bag other entry Unique InBag Present SameToken) in AtKey'.
    contradiction.
  Qed.

  Lemma filter_permutation {X} (keep : X -> bool) xs ys :
    Permutation xs ys -> Permutation (filter keep xs) (filter keep ys).
  Proof.
    intro Order. induction Order as [|x xs ys Order IH|x y xs|xs ys zs Order IH More IH'].
    - reflexivity.
    - cbn [filter]. destruct (keep x); [now constructor|exact IH].
    - cbn [filter]. destruct (keep x), (keep y); [apply perm_swap|..]; reflexivity.
    - now transitivity (filter keep ys).
  Qed.

  Lemma peak_permutation left right :
    Permutation left right -> peak left = peak right.
  Proof.
    unfold peak. intro Order.
    induction Order as [|x xs ys Order IH|x y xs|xs ys zs Order IH More IH']; cbn [map list_max].
    - reflexivity.
    - change (Nat.max (priority x) (list_max (map priority xs)) =
        Nat.max (priority x) (list_max (map priority ys))). now rewrite IH.
    - change (Nat.max (priority y) (Nat.max (priority x) (list_max (map priority xs))) =
        Nat.max (priority x) (Nat.max (priority y) (list_max (map priority xs)))).
      rewrite !Nat.max_assoc, (Nat.max_comm (priority x) (priority y)). reflexivity.
    - congruence.
  Qed.

  Lemma classify_permutation left right :
    Permutation left right -> classify left = classify right.
  Proof.
    intro Order. destruct left as [|x [|x' xs]], right as [|y [|y' ys]];
      cbn [classify]; try reflexivity; try (apply Permutation_length in Order; cbn in Order; lia).
    pose proof (Permutation_in x Order (or_introl eq_refl)) as Same. cbn in Same. intuition congruence.
  Qed.

  Theorem selection_and_catalog_ignore_order active key left right :
    Permutation left right ->
    select active key left = select active key right /\
    Permutation (catalog active left) (catalog active right).
  Proof.
    intro Order. split.
    - unfold select.
      assert (Candidates : Permutation (candidates active key left) (candidates active key right)).
      { unfold candidates, eligible. now apply filter_permutation, filter_permutation. }
      apply classify_permutation. unfold top. rewrite (peak_permutation _ _ Candidates).
      now apply filter_permutation.
    - unfold catalog, eligible. now apply Permutation_map, filter_permutation.
  Qed.
End Members.
End CatalogedCallback.


Print Assumptions CatalogedCallback.candidate_and_catalog_share_eligibility.
Print Assumptions CatalogedCallback.catalog_metadata_is_exact.
Print Assumptions CatalogedCallback.selected_callback_is_catalog_candidate.
Print Assumptions CatalogedCallback.withdraw_removes_exactly_one_entry.
Print Assumptions CatalogedCallback.withdraw_commutes_with_observers.
Print Assumptions CatalogedCallback.withdraw_hidden_preserves_metadata.
Print Assumptions CatalogedCallback.withdraw_visible_decrements_exact_count.
Print Assumptions CatalogedCallback.withdraw_preserves_other_key_selection.
Print Assumptions CatalogedCallback.selection_and_catalog_ignore_order.
