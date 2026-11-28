(** Each topic has token-owned subscriptions. The event audience observes
    membership with multiplicity after filtering active owners. *)
From Stdlib Require Import List PeanoNat Bool Permutation.
From Cordis Require Import Service EventBus.
Import ListNotations.

Module SubscriptionBag.

Definition Listener := (nat * nat)%type.
Definition listener_eq : forall a b : Listener, {a = b} + {a <> b}.
Proof. decide equality; apply Nat.eq_dec. Defined.

Definition topic_service := EventBus Listener listener_eq.
Definition audience (active : nat -> bool) (subscriptions : ESt Listener) :=
  filter (fun hook => active (fst (snd hook))) subscriptions.

Lemma audience_permutation active before after :
  Permutation before after ->
  Permutation (audience active before) (audience active after).
Proof.
  unfold audience.
  enough (forall (test : Hook Listener -> bool) l l',
    Permutation l l' -> Permutation (filter test l) (filter test l')) by auto.
  intros test l l' Permuted.
  induction Permuted as [|entry l1 l2 _ IH|a b rest|l1 middle l2 _ IH1 _ IH2]; cbn.
  - constructor.
  - destruct (test entry); [now apply perm_skip|exact IH].
  - destruct (test a), (test b); try reflexivity; apply perm_swap.
  - transitivity (filter test middle); assumption.
Qed.

Lemma subscribe_adds_token listener token before after undo :
  @run topic_service (On Listener listener) token before = Some (after, undo, []) ->
  after = before ++ [(token, listener)] /\ undo = remove_tok Listener token.
Proof.
  intros Added.
  change (erun Listener listener_eq (On Listener listener) token before = Some (after, undo, [])) in Added.
  unfold erun in Added; destruct (mem Listener token before); try discriminate.
  injection Added; intuition.
Qed.

Theorem subscription_withdrawals_are_independent left right token_left token_right :
  token_left <> token_right ->
  RevertIndep (Σ := topic_service) (On Listener left) token_left (On Listener right) token_right.
Proof. intros Distinct; now apply reg_revert_indep. Qed.

Theorem withdrawal_preserves_other_audience_member active removed other subscriptions :
  fst other <> removed ->
  In other (audience active (remove_tok Listener removed subscriptions)) <->
  In other (audience active subscriptions).
Proof.
  intros Distinct; unfold audience, remove_tok. rewrite !filter_In.
  split.
  - intros [[Member _] Active]; auto.
  - intros [Member Active]. repeat split; try assumption.
    now apply negb_true_iff, Nat.eqb_neq.
Qed.

Theorem subscription_orders_observe_same_audience
    active before left right token_left token_right
    left_first right_first left_then_right right_then_left undo_left undo_right undo_lr undo_rl :
  @run topic_service (On Listener left) token_left before = Some (left_first, undo_left, []) ->
  @run topic_service (On Listener right) token_right left_first = Some (left_then_right, undo_lr, []) ->
  @run topic_service (On Listener right) token_right before = Some (right_first, undo_right, []) ->
  @run topic_service (On Listener left) token_left right_first = Some (right_then_left, undo_rl, []) ->
  Permutation (audience active left_then_right) (audience active right_then_left).
Proof.
  intros Left LR Right RL.
  apply subscribe_adds_token in Left as [-> _].
  apply subscribe_adds_token in LR as [-> _].
  apply subscribe_adds_token in Right as [-> _].
  apply subscribe_adds_token in RL as [-> _].
  apply audience_permutation.
  rewrite <- !app_assoc. apply Permutation_app_head, perm_swap.
Qed.

End SubscriptionBag.
