(** A value layer is a view of one public contribution key. Registration and
    inversion use the upstream contribution algebra. Observation forgets
    operation identity after selecting the greatest live priority. *)
From Stdlib Require Import List Bool PeanoNat Permutation.
From Cordis Require Import Service Calculus Recovery Summary Listeners
  Contrib ContribConf ContribOrder.
Import ListNotations.

Module ValueLayer.

Section Layer.
  Context (Tag Value : Type).
  Context (tag_eq : forall x y : Tag, {x = y} + {x <> y}).
  Context (value_eq : forall x y : Value, {x = y} + {x <> y}).

  Definition payload := (nat * Value)%type.
  Definition payload_eq : forall x y : payload, {x = y} + {x <> y}.
  Proof. decide equality; apply Nat.eq_dec. Defined.

  Definition unit_eq (x y : unit) : {x = y} + {x <> y}.
  Proof. now destruct x, y; left. Defined.

  Definition entry := Entry Tag unit payload.
  Definition layer_entry (tag : Tag) (priority : nat) (value : Value) : entry :=
    (tag, tt, (priority, value)).

  Local Abbreviation top := (Contrib.top Tag unit payload tag_eq unit_eq payload_eq fst).
  Local Abbreviation entry_eq := (entry_eq_dec Tag unit payload tag_eq unit_eq payload_eq).
  Local Abbreviation layers :=
    (Contrib Tag unit payload tag_eq unit_eq payload_eq (fun _ => true) fst).
  Local Abbreviation project_value := (fun e : entry => snd (eval Tag unit payload e)).

  Inductive observation :=
  | Base
  | Winner (value : Value)
  | Conflict.

  Definition value_set (entries : list entry) : list Value :=
    nodup value_eq (map project_value entries).

  Definition classify_values (values : list Value) : observation :=
    match values with
    | [] => Base
    | [value] => Winner value
    | _ => Conflict
    end.

  Definition observe (entries : list entry) : observation :=
    classify_values (value_set (top entries)).

  Definition effective (base : Value) (result : observation) : Value :=
    match result with
    | Winner value => value
    | Base | Conflict => base
    end.

  Lemma classify_values_permutation left right :
    Permutation left right -> classify_values left = classify_values right.
  Proof.
    intros Order; destruct left as [|value [|other rest]].
    - now rewrite (Permutation_nil Order).
    - now rewrite (Permutation_length_1_inv Order).
    - apply Permutation_length in Order.
      destruct right as [|first [|second tail]]; now try discriminate.
  Qed.

  Lemma value_set_permutation left right :
    Permutation left right -> Permutation (value_set left) (value_set right).
  Proof.
    intros Order.
    apply NoDup_Permutation; try apply NoDup_nodup.
    intros value; unfold value_set.
    rewrite !nodup_In.
    pose proof (Permutation_map project_value Order) as Values.
    split; intros Present.
    - exact (Permutation_in _ Values Present).
    - exact (Permutation_in _ (Permutation_sym Values) Present).
  Qed.

  Theorem observe_permutation left right :
    Permutation left right -> observe left = observe right.
  Proof.
    intros Order; apply classify_values_permutation, value_set_permutation.
    now apply top_perm.
  Qed.

  Lemma public_target_filter (reader : Tag) entries :
    filter (visible_to Tag unit payload tag_eq unit_eq (fun _ => true) reader tt)
      entries = entries.
  Proof.
    induction entries as [|[[tag []] value] rest IH]; cbn; now rewrite ?IH.
  Qed.

  (** The observations use the same parties as upstream ordered contributions.
      Their order and operation identities are irrelevant to the set of values. *)
  Theorem observe_parties (order : entry -> entry -> bool) entries (reader : Tag) :
    observe entries =
    classify_values (value_set
      (parties Tag unit payload tag_eq unit_eq payload_eq (fun _ => true)
        fst order entries reader tt)).
  Proof.
    unfold observe, parties; rewrite public_target_filter.
    apply classify_values_permutation, value_set_permutation.
    apply Permutation_sym, isort_perm.
  Qed.

  Definition payloads := map (eval Tag unit payload).

  Lemma top_value_membership value entries :
    In value (value_set (top entries)) <->
    exists p, In (p, value) (payloads entries) /\
      p = List.list_max (map fst (payloads entries)).
  Proof.
    unfold value_set, payloads, Contrib.top.
    rewrite nodup_In, in_map_iff, map_map.
    split.
    - intros [e [Equal Present]].
      apply nodup_In, filter_In in Present as [Member Peak].
      apply Nat.eqb_eq in Peak.
      destruct e as [[token []] [p v]]; cbn in *; subst v.
      exists p. split.
      + now apply in_map_iff; exists (token, tt, (p, value)).
      + exact Peak.
    - intros [p [Member Peak]].
      apply in_map_iff in Member as [e [Equal Present]].
      exists e; split.
      + now rewrite Equal.
      + apply nodup_In, filter_In; split; [exact Present|].
        apply Nat.eqb_eq. now rewrite Equal.
  Qed.

  Theorem observe_erases_tokens left right :
    Permutation (payloads left) (payloads right) -> observe left = observe right.
  Proof.
    intros Order; unfold observe.
    apply classify_values_permutation, NoDup_Permutation; try apply NoDup_nodup.
    intros value; rewrite !top_value_membership.
    rewrite (list_max_perm _ _ (Permutation_map fst Order)).
    split; intros [p [Present Peak]]; exists p; split; try assumption.
    - exact (Permutation_in _ Order Present).
    - exact (Permutation_in _ (Permutation_sym Order) Present).
  Qed.

  Definition withdraw (owned : entry) (entries : list entry) : list entry :=
    remove_first entry entry_eq owned entries.

  Theorem withdraw_exact owned entries survivors :
    Permutation entries (owned :: survivors) ->
    Permutation (withdraw owned entries) survivors /\
    observe (withdraw owned entries) = observe survivors.
  Proof.
    intros Order.
    assert (Recovered : Permutation (withdraw owned entries) survivors).
    { unfold withdraw.
      transitivity (remove_first entry entry_eq owned (owned :: survivors)).
      - now apply rf_respects.
      - now rewrite rf_head. }
    split; [exact Recovered | now apply observe_permutation].
  Qed.

  (** A runtime must identify the undo entry by its unique ownership token,
      even when priority and value coincide with another entry. *)
  Theorem withdraw_distinct_tag owner survivor priority other_priority value other_value rest :
    owner <> survivor ->
    withdraw (layer_entry owner priority value)
      (layer_entry survivor other_priority other_value :: layer_entry owner priority value :: rest) =
    layer_entry survivor other_priority other_value :: rest.
  Proof.
    intros Distinct; unfold withdraw.
    rewrite (rf_skip Tag unit payload tag_eq unit_eq payload_eq).
    - now rewrite rf_head.
    - unfold layer_entry; congruence.
  Qed.

  (** This uses the upstream shadow-run premises for reversible contributions,
      including coverage of cross-fiber meetings. The host base is held fixed. *)
  Section Shadow.
    Context {K C : Type} (key_eq : forall x y : K, {x = y} + {x <> y}).
    Context (program : C -> @Component K layers C).

    Theorem observe_shadow_recovery owner trace (state : @State K layers C) shadow :
      Covers layers program
        (contrib_rev Tag unit payload tag_eq unit_eq payload_eq (fun _ => true) fst) ->
      shadow_run key_eq layers program owner (@init K layers C) trace (fun _ => None) =
        Some (state, shadow) ->
      (match fibers layers state owner with
       | Some f => is_installed layers (life layers f) = false
       | None => True
       end) ->
      forall key, match binds layers state key, shadow key with
                  | Some live, Some effects => observe (bst layers live) = observe effects
                  | None, None => True
                  | _, _ => False
                  end.
    Proof.
      intros Covers Trace Retired key.
      pose proof
        (summary_recovery key_eq layers program _ owner trace state shadow
          (contrib_revertible Tag unit payload tag_eq unit_eq payload_eq (fun _ => true) fst)
          Covers Trace Retired key) as Recovered.
      destruct (binds layers state key), (shadow key); try exact Recovered.
      now apply observe_permutation.
    Qed.
  End Shadow.

  (** A single-writer adapter supplies a trustworthy preflight read and,
      after a write, an independent read-back. These are external observations.
      No statement below treats an unconfirmed write as a recovered host. *)
  Inductive blocked_reason := HostDrift | AdapterFailure.

  Inductive write_plan :=
  | Blocked (reason : blocked_reason)
  | Keep (value : Value)
  | Write (value : Value).

  Definition plan_write (blocked : option blocked_reason) (base last : Value)
      (observed : option Value) (next : list entry) : write_plan :=
    match blocked, observed with
    | Some reason, _ => Blocked reason
    | None, None => Blocked AdapterFailure
    | None, Some actual =>
        if value_eq actual last then
          let desired := effective base (observe next) in
          if value_eq desired last then Keep last else Write desired
        else Blocked HostDrift
    end.

  Theorem drift_refuses_write base last observed next :
    observed <> last -> plan_write None base last (Some observed) next = Blocked HostDrift.
  Proof. intros Drift; unfold plan_write; now destruct (value_eq observed last). Qed.

  Inductive adapter_result :=
  | Stop (reason : blocked_reason)
  | Applied (value : Value).

  Inductive write_confirmation :=
  | WriteError
  | ReadbackFailed
  | Readback (value : Value).

  Definition settle (plan : write_plan) (confirmation : write_confirmation) : adapter_result :=
    match plan, confirmation with
    | Blocked reason, _ => Stop reason
    | Keep value, _ => Applied value
    | Write desired, Readback actual =>
        if value_eq actual desired then Applied actual else Stop HostDrift
    | Write _, _ => Stop AdapterFailure
    end.

  Definition latch (result : adapter_result) : option blocked_reason :=
    match result with Stop reason => Some reason | Applied _ => None end.

  Theorem stopped_adapter_refuses_later_write reason base last observed next :
    plan_write (latch (Stop reason)) base last observed next = Blocked reason.
  Proof. reflexivity. Qed.

  Theorem applied_matches_observation blocked base last observed next confirmation value :
    settle (plan_write blocked base last observed next) confirmation = Applied value ->
    blocked = None /\ observed = Some last /\ value = effective base (observe next).
  Proof.
    unfold plan_write.
    destruct blocked as [reason|], observed as [actual|]; try discriminate.
    destruct (value_eq actual last) as [->|Drifted]; [|discriminate].
    destruct (value_eq (effective base (observe next)) last) as [Equal|Different]; cbn.
    - intros AppliedResult; now injection AppliedResult as <-.
    - destruct confirmation as [| |received]; try discriminate.
      destruct (value_eq received (effective base (observe next))) as [->|Mismatch];
        intros AppliedResult; inversion AppliedResult; repeat split.
  Qed.

  Theorem confirmed_withdraw_recovers base last owned entries survivors confirmation value :
    Permutation entries (owned :: survivors) ->
    settle (plan_write None base last (Some last) (withdraw owned entries)) confirmation =
      Applied value ->
    value = effective base (observe survivors).
  Proof.
    intros Order AppliedResult.
    pose proof (proj2 (withdraw_exact owned entries survivors Order)) as Recovery.
    exact (eq_trans
      (proj2 (proj2 (applied_matches_observation _ _ _ _ _ _ _ AppliedResult)))
      (f_equal (effective base) Recovery)).
  Qed.
End Layer.

(** Numeric fixtures encode distinct abstract values and ordered priorities.
    The first result field is 0 for base, 1 for a winner, or 2 for conflict. *)
Definition observe_layer_wire (base : nat) (entries : list (nat * nat * nat)) : nat * nat :=
  let effect := observe nat nat Nat.eq_dec Nat.eq_dec
    (map (fun e => layer_entry nat nat (fst (fst e)) (snd (fst e)) (snd e)) entries) in
  (match effect with Base _ => 0 | Winner _ _ => 1 | Conflict _ => 2 end,
   effective nat base effect).

End ValueLayer.
