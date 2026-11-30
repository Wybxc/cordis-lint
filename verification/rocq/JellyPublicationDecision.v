(** The finite source envelope identifies a producer and the own operation
    record returned when it succeeds. Its consumer uses each operation through
    one publication lease. Source byte identities, the source judgments,
    and the mapping of an authored member to its runtime member are premises.
    That mapping assumes the runtime snapshots the exact authored own
    descriptors of the admitted fresh operation record. Standard promise
    and prototype behavior must preserve them until snapshotting, including
    non-thenability through the prototype chain. Allocation identity alone
    does not ensure the authored descriptors were retained.
    The dynamic replay independently checks the concrete publication receipt. *)
From Stdlib Require Import Bool List PeanoNat.
Require JellyHandoffDecision JointLifecycle.
Import ListNotations.

Module PublicationDecision.
Module C := JellyHandoffDecision.HandoffDecision.C.
Module H := JellyHandoffDecision.HandoffDecision.
Module P := JointLifecycle.PublicationReplay.

Record Member := member {
  publication_site : nat;
  producer_site : nat;
  record_site : nat;
  member_slot : H.SlotObservation;
  runtime_member : nat
}.

Record Envelope := envelope {
  source_supported : bool;
  publication : nat;
  producer : nat;
  operation_record : nat;
  derive_slot : H.SlotObservation;
  open_slot : H.SlotObservation;
  members : list Member
}.

Definition slot_covers row :=
  match H.expected row with
  | Some (site, target) =>
      H.authenticated row && H.exact_facts (H.observed row) site target
  | None => false
  end.

Lemma slot_covers_exact row :
  slot_covers row = true ->
  H.authenticated row = true /\
  exists site target,
    H.expected row = Some (site, target) /\
    In (C.fact site (C.Known target)) (H.observed row) /\
    ~ In (C.fact site C.Open) (H.observed row) /\
    (forall kept, In (C.fact site (C.Known kept)) (H.observed row) -> kept = target).
Proof.
  unfold slot_covers. destruct (H.expected row) as [[site target]|] eqn:Expect; [|discriminate].
  rewrite andb_true_iff, H.exact_facts_spec. intros (Bound & Exact).
  split; [assumption|]. exists site, target. intuition.
Qed.

Definition member_covers source row :=
  (publication_site row =? publication source) &&
  (producer_site row =? producer source) &&
  (record_site row =? operation_record source) &&
  slot_covers (member_slot row).

Definition nonempty {A} (values : list A) :=
  match values with [] => false | _ :: _ => true end.

Definition verified engine_complete source :=
  engine_complete && source_supported source &&
  slot_covers (derive_slot source) && slot_covers (open_slot source) &&
  nonempty (members source) && forallb (member_covers source) (members source).

Theorem verified_requires_exact_source_member engine_complete source row :
  verified engine_complete source = true ->
  In row (members source) ->
  engine_complete = true /\ source_supported source = true /\
  slot_covers (derive_slot source) = true /\ slot_covers (open_slot source) = true /\
  publication_site row = publication source /\
  producer_site row = producer source /\ record_site row = operation_record source /\
  slot_covers (member_slot row) = true.
Proof.
  unfold verified. rewrite !andb_true_iff.
  intros (Normalized & Covered) Listed.
  rewrite forallb_forall in Covered. specialize (Covered row Listed).
  unfold member_covers in Covered. rewrite !andb_true_iff, !Nat.eqb_eq in Covered.
  intuition.
Qed.

Theorem verified_member_and_accepted_receipt_use_exact_pinned_publication
    engine_complete source row s scope work watch draft id lane provider after :
  verified engine_complete source = true ->
  In row (members source) ->
  P.next s (P.StartPublicationMember scope work watch draft id lane provider (runtime_member row)) =
    Some after ->
  slot_covers (member_slot row) = true /\
  exists lease schema,
    P.D.get (P.scopes s) scope = Some lease /\
    watch = P.watch_id lease /\ draft = P.draft_id lease /\ id = P.lease_id lease /\
    lane = P.lease_lane lease /\ provider = P.lease_provider lease /\
    P.D.get (P.schemas s) watch = Some schema /\ In (runtime_member row) (P.output_members schema) /\
    P.live_lease (P.timeline s) scope lease = true /\
    P.physical (P.timeline s) (P.member_command scope work lease (runtime_member row)) =
      Some (P.timeline after) /\
    P.scopes after = P.scopes s.
Proof.
  intros Checked Listed Accepted. split.
  - now apply verified_requires_exact_source_member with (row := row) in Checked as
      (_ & _ & _ & _ & _ & _ & _ & Exact).
  - now apply P.accepted_member_uses_only_exact_pinned_publication in Accepted.
Qed.

Corollary another_draft_cannot_reuse_a_verified_member_receipt
    s scope work watch draft id lane provider member after lease :
  P.D.get (P.scopes s) scope = Some lease ->
  draft <> P.draft_id lease ->
  P.next s (P.StartPublicationMember scope work watch draft id lane provider member) <> Some after.
Proof.
  intros Held Other Accepted.
  apply P.accepted_member_uses_only_exact_pinned_publication in Accepted as
    (actual & _ & Scope & _ & Draft & _).
  rewrite Held in Scope. injection Scope as <-. contradiction.
Qed.

Module Examples.
  Definition exact site target :=
    H.slot_observation (Some (site, target)) true [C.fact site (C.Known target)].
  Definition authored :=
    envelope true 20 21 22 (exact 0 10) (exact 1 11)
      [member 20 21 22 (exact 2 12) 0; member 20 21 22 (exact 3 13) 1;
       member 20 21 22 (exact 4 12) 0].

  Example checked_member_list_is_not_a_set_of_targets :
    verified true authored = true /\
    verified true
      (envelope true 20 21 22 (exact 0 10) (exact 1 11)
        [member 20 21 22 (exact 2 12) 0; member 20 21 22 (exact 3 13) 1;
         member 20 21 22 (H.slot_observation (Some (4, 12)) true []) 0]) = false.
  Proof. repeat split; reflexivity. Qed.

  Example identical_code_target_on_a_different_record_does_not_certify :
    verified true
      (envelope true 20 21 22 (exact 0 10) (exact 1 11) [member 20 21 99 (exact 2 12) 0]) =
    false.
  Proof. reflexivity. Qed.
End Examples.
End PublicationDecision.

Print Assumptions PublicationDecision.slot_covers_exact.
Print Assumptions PublicationDecision.verified_requires_exact_source_member.
Print Assumptions PublicationDecision.verified_member_and_accepted_receipt_use_exact_pinned_publication.
Print Assumptions PublicationDecision.another_draft_cannot_reuse_a_verified_member_receipt.
