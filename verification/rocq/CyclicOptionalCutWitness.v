(** A locally accepted tape can churn with a fixed catalog when the graph
    is not required to have a rank including optional dependencies. *)
From Stdlib Require Import List PeanoNat Bool Lia.
Require JointLifecycle ReactiveCutAutomatic ReactiveCutJoint.
Import ListNotations.

Module OptionalFeedback.
Module B := ReactiveCutAutomatic.AutomaticCutBound.
Module Rank := ReactiveCutJoint.JointCutBound.
Module Joined := JointLifecycle.ChronologicalReplay.
Module J := JointLifecycle.JointReplay.
Module D := Joined.D.
Module X := Joined.X.

Definition ordinary command := X.Lifecycle (J.Lifecycle command).
Definition catalog :=
  [X.Lifecycle (J.Declare 0 (D.declaration 1 [D.dependency 11 false true] [(10, Some 0)] []) []);
    X.Lifecycle (J.Declare 1 (D.declaration 1 [D.dependency 10 false false] [(11, Some 0)] []) []);
    ordinary (D.Root 0 0 0); ordinary (D.Root 1 1 1)].
Definition publish generation service :=
  map ordinary [D.Effect generation; D.Provide generation service false; D.EffectEnd generation true;
    D.Publish generation] ++ [X.VisibilityBegin (X.Published generation); X.VisibilityEnd].
Definition cycle base :=
  let dependent := S base in
  [ordinary (D.Begin 0 base [])] ++ publish base 10 ++
  [ordinary (D.Begin 1 dependent [(10, base)])] ++ publish dependent 11 ++
  [X.StartSweep; ordinary (D.Close base [base]); ordinary (D.Close dependent [dependent]);
    X.VisibilityBegin (X.Closed [base; dependent]); X.VisibilityEnd] ++
  map ordinary [D.Clean dependent; D.Finish dependent; D.Clean base; D.Finish base].
Fixpoint rounds count base :=
  match count with
  | 0 => []
  | S rest => cycle base ++ rounds rest (base + 2)
  end.
Definition prefix := catalog ++ rounds 2 0.
Definition accepts_cycle q := match X.run Joined.adapter Joined.initial q with
  | Some after => Some (D.used_generations (J.direct (X.base after)),
      B.actual_end_count q, D.episodes (J.direct (X.base after)))
  | None => None end.

Example two_accepted_rounds_from_one_finite_unranked_catalog :
  accepts_cycle prefix = Some ([3; 2; 1; 0], 6, []).
Proof. vm_compute. reflexivity. Qed.

Example many_accepted_rounds_without_further_root_requests :
  accepts_cycle (catalog ++ rounds 32 0) = Some (rev (seq 0 64), 96, []).
Proof. vm_compute. reflexivity. Qed.

Example a_ready_restart_is_not_a_completed_endpoint :
  D.then_check (X.run Joined.adapter Joined.initial prefix)
    (fun after => X.next Joined.adapter after (X.Lifecycle J.JointComplete)) = None.
Proof. vm_compute. reflexivity. Qed.

Example the_replayed_feedback_catalog_fails_the_fixed_rank_check :
  option_map (fun after => Rank.fixed_catalog_order (D.declarations (J.direct (X.base after))))
    (X.run Joined.adapter Joined.initial catalog) = Some None.
Proof. vm_compute. reflexivity. Qed.

Example removing_the_optional_back_edge_yields_the_expected_order :
  Rank.fixed_catalog_order [(1, D.declaration 1 [D.dependency 10 false false] [(11, Some 0)] []);
    (0, D.declaration 1 [] [(10, Some 0)] [])] = Some [0; 1].
Proof. vm_compute. reflexivity. Qed.

Definition dormant_catalog (optional_back_edge : bool) :=
  [X.Lifecycle (J.Declare 0 (D.declaration 1
      (D.dependency 99 false false :: if optional_back_edge then [D.dependency 11 false true] else [])
      [(10, Some 0)] []) []);
    X.Lifecycle (J.Declare 1 (D.declaration 1 [D.dependency 10 false false] [(11, Some 0)] []) []);
    ordinary (D.Root 0 0 0); ordinary (D.Root 1 1 1)].
Definition check_dormant optional_back_edge :=
  D.then_check (X.run Joined.adapter Joined.initial (dormant_catalog optional_back_edge))
    (fun after => X.next Joined.adapter after (X.Lifecycle J.JointComplete)).

Example the_dormant_cycle_is_locally_quiet_but_not_complete :
  option_map (fun after => JointLifecycle.Quiet.complete_base (J.direct (X.base after)))
    (X.run Joined.adapter Joined.initial (dormant_catalog true)) = Some true /\
  check_dormant true = None.
Proof. vm_compute. split; reflexivity. Qed.

Example the_ranked_dormant_catalog_is_complete : exists final, check_dormant false = Some final.
Proof. vm_compute. eexists. reflexivity. Qed.

Lemma optional_and_required_predecessors_cannot_share_a_strict_rank (rank : nat -> nat) :
  rank 1 < rank 0 -> rank 0 < rank 1 -> False.
Proof. lia. Qed.

End OptionalFeedback.
Print Assumptions OptionalFeedback.two_accepted_rounds_from_one_finite_unranked_catalog.
Print Assumptions OptionalFeedback.many_accepted_rounds_without_further_root_requests.
Print Assumptions OptionalFeedback.the_replayed_feedback_catalog_fails_the_fixed_rank_check.
Print Assumptions OptionalFeedback.the_dormant_cycle_is_locally_quiet_but_not_complete.
