(** Concrete malformed and valid words against the actual joint Realm kernel. *)
From Stdlib Require Import List PeanoNat.
Require JointLifecycle.
Import ListNotations.

Module RealmReplayWitness.
Module J := JointLifecycle.JointReplay.
Module D := J.D.
Module R := J.R.

Fixpoint run before (word : list J.Command) :=
  match word with
  | [] => Some before
  | command :: rest => D.then_check (J.next before command) (fun after => run after rest)
  end.

Definition present_top s lane := D.export_route (J.direct s) lane.
Definition accepts s command := fst (J.replay_one s command).
Definition stable_default := D.declaration 1 [D.dependency 11 false true] [(10, Some 1)] [].
Definition prospective_back_edge := D.declaration 1 [D.dependency 10 false false] [(11, Some 1)] [].
Definition active_then_prospective :=
  [J.RealmDeclare 0 []; J.LaneDeclare 10 0 42; J.LaneDeclare 11 0 43;
   J.RealmPlacement 0 0 0; J.Declare 0 stable_default [];
   J.RealmAdmit [0]; J.RealmRoot 0 0 0 0; J.Lifecycle (D.Begin 0 0 []);
   J.Lifecycle (D.Effect 0); J.Lifecycle (D.Provide 0 10 false); J.Lifecycle (D.EffectEnd 0 true);
   J.Lifecycle (D.Publish 0);
   J.RealmPlacement 1 0 1; J.Declare 1 prospective_back_edge []].

Definition cycle_verdict := option_map (fun before =>
  let '(accepted, after) := J.replay_one before (J.RealmAdmit [1]) in
  (accepted, R.roots (J.realm_book after), present_top after 10,
    accepts after (J.RealmRoot 1 1 1 0))) (run J.initial active_then_prospective).

Theorem prospective_optional_back_edge_is_rejected_atomically_by_joint_replay :
  cycle_verdict = Some (false, [0], (D.RouteValue, Some 0), false).
Proof. vm_compute; reflexivity. Qed.

Definition independent_metadata :=
  [J.RealmDeclare 0 []; J.LaneDeclare 10 0 42; J.Projection 0 10 [] [0];
   J.RealmDeclare 1 []; J.LaneDeclare 11 1 42; J.Projection 1 11 [] [0]].
Definition wrong_import := J.RealmDeclare 2 [R.make_import 42 0 (Some [Some 1])].
Definition right_import := J.RealmDeclare 2 [R.make_import 42 0 (Some [Some 0])].
Definition import_verdict := option_map (fun before =>
  (accepts before wrong_import,
   option_map (fun checked => (
      accepts checked (J.RealmRoute 2 0 10 D.Selection D.RouteAbsent None (Some (0, 0))),
      accepts checked (J.RealmRoute 2 0 11 D.Selection D.RouteAbsent None (Some (1, 0))),
      accepts checked (J.RealmRoute 2 0 10 D.Selection D.RouteAbsent None None)))
   (J.next before right_import))) (run J.initial independent_metadata).

Theorem same_protocol_projection_from_wrong_lane_or_bare_authority_is_rejected :
  import_verdict = Some (false, Some (true, false, false)).
Proof. vm_compute; reflexivity. Qed.

End RealmReplayWitness.
Print Assumptions RealmReplayWitness.prospective_optional_back_edge_is_rejected_atomically_by_joint_replay.
Print Assumptions RealmReplayWitness.same_protocol_projection_from_wrong_lane_or_bare_authority_is_rejected.
