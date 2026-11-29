(** Actual native executions with two providers on one canonical lane. *)
From Stdlib Require Import List Bool PeanoNat.
From Cordis Require Import Service Calculus Ext.Intersect.
Require QualifiedIntersectExamples PendingIntersectAttachment.
Import ListNotations.

Module PendingExamples.
Module E := QualifiedIntersectExamples.QualifiedExample.
Module Q := E.Q.
Module P := PendingIntersectAttachment.PendingIntersect.

Definition State := @P.State Q.Key E.Component E.Sigma.
Definition Command := @P.Command Q.Key E.Component (list Q.Key).
Definition step := P.step Q.key_eq E.Sigma E.native_table.
Definition run := P.run Q.key_eq E.Sigma E.native_table.
Definition plain (l : @Label E.Component) : Command := P.Native (E.core l).

Definition missing {A} (value : option A) : bool :=
  match value with None => true | _ => false end.
Definition passed (value : option bool) : bool :=
  match value with Some b => b | None => false end.
Definition visible_pid (state : State) (key : Q.Key) pid :=
  match visible E.Sigma (P.native E.Sigma state) key with
  | Some found => Nat.eqb found pid
  | None => false
  end.

Definition with_attachment lane peer subject (f : State -> option bool) : bool :=
  let nominated := (lane, subject) in
  passed (P.and_then (E.native_boot (lane, peer) nominated) (fun ready =>
    P.and_then (step (P.state E.Sigma ready [] []) (P.Attach 2 0 [nominated] nominated 1 4)) f)).

Definition close_before_begin lane peer subject : bool :=
  with_attachment lane peer subject (fun attached =>
    P.and_then (run attached [plain (ODispose 1); plain (LLeave 1)]) (fun closed =>
    P.and_then (step closed (P.Cancel 5)) (fun canceled =>
    P.and_then (run canceled [P.Remove 5; plain (LUndo 1);
      plain (LUnloaded 1); plain (LRemove 1)]) (fun retired =>
      Some (missing (step closed (P.Begin 5)) &&
        missing (step closed (plain (LUndo 1))) &&
        P.has_child_edge E.Sigma canceled 5 &&
        missing (step canceled (plain (LUndo 1))) &&
        negb (P.has_child_edge E.Sigma retired 5) &&
        missing (fibers E.Sigma (P.native E.Sigma retired) 1) &&
        visible_pid retired (lane, peer) 3))))).

Definition begin_after_unrelated lane peer subject : bool :=
  with_attachment lane peer subject (fun attached =>
    P.and_then (run attached [plain (OInsert E.ReactionOwner); plain (LBegin 6);
      plain (LStep 6); P.Begin 5]) (fun begun =>
      P.and_then (P.edge_at E.Sigma begun 5) (fun row =>
        Some (P.member 5 (P.begun E.Sigma begun) &&
          P.has_capture Q.key_eq E.Sigma (P.native E.Sigma begun) row &&
          Nat.eqb (P.subject_pid row) 4 && visible_pid begun (lane, peer) 3)))).

Definition retain_after_unloaded lane peer subject : bool :=
  with_attachment lane peer subject (fun attached =>
    P.and_then (run attached [P.Begin 5; plain (LStep 5); plain (ODispose 1);
      plain (LLeave 1); P.Cancel 5; plain (LLeave 5); plain (LUnloaded 5)]) (fun unloaded =>
    P.and_then (run unloaded [P.Remove 5; plain (LUndo 1)]) (fun retired =>
      Some (P.member 5 (P.begun E.Sigma unloaded) && P.has_child_edge E.Sigma unloaded 5 &&
        missing (step unloaded (plain (LRemove 5))) &&
        missing (step unloaded (plain (LUndo 1))) &&
        negb (P.has_child_edge E.Sigma retired 5) && visible_pid retired (lane, peer) 3)))).

Example either_pending_subject_fences_until_physical_remove :
  close_before_begin 7 21 22 = true /\ close_before_begin 7 22 21 = true.
Proof. vm_compute. split; reflexivity. Qed.

Example either_pending_capture_survives_unrelated_native_work :
  begin_after_unrelated 7 21 22 = true /\ begin_after_unrelated 7 22 21 = true.
Proof. vm_compute. split; reflexivity. Qed.

Example captured_hold_survives_unloaded_child_until_remove :
  retain_after_unloaded 7 21 22 = true /\ retain_after_unloaded 7 22 21 = true.
Proof. vm_compute. split; reflexivity. Qed.

Example same_lane_substitution_cannot_mint_a_hold :
  match E.native_boot (7,21) (7,22) with
  | Some before =>
      step (P.state E.Sigma before [] []) (P.Attach 2 0 [(7,21)] (7,21) 0 4) = None /\
      step (P.state E.Sigma before [] []) (P.Attach 2 0 [(7,21)] (7,21) 1 3) = None
  | None => False
  end.
Proof. vm_compute. split; reflexivity. Qed.

Example unguarded_intersect_can_remove_unbegun_subject :
  match E.native_boot (7,21) (7,22) with
  | Some before =>
    match irun Q.key_eq E.Sigma E.native_table before
      (IReact 2 0 [(7,21)] :: map E.core [ODispose 0; LLeave 0; LUndo 0; LUnloaded 0; LRemove 0]) with
    | Some after => binds E.Sigma after (7,21) = None /\
        visible E.Sigma after (7,22) = Some 4 /\
        istep Q.key_eq E.Sigma E.native_table after (E.core (LBegin 5)) = None
    | None => False
    end
  | None => False
  end.
Proof. vm_compute. repeat split; reflexivity. Qed.

Print Assumptions either_pending_subject_fences_until_physical_remove.
Print Assumptions either_pending_capture_survives_unrelated_native_work.
Print Assumptions captured_hold_survives_unloaded_child_until_remove.
Print Assumptions same_lane_substitution_cannot_mint_a_hold.
Print Assumptions unguarded_intersect_can_remove_unbegun_subject.
End PendingExamples.
