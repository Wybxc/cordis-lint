(** Use the upstream live-read counterexample and frozen algebra to check the
    downstream startup boundary. A fixed external world is a program input;
    changing the published provider supplies a new frozen input. *)
From Stdlib Require Import List PeanoNat.
From Cordis Require Import Service Calculus Progress Recovery
  Services.Contrib Services.FrozenContrib Examples.LiveReadSchedules.
From CordisErr Require Import Async.
Import ListNotations.

Module W := LiveReadSchedules.

Module FixedWorldWitness.
Definition ext := @Async.EExt nat W.live_service nat nat nat 0 (fun result =>
  @Async.EProvide nat W.live_service nat nat nat 1 (W.stored result)
    (@Async.EDone nat W.live_service nat nat nat)).
Definition old_world (_ : nat) := Some 0.
Definition new_world (_ : nat) := Some 7.
Example fixed_world_is_part_of_program_inputs :
  @Async.unfold nat W.live_service nat nat nat old_world ext =
    PProvide (Σ:=W.live_service) 1 (W.stored 0) PDone /\
  @Async.unfold nat W.live_service nat nat nat new_world ext =
    PProvide (Σ:=W.live_service) 1 (W.stored 7) PDone.
Proof. split; reflexivity. Qed.
End FixedWorldWitness.

(** Both schedules agree within one provider generation. A handover changes
    the captured PID and the frozen answer for the subsequent starts. *)
Module SealedReadWitness.
Definition sealed_sigma : Service :=
  FrozenContrib (nat * nat) (Entry nat nat nat)
    (entry_eq_dec nat nat nat Nat.eq_dec Nat.eq_dec Nat.eq_dec).
Definition initializer version answer : St sealed_sigma := ((version, answer), []).
Definition provider version answer : @Component nat sealed_sigma nat :=
  mkComponent [] [0] (PProvide 0 (initializer version answer) PDone) [].
Definition sealed_table (component : nat) : @Component nat sealed_sigma nat :=
  match component with
  | 0 => provider 1 11
  | 1 => mkComponent [0] []
      (POp (Σ:=sealed_sigma) 0 (FrozenPut _ W.contribution) (fun _ => PDone)) []
  | 2 => mkComponent [0] [1] (POp (Σ:=sealed_sigma) 0 (FrozenRead _) (fun observed =>
      PProvide 1 (initializer 0 (match observed with Some (_, data) => data | None => 0 end)) PDone)) []
  | _ => provider 2 33
  end.

Definition handover (word : list (@Label nat)) := word ++
  [ODispose 0; LLeave 0; LLeave 2; LLeave 3;
   LUndo 2; LUnloaded 2; LUndo 3; LUndo 3; LUnloaded 3; LUndo 0; LUnloaded 0; LRemove 0;
   OInsert 3; LBegin 7; LStep 7; LStep 7; LBegin 2; LBegin 3].
Definition handover_early := handover W.read_first ++ [LStep 3; LStep 3; LStep 3; LStep 2; LStep 2].
Definition handover_late := handover W.write_first ++ [LStep 2; LStep 2; LStep 3; LStep 3; LStep 3].

Definition sealed_summary (word : list (@Label nat)) := option_map (fun (s : @State nat sealed_sigma nat) =>
  (enabled Nat.eq_dec sealed_sigma sealed_table s,
   option_map (fun b => (pid sealed_sigma b, bst sealed_sigma b)) (binds sealed_sigma s 0),
   option_map (fun f => view_of sealed_sigma (life sealed_sigma f)) (fibers sealed_sigma s 3),
   option_map (bst sealed_sigma) (binds sealed_sigma s 1)))
  (run_labels Nat.eq_dec sealed_sigma sealed_table (@init nat sealed_sigma nat) word).

Theorem same_published_version_commutes_and_new_provider_changes_future_result :
  sealed_summary W.read_first = Some (false, Some (1, ((1, 11), [W.contribution])), Some [(0,1)], Some (initializer 0 11)) /\
  sealed_summary W.write_first = Some (false, Some (1, ((1, 11), [W.contribution])), Some [(0,1)], Some (initializer 0 11)) /\
  sealed_summary handover_early = Some (false, Some (8, ((2, 33), [W.contribution])), Some [(0,8)], Some (initializer 0 33)) /\
  sealed_summary handover_late = Some (false, Some (8, ((2, 33), [W.contribution])), Some [(0,8)], Some (initializer 0 33)).
Proof. repeat split; vm_compute; reflexivity. Qed.
End SealedReadWitness.
Print Assumptions SealedReadWitness.same_published_version_commutes_and_new_provider_changes_future_result.
