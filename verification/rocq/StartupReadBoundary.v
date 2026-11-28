(** Same components and provider generation, two actual upstream schedules.
    A read during startup returns an immutable value, yet a live contribution
    bag makes its outcome depend on whether the writer has taken its step. *)
From Stdlib Require Import List PeanoNat Permutation.
From Cordis Require Import Service Calculus Progress Preservation Recovery Summary Contrib ContribConf.
From CordisErr Require Import Async.
Require SealedObservation.
Import ListNotations.

Module LiveReadWitness.
Definition Public := fun _ : nat => true.
Definition Sigma := Contrib nat nat nat Nat.eq_dec Nat.eq_dec Nat.eq_dec Public (fun n => n).
Definition saved (value : nat) := [(0, 0, value)].
Definition writer := (4, 0, 7).
Definition record_value (answer : Res nat nat) :=
  match answer with ROne _ value => value | _ => 0 end.
Definition program (component : nat) : @Component nat Sigma nat :=
  match component with
  | 0 => mkComponent [] [0] (PProvide (Σ:=Sigma) 0 [] PDone) []
  | 1 => mkComponent [0] [] (POp (Σ:=Sigma) 0 (Contribute writer) (fun _ => PDone)) []
  | _ => mkComponent [0] [1]
      (POp (Σ:=Sigma) 0 (Read 0 0) (fun observed =>
        PProvide (Σ:=Sigma) 1 (saved (match observed with Some answer => record_value answer | None => 0 end)) PDone)) []
  end.

Definition opening := [OInsert 0; LBegin 0; LStep 0; LStep 0;
  OInsert 1; OInsert 2; LBegin 2; LBegin 3].
Definition early := opening ++ [LStep 3; LStep 3; LStep 3; LStep 2; LStep 2].
Definition late := opening ++ [LStep 2; LStep 2; LStep 3; LStep 3; LStep 3].
Definition run_word := run_labels Nat.eq_dec Sigma program (@init nat Sigma nat).
Definition answer (s : @State nat Sigma nat) :=
  match binds Sigma s 1 with Some value => Some (bst Sigma value) | None => None end.
Definition same_provider (s : @State nat Sigma nat) :=
  match binds Sigma s 0 with
  | Some b => (pid Sigma b, bst Sigma b)
  | None => (0, [])
  end.
Definition reader_capture (s : @State nat Sigma nat) :=
  match fibers Sigma s 3 with Some f => view_of Sigma (life Sigma f) | None => [] end.

Definition summary (word : list (@Label nat)) := option_map (fun state =>
  (enabled Nat.eq_dec Sigma program state, same_provider state, reader_capture state, answer state))
  (run_word word).

Theorem immutable_results_from_live_reads_still_distinguish_schedules :
  summary early = Some (false, (1, [writer]), [(0, 1)], Some (saved 0)) /\
  summary late = Some (false, (1, [writer]), [(0, 1)], Some (saved 7)).
Proof. split; vm_compute; reflexivity. Qed.

Corollary uncovered_read_meets_a_contribution :
  ~ Covers Sigma program
    (contrib_meet nat nat nat Nat.eq_dec Nat.eq_dec Nat.eq_dec Public (fun n => n)).
Proof.
  intros Coverage.
  assert (Write : OpAt Sigma 0 (Contribute writer) (body Sigma (program 1))) by constructor.
  assert (ReadIt : OpAt Sigma 0 (Read 0 0) (body Sigma (program 2))) by constructor.
  specialize (Coverage 0 (Contribute writer) (Read 0 0)).
  apply Coverage. unfold CoPair. exists 1, 2. auto.
Qed.

Definition ext := @Async.EExt nat Sigma nat nat nat 0 (fun result =>
  @Async.EProvide nat Sigma nat nat nat 1 (saved result) (@Async.EDone nat Sigma nat nat nat)).
Definition old_world (_ : nat) := Some 0.
Definition new_world (_ : nat) := Some 7.
Example fixed_world_is_part_of_program_inputs :
  @Async.unfold nat Sigma nat nat nat old_world ext = PProvide (Σ:=Sigma) 1 (saved 0) PDone /\
  @Async.unfold nat Sigma nat nat nat new_world ext = PProvide (Σ:=Sigma) 1 (saved 7) PDone.
Proof. split; reflexivity. Qed.

End LiveReadWitness.
Print Assumptions LiveReadWitness.immutable_results_from_live_reads_still_distinguish_schedules.
Print Assumptions LiveReadWitness.uncovered_read_meets_a_contribution.

(** At a fixed version, either schedule reads the same sealed value. An actual
    provider handover changes the captured generation for future startups. *)
Module SealedReadWitness.
Module O := SealedObservation.PublishedObservation.
Module W := LiveReadWitness.

Definition sealed_sigma := O.Sealed (fun version_value : nat * nat => fun _ : unit => Some (snd version_value)).
Definition initializer version answer : St sealed_sigma := ((version, answer), []).
Definition provider version answer : @Component nat sealed_sigma nat :=
  mkComponent [] [0] (PProvide 0 (initializer version answer) PDone) [].
Definition sealed_table (component : nat) : @Component nat sealed_sigma nat :=
  match component with
  | 0 => provider 1 11
  | 1 => mkComponent [0] [] (POp (Σ:=sealed_sigma) 0 (O.Add W.writer) (fun _ => PDone)) []
  | 2 => mkComponent [0] [1] (POp (Σ:=sealed_sigma) 0 (O.ReadPublished tt) (fun observed =>
      PProvide 1 (initializer 0 (match observed with Some data => data | None => 0 end)) PDone)) []
  | _ => provider 2 33
  end.

Definition handover (word : list (@Label nat)) := word ++
  [ODispose 0; LLeave 0; LLeave 2; LLeave 3;
   LUndo 2; LUnloaded 2; LUndo 3; LUndo 3; LUnloaded 3; LUndo 0; LUnloaded 0; LRemove 0;
   OInsert 3; LBegin 7; LStep 7; LStep 7; LBegin 2; LBegin 3].
Definition handover_early := handover W.early ++ [LStep 3; LStep 3; LStep 3; LStep 2; LStep 2].
Definition handover_late := handover W.late ++ [LStep 2; LStep 2; LStep 3; LStep 3; LStep 3].

Definition sealed_summary (word : list (@Label nat)) := option_map (fun (s : @State nat sealed_sigma nat) =>
  (enabled Nat.eq_dec sealed_sigma sealed_table s,
   option_map (fun b => (pid sealed_sigma b, bst sealed_sigma b)) (binds sealed_sigma s 0),
   option_map (fun f => view_of sealed_sigma (life sealed_sigma f)) (fibers sealed_sigma s 3),
   option_map (bst sealed_sigma) (binds sealed_sigma s 1)))
  (run_labels Nat.eq_dec sealed_sigma sealed_table (@init nat sealed_sigma nat) word).

Theorem same_published_version_commutes_and_new_provider_changes_future_result :
  sealed_summary W.early = Some (false, Some (1, ((1, 11), [W.writer])), Some [(0,1)], Some (initializer 0 11)) /\
  sealed_summary W.late = Some (false, Some (1, ((1, 11), [W.writer])), Some [(0,1)], Some (initializer 0 11)) /\
  sealed_summary handover_early = Some (false, Some (8, ((2, 33), [W.writer])), Some [(0,8)], Some (initializer 0 33)) /\
  sealed_summary handover_late = Some (false, Some (8, ((2, 33), [W.writer])), Some [(0,8)], Some (initializer 0 33)).
Proof. repeat split; vm_compute; reflexivity. Qed.
End SealedReadWitness.
Print Assumptions SealedReadWitness.same_published_version_commutes_and_new_provider_changes_future_result.
