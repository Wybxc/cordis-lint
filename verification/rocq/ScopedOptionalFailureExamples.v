(** Computed witnesses from actual reachable required projections.
    The direct invocation checker separately accounts for optional provider holds. *)
From Stdlib Require Import List PeanoNat.
From Cordis Require Import Service Calculus.
From CordisKeys Require Import Scoped.
Require Extract ScopedOptionalLabels ScopedOptionalFailureLabels.
Import ListNotations.

Module OptionalFailureExamples.
Module F := ScopedOptionalFailureLabels.OptionalFailure.
Module O := ScopedOptionalLabels.ScopedOptional.
Local Abbreviation sigma := Extract.contrib_service.
Local Abbreviation Key := (@Scoped.Key nat).
Local Abbreviation Component := (@Scoped.XC nat nat).
Local Abbreviation Shadow := (@State Key sigma Component).

Definition table (c : nat) : @Scoped.XComponent nat sigma nat :=
  match c with
  | 0 => Scoped.mkX sigma [] [] [0] (fun _ => 0)
      (PProvide (Σ := sigma) 0 (Extract.initial_entries []) PDone) [] 0
  | 1 => Scoped.mkX sigma [] [] [1] (fun _ => 1)
      (PProvide (Σ := sigma) 1 (Extract.initial_entries []) PDone) [] 1
  | 2 => Scoped.mkX sigma [] [] [1] (fun _ => 2)
      (PProvide (Σ := sigma) 1 (Extract.initial_entries []) PDone) [] 2
  | _ => Scoped.mkX sigma [Scoped.Global 0] [] [] (fun _ => 0) PFail [] 3
  end.
Definition step := Scoped.kstep Nat.eq_dec sigma table.
Definition run := Scoped.krun Nat.eq_dec sigma table.

Definition pending : option Shadow := run (@init Key sigma Component)
  [OInsert 0; LBegin 0; LStep 0; LStep 0;
   OInsert 1; LBegin 2; LStep 2; LStep 2;
   OInsert 3; LBegin 4].
Definition promote s := run s [OInsert 2; LBegin 5; LStep 5; LStep 5].
Definition replace_in_same_scope s := run s
  [ODispose 2; LLeave 2; LUndo 2; LUnloaded 2; LRemove 2;
   OInsert 1; LBegin 5; LStep 5; LStep 5].

Definition required : @View Key := [(([Scoped.Rt 0], 0), 1)].
Definition old_key : Key := ([Scoped.Rt 1], 1).
Definition new_key : Key := ([Scoped.Rt 2], 1).
Definition historical := required ++ [(old_key, 3)].
Definition optional_claim (s : Shadow) : Key * option nat :=
  let key := (match Scoped.select Nat.eq_dec sigma table s 1 with Some selected => selected | None => [] end, 1) in
  (key, visible sigma s key).
Definition saved (full : @View Key) n := if Nat.eqb n 4 then Some full else None.
Definition retry (s : Shadow) full :=
  match F.scoped_full_failure_clear sigma Nat.eq_dec table s (saved full) 4 required [optional_claim s] with
  | Some reset =>
      match step reset (LBegin 4) with
      | Some _ => O.observe_optional_begin sigma Nat.eq_dec reset 4 required [optional_claim reset]
      | None => None
      end
  | None => None
  end.

Definition after_failure : option (Shadow * @View Key) :=
  match pending with
  | Some s =>
      if F.observe_optional_pfail sigma Nat.eq_dec s 4 required [optional_claim s] historical then
        match step s (LStep 4) with
        | Some failed =>
            match F.observe_optional_failed_unloaded sigma Nat.eq_dec failed (fun _ => None) 4 historical,
              step failed (LUnloaded 4) with
            | Some exact_view, Some idle => Some (idle, exact_view)
            | _, _ => None
            end
        | None => None
        end
      else None
  | None => None
  end.

Definition witness choose :=
  match after_failure with
  | Some (a, old_full) =>
      match choose a with
      | Some b => Some (old_full, retry a old_full, retry b old_full, visible sigma b old_key,
          visible sigma b (fst (hd (old_key, 0) required)))
      | None => None
      end
  | None => None
  end.

Example priority_replacement_clears_same_required_view_with_old_winner_still_active :
  witness promote = Some (historical, None, Some (required ++ [(new_key, 6)]), Some 3, Some 1).
Proof. vm_compute. reflexivity. Qed.

Example same_scope_pid_replacement_clears_same_required_view :
  witness replace_in_same_scope = Some (historical, None, Some (required ++ [(old_key, 6)]), Some 6, Some 1).
Proof. vm_compute. reflexivity. Qed.

Definition remove_winner s := run s [ODispose 2; LLeave 2; LUndo 2; LUnloaded 2; LRemove 2].
Definition obsolete_cases :=
  match pending with
  | Some original =>
      match promote original, replace_in_same_scope original, remove_winner original with
      | Some higher, Some replaced, Some absent =>
          let optional_diverts (s : Shadow) :=
            F.observe_optional_obsolete_pfail sigma Nat.eq_dec s 4 required [optional_claim s] historical in
          let raw_diverts (s : Shadow) :=
            match step s (LDivert 4) with Some _ => true | None => false end in
          Some (optional_diverts original,
            (optional_diverts higher, raw_diverts higher),
            (optional_diverts replaced, raw_diverts replaced),
            (optional_diverts absent, raw_diverts absent),
            F.observe_optional_obsolete_pfail sigma Nat.eq_dec higher 4 required [(new_key, Some 999)] historical,
            F.observe_optional_obsolete_pfail sigma Nat.eq_dec higher 4 required [optional_claim higher] [(old_key, 3)])
      | _, _, _ => None
      end
  | None => None
  end.

Example actual_optional_diverts_only_on_checked_changed_capture :
  obsolete_cases = Some (false, (true, false), (true, false), (true, false), false, false).
Proof. vm_compute. reflexivity. Qed.
End OptionalFailureExamples.
