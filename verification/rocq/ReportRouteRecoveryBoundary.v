(** The controlled context-guard experiment uses an owned marker provision
    and one route contribution on a distinct captured service. The finite
    words below record those actual effects. They abstract payloads and do
    not model WeakSet, context identity, or JavaScript execution. *)
From Stdlib Require Import List PeanoNat.
From Cordis Require Import Calculus Confluence Recovery.
Require Import Extract EffectElaboration.
Import ListNotations.

Module ReportRecovery.
Definition web : nat := 0.
Definition running : nat := 1.
Definition settings_route : Put := (false, (0, (0, 0))).
Definition with_route := [RecordProvide running []; RecordContribute web settings_route].
Definition omits_route := [RecordProvide running []].

(** Both completed words respect the same effect bound and total declaration.
    A fixed Core body cannot account for both exact operation sets. *)
Theorem guarded_registration_is_outside_the_fixed_program_premise :
  certify_effects 2 [web] [running] with_route = true /\
  certify_effects 2 [web] [running] omits_route = true /\
  AllDoneProv reference_service running (compile_effects with_route) /\
  AllDoneProv reference_service running (compile_effects omits_route) /\
  ~ exists program,
    compile_checked_effects 2 [web] [running] with_route = Some program /\
    compile_checked_effects 2 [web] [running] omits_route = Some program.
Proof.
  repeat split; try reflexivity; try constructor.
  intros (program & First & Retry).
  assert (Registered : In (RecordContribute web settings_route) with_route) by (right; now left).
  destruct (compile_checked_effects_sound _ _ _ _ _ First) as (_ & _ & _ & Before & _).
  destruct (compile_checked_effects_sound _ _ _ _ _ Retry) as (_ & _ & _ & After & _).
  apply Before in Registered. apply After in Registered.
  cbn [omits_route In] in Registered. intuition discriminate.
Qed.

(** The managed side of the exact C2 integration uses these two Core rows
    with interned names, plus an external HTTP handler selected by the route
    value. The labels are those recorded by the managed runtime. *)
Definition managed_table component :=
  match component with
  | 0 => rcomponent [] [web] [] (rprovide web [] rdone)
  | 1 => rcomponent [web] [] [] (compile_effects [RecordContribute web settings_route])
  | _ => rcomponent [] [] [] rdone
  end.

Definition first_install : list RLabel :=
  [OInsert 0; OInsert 1; LBegin 0; LStep 0; LStep 0; LBegin 1; LStep 1; LStep 1].
Definition old_route_unwind : list RLabel :=
  [ORestart 0; LLeave 1; LUndo 1].
Definition provider_replace : list RLabel :=
  [LUnloaded 1; LUndo 0; LUnloaded 0; LBegin 0; LStep 0; LStep 0].
Definition consumer_reactivate : list RLabel := [LBegin 1; LStep 1; LStep 1].
Definition consumer_dispose : list RLabel := [ODispose 1; LLeave 1; LUndo 1; LUnloaded 1; LRemove 1].

Definition managed_run := run_labels Nat.eq_dec reference_service managed_table rinit.

Definition route_journal (s : RState) :=
  match fibers reference_service s 1 with
  | Some f =>
      match life reference_service f with
      | Active _ [UOp _ k pid token _] [(resolved_key, provider)] =>
          Some (k, resolved_key, pid, provider, token)
      | _ => None
      end
  | None => None
  end.


Definition observe_route labels :=
  option_map (fun state =>
    map (fun '(_, _, _, _, entries, _) => rresolve entries 0) (rbindings [web] state))
    (managed_run labels).

Definition observe_settled_owner labels :=
  option_map (fun state => (renabled managed_table state, route_journal state)) (managed_run labels).

Theorem recorded_managed_schedule_rebuilds_the_route_at_fresh_identity :
  let unload := first_install ++ old_route_unwind in
  let retry := unload ++ provider_replace ++ consumer_reactivate in
  observe_settled_owner first_install = Some ([], Some (0, 0, 2, 2, 3)) /\
  observe_settled_owner retry = Some ([], Some (0, 0, 4, 4, 5)) /\
  observe_route first_install = Some [(0, 1, 0)] /\
  observe_route unload = Some [(0, 0, 0)] /\
  observe_route retry = Some [(0, 1, 0)] /\
  observe_route (retry ++ consumer_dispose) = Some [(0, 0, 0)].
Proof. vm_compute. repeat split; reflexivity. Qed.

End ReportRecovery.

Print Assumptions ReportRecovery.guarded_registration_is_outside_the_fixed_program_premise.
Print Assumptions ReportRecovery.recorded_managed_schedule_rebuilds_the_route_at_fresh_identity.
