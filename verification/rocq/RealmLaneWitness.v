(** Actual Direct and upstream Scoped selection under two isolated lanes or
    an explicitly shared lane. The logical protocol and priorities are equal. *)
From Stdlib Require Import List Bool PeanoNat.
From Cordis Require Import Service Calculus Contrib.
From CordisKeys Require Import Scoped.
Require DirectLifecycle RealmFlatten.
Import ListNotations.

Module R := RealmFlatten.RealmModel.
Module D := DirectLifecycle.DirectReplay.

Definition token := 99.
Definition logical (handle : nat) := if Nat.eqb handle token || Nat.eqb handle 100 then Some 42 else None.
Definition model (realm : nat) : R.Lane := (realm, 42).
Definition no_imports (r : nat) cat := R.introduce logical cat r [].
Definition isolated := D.then_check (no_imports 0 []) (no_imports 1).
Definition shared := D.then_check (no_imports 0 []) (fun source =>
  D.then_check (R.introduce logical source 1 [R.import 42 0 (Some [token])]) (fun open1 =>
  R.introduce logical open1 2 [R.import 42 1 None])).

Definition lane_eq : forall a b : R.Lane, {a = b} + {a <> b}.
Proof. decide equality; apply Nat.eq_dec. Defined.

Theorem exact_same_capability_resolves_two_owned_lanes_or_the_explicit_shared_lane :
  option_map (fun catalog => (R.resolve logical catalog 0 token, R.resolve logical catalog 1 token)) isolated =
    Some (Some (model 0), Some (model 1)) /\
  option_map (fun catalog => (R.resolve logical catalog 0 token, R.resolve logical catalog 1 token,
    R.resolve logical catalog 2 token)) shared = Some (Some (model 0), Some (model 0), Some (model 0)).
Proof. split; vm_compute; reflexivity. Qed.

Theorem no_downstream_alias_amplifies_the_imported_catalog :
  D.then_check shared (fun catalog => R.introduce logical catalog 3 [R.import 42 2 (Some [100])]) = None.
Proof. vm_compute; reflexivity. Qed.

Definition physical (lane : R.Lane) : nat := fst lane.
Definition direct_publish component root generation lane :=
  [D.Declare component (D.declaration 1 [] [(physical lane, Some 5)] []);
   D.Root root component root; D.Begin root generation [];
   D.Effect generation; D.Provide generation (physical lane) false; D.EffectEnd generation true;
   D.Publish generation].
Definition direct_runs a b := D.run_checked D.initial (direct_publish 0 0 0 a ++ direct_publish 1 1 1 b).
Definition direct_selection lane s := D.export_route s (physical lane).

Theorem direct_engine_isolates_same_priority_or_reports_tie_in_one_shared_lane :
  option_map (fun s => (direct_selection (model 0) s, direct_selection (model 1) s))
    (direct_runs (model 0) (model 1)) =
    Some ((D.RouteValue, Some 0), (D.RouteValue, Some 1)) /\
  option_map (fun s => direct_selection (model 0) s)
    (direct_runs (model 0) (model 0)) = Some (D.RouteConflict, None).
Proof. split; vm_compute; reflexivity. Qed.

Definition Sigma := Contrib nat nat nat Nat.eq_dec Nat.eq_dec Nat.eq_dec (fun _ => true) (fun x => x).
Definition scoped_table first second (c : nat) : @Scoped.XComponent R.Lane Sigma nat :=
  let lane := if Nat.eqb c 0 then first else second in
  @Scoped.mkX R.Lane Sigma nat [] [] [lane] (fun _ => 5) (PProvide (Σ:=Sigma) lane [] PDone) [] c.
Definition scoped_word := [OInsert 0; LBegin 0; LStep 0; LStep 0; OInsert 1; LBegin 2; LStep 2; LStep 2].
Definition scoped_runs a b := @Scoped.krun R.Lane lane_eq Sigma nat (scoped_table a b) (@init (@Scoped.Key R.Lane) Sigma (@Scoped.XC R.Lane nat)) scoped_word.
Definition scoped_selection first second lane s :=
  (@Scoped.select R.Lane lane_eq Sigma nat (scoped_table first second) s lane,
   @Scoped.tied R.Lane lane_eq Sigma nat (scoped_table first second) s lane).

Theorem pinned_scoped_uses_exactly_the_same_lane_partition :
  option_map (fun s => (scoped_selection (model 0) (model 1) (model 0) s,
    scoped_selection (model 0) (model 1) (model 1) s)) (scoped_runs (model 0) (model 1)) =
    Some ((Some [Scoped.Rt 0], false), (Some [Scoped.Rt 1], false)) /\
  option_map (fun s => scoped_selection (model 0) (model 0) (model 0) s) (scoped_runs (model 0) (model 0)) =
    Some (None, true).
Proof. split; vm_compute; reflexivity. Qed.

Print Assumptions exact_same_capability_resolves_two_owned_lanes_or_the_explicit_shared_lane.
Print Assumptions direct_engine_isolates_same_priority_or_reports_tie_in_one_shared_lane.
Print Assumptions pinned_scoped_uses_exactly_the_same_lane_partition.
