(** Exact outcomes in the resource calculus used by the replay oracle. *)
From Stdlib Require Import List PeanoNat Lia.
From Cordis Require Import Calculus.
From CordisErr Require Import Resource ResourceExactness.
Require Import Extract.

Theorem rroutcomes_unique
    (component : nat -> RComponent) (s : RRState) word :
  Resource.rrun_labels Nat.eq_dec reference_service component is_acquire rrinit word = Some s ->
  NoDup (rrreleased s ++ rrleaked s).
Proof.
  intro Accepted.
  exact (proj1 (ResourceExactness.ledger_reachable Nat.eq_dec reference_service component
    is_acquire word s Accepted)).
Qed.

Theorem rroutcome_exact_at_unload
    (component : nat -> RComponent) (s : RRState) word :
  Resource.rrun_labels Nat.eq_dec reference_service component is_acquire rrinit word = Some s ->
  (forall n f, fibers reference_service (rrcore s) n = Some f ->
    is_installed reference_service (life reference_service f) = false) ->
  forall t a, oplog reference_service (rrcore s) t = Some a -> is_acquire a = true ->
    let releases := count_occ Nat.eq_dec (rrreleased s) t in
    let leaks := count_occ Nat.eq_dec (rrleaked s) t in
    (releases = 1 /\ leaks = 0) \/ (releases = 0 /\ leaks = 1).
Proof.
  intros Accepted Unloaded t a Logged Tagged.
  pose proof (ResourceExactness.all_unloaded_exact Nat.eq_dec reference_service component
    is_acquire word s Accepted Unloaded t a Logged Tagged) as Exact.
  change (count_occ Nat.eq_dec (rrreleased s ++ rrleaked s) t = 1) in Exact.
  rewrite count_occ_app in Exact. cbn. lia.
Qed.

Print Assumptions rroutcomes_unique.
Print Assumptions rroutcome_exact_at_unload.
