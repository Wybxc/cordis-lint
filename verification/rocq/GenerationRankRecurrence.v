(** Solving the rank recurrence once the checked per-rank tallies are available. *)
From Stdlib Require Import List PeanoNat Lia.
Import ListNotations.

Module RankRecurrence.

Fixpoint prefix_total (counts : nat -> nat) levels :=
  match levels with
  | 0 => 0
  | S lower => counts lower + prefix_total counts lower
  end.

Fixpoint recurrence (input : nat -> nat) amplification levels :=
  match levels with
  | 0 => 0
  | S lower => input lower + (S amplification) * recurrence input amplification lower
  end.

Theorem per_rank_growth_is_bounded births input amplification levels :
  (forall rank, rank < levels -> births rank <= input rank + amplification * prefix_total births rank) ->
  prefix_total births levels <= recurrence input amplification levels.
Proof.
  induction levels as [|lower IH]; intros Step; [reflexivity|].
  specialize (IH ltac:(intros; apply Step; lia)).
  pose proof (Step lower ltac:(lia)) as ThisRank.
  cbn [prefix_total recurrence].
  assert (prefix_total births lower + amplification * prefix_total births lower <=
    S amplification * recurrence input amplification lower) by nia.
  lia.
Qed.

Theorem recurrence_has_uniform_exponential_bound input amplification levels :
  recurrence input amplification levels <= prefix_total input levels * (S amplification) ^ levels.
Proof.
  induction levels as [|lower IH]; [reflexivity|].
  cbn [recurrence prefix_total Nat.pow].
  assert (1 <= S amplification ^ lower) by (pose proof (Nat.pow_nonzero (S amplification) lower ltac:(lia)); lia).
  nia.
Qed.

Definition lifecycle_amplification roots max_effects max_requirements :=
  2 * roots + max_effects * S max_requirements.

Corollary bound_begins_from_rank_tallies begins roots restarts max_effects max_requirements levels :
  (forall rank, rank < levels ->
    begins rank <= roots rank + restarts rank +
      lifecycle_amplification (prefix_total roots levels) max_effects max_requirements *
        prefix_total begins rank) ->
  prefix_total begins levels <=
    prefix_total (fun rank => roots rank + restarts rank) levels *
      (S (lifecycle_amplification (prefix_total roots levels) max_effects max_requirements)) ^ levels.
Proof.
  intro Count. eapply Nat.le_trans.
  - apply per_rank_growth_is_bounded. exact Count.
  - apply recurrence_has_uniform_exponential_bound.
Qed.

Lemma filter_splits_next_rank ranks level :
  length (filter (fun r => r <? S level) ranks) =
    length (filter (fun r => r =? level) ranks) +
    length (filter (fun r => r <? level) ranks).
Proof.
  induction ranks as [|rank tail IH]; cbn [filter length]; [reflexivity|].
  destruct (rank <? S level) eqn:Through, (rank =? level) eqn:Current, (rank <? level) eqn:Lower;
    cbn [length] in *;
    repeat match goal with
    | H : (_ <? _) = true |- _ => apply Nat.ltb_lt in H
    | H : (_ <? _) = false |- _ => apply Nat.ltb_ge in H
    | H : (_ =? _) = true |- _ => apply Nat.eqb_eq in H
    | H : (_ =? _) = false |- _ => apply Nat.eqb_neq in H
    end;
    lia.
Qed.

Theorem prefix_sums_count_allocations_at_lower_ranks ranks levels :
  prefix_total (fun level => length (filter (fun r => r =? level) ranks)) levels =
    length (filter (fun r => r <? levels) ranks).
Proof.
  induction levels as [|lower IH].
  - cbn [prefix_total]. induction ranks; [reflexivity|].
    cbn [filter]. assert ((a <? 0) = false) by (apply Nat.ltb_ge; lia).
    now rewrite H, <- IHranks.
  - cbn [prefix_total]. rewrite IH. symmetry. apply filter_splits_next_rank.
Qed.

Corollary all_allocations_are_counted_by_capped_ranks ranks levels :
  Forall (fun r => r < levels) ranks ->
  prefix_total (fun level => length (filter (fun r => r =? level) ranks)) levels = length ranks.
Proof.
  intro Bound. rewrite prefix_sums_count_allocations_at_lower_ranks.
  induction Bound as [|r rest Low Holds IH]; [reflexivity|].
  cbn [filter]. apply Nat.ltb_lt in Low. rewrite Low. cbn [length]. now rewrite IH.
Qed.

End RankRecurrence.
Print Assumptions RankRecurrence.bound_begins_from_rank_tallies.
Print Assumptions RankRecurrence.all_allocations_are_counted_by_capped_ranks.
