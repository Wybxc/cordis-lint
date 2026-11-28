(** The finite selection algorithm used by the scoped TypeScript runtime.
    This proves the selector given its candidate list. The lifecycle engine
    and the process of maintaining the candidate list are outside this file. *)
From Stdlib Require Import List PeanoNat Permutation Lia.
From Cordis Require Import Service Calculus.
From CordisKeys Require Import Scoped.
Import ListNotations.

Section FiniteSelection.
  Context {A : Type}.
  Local Abbreviation Candidate := (A * nat)%type.

  Definition peak (candidates : list Candidate) : nat :=
    fold_right (fun candidate priority => Nat.max (snd candidate) priority) 0 candidates.
  Definition top_at priority (candidates : list Candidate) : list Candidate :=
    filter (fun candidate => Nat.eqb (snd candidate) priority) candidates.
  Definition top candidates := top_at (peak candidates) candidates.
  Definition summary candidates := (peak candidates, top candidates).

  (** The JS -1 sentinel and natural 0 with an empty list both keep the
      first nonnegative candidate, including a candidate at priority zero. *)
  Definition take_candidate (acc : nat * list Candidate) (candidate : Candidate) :=
    let '(priority, winners) := acc in
    match Nat.compare (snd candidate) priority with
    | Lt => acc
    | Eq => (priority, winners ++ [candidate])
    | Gt => (snd candidate, [candidate])
    end.
  Definition one_pass candidates := fold_left take_candidate candidates (0, []).

  Lemma peak_snoc candidates candidate :
    peak (candidates ++ [candidate]) = Nat.max (peak candidates) (snd candidate).
  Proof.
    induction candidates as [|first rest IH].
    - cbn [app peak fold_right]; now rewrite Nat.max_0_r, Nat.max_0_l.
    - change (Nat.max (snd first) (peak (rest ++ [candidate])) =
        Nat.max (Nat.max (snd first) (peak rest)) (snd candidate)).
      now rewrite IH, Nat.max_assoc.
  Qed.

  Lemma peak_member candidate candidates :
    In candidate candidates -> snd candidate <= peak candidates.
  Proof.
    induction candidates as [|first rest IH]; cbn [In peak fold_right]; intros H.
    - contradiction.
    - destruct H as [<-|H]; [apply Nat.le_max_l|].
      exact (Nat.le_trans _ _ _ (IH H) (Nat.le_max_r _ _)).
  Qed.

  Lemma peak_bound candidates priority :
    (forall candidate, In candidate candidates -> snd candidate <= priority) ->
    peak candidates <= priority.
  Proof.
    induction candidates as [|first rest IH]; cbn [peak fold_right]; intros H.
    - apply Nat.le_0_l.
    - apply Nat.max_lub; [apply H; now left|].
      apply IH; intros candidate Member; apply H; now right.
  Qed.

  Lemma top_above_peak candidates priority :
    peak candidates < priority -> top_at priority candidates = [].
  Proof.
    induction candidates as [|first rest IH]; intros Above; [reflexivity|].
    cbn [top_at filter].
    assert (Bound : snd first <= peak (first :: rest)) by (apply peak_member; now left).
    assert (Below : Nat.eqb (snd first) priority = false) by (apply Nat.eqb_neq; lia).
    rewrite Below; apply IH.
    exact (Nat.le_lt_trans _ _ _ (Nat.le_max_r (snd first) (peak rest)) Above).
  Qed.

  Lemma take_candidate_summary candidates candidate :
    take_candidate (summary candidates) candidate = summary (candidates ++ [candidate]).
  Proof.
    unfold take_candidate, summary, top.
    rewrite peak_snoc.
    unfold top_at; rewrite filter_app.
    destruct (Nat.compare (snd candidate) (peak candidates)) eqn:Order.
    - apply Nat.compare_eq_iff in Order; rewrite Order, Nat.max_id; cbn [filter].
      now rewrite Order, Nat.eqb_refl.
    - apply Nat.compare_lt_iff in Order.
      rewrite Nat.max_l by lia.
      cbn [filter].
      assert (Below : Nat.eqb (snd candidate) (peak candidates) = false)
        by (apply Nat.eqb_neq; lia).
      now rewrite Below, app_nil_r.
    - apply Nat.compare_gt_iff in Order.
      rewrite Nat.max_r by lia.
      cbn [filter]; rewrite Nat.eqb_refl.
      change ((snd candidate, [candidate]) =
        (snd candidate, top_at (snd candidate) candidates ++ [candidate])).
      now rewrite top_above_peak.
  Qed.

  Lemma one_pass_from suffix prefix :
    fold_left take_candidate suffix (summary prefix) = summary (prefix ++ suffix).
  Proof.
    revert prefix; induction suffix as [|head tail IH]; intros prefix; cbn [fold_left].
    - now rewrite app_nil_r.
    - rewrite take_candidate_summary, IH, <- app_assoc; reflexivity.
  Qed.

  Theorem one_pass_agrees_with_fold_filter candidates :
    one_pass candidates = summary candidates.
  Proof. exact (one_pass_from candidates []). Qed.

  Lemma peak_permutation left right :
    Permutation left right -> peak left = peak right.
  Proof.
    intros Same; apply Nat.le_antisymm; apply peak_bound; intros candidate Member;
      apply peak_member.
    - exact (Permutation_in candidate Same Member).
    - exact (Permutation_in candidate (Permutation_sym Same) Member).
  Qed.

  Lemma filter_permutation {X} (predicate : X -> bool) left right :
    Permutation left right -> Permutation (filter predicate left) (filter predicate right).
  Proof.
    induction 1 as [|x left right _ IH|x y rest|left middle right _ HL _ HR]; cbn.
    - constructor.
    - destruct (predicate x); [constructor |]; exact IH.
    - destruct (predicate x), (predicate y); try reflexivity; apply perm_swap.
    - etransitivity; eassumption.
  Qed.

  Theorem top_permutation left right :
    Permutation left right -> peak left = peak right /\ Permutation (top left) (top right).
  Proof.
    intros Same; pose proof (peak_permutation left right Same) as Peaks.
    split; [exact Peaks|].
    unfold top, top_at; rewrite Peaks; now apply filter_permutation.
  Qed.

  Definition unique (winners : list Candidate) : option A :=
    match winners with [(id, _)] => Some id | _ => None end.
  Definition tie (winners : list Candidate) : bool := Nat.ltb 1 (length winners).

  Lemma unique_permutation left right :
    Permutation left right -> unique left = unique right.
  Proof.
    intros Same.
    destruct left as [|entry [|other rest]].
    - apply Permutation_nil in Same; now subst.
    - apply Permutation_length_1_inv in Same; now subst.
    - apply Permutation_length in Same.
      destruct right as [|r [|r' rest']]; [discriminate | discriminate |].
      destruct entry, r; reflexivity.
  Qed.

  Theorem select_tie_permutation left right :
    Permutation left right ->
    unique (top left) = unique (top right) /\ tie (top left) = tie (top right).
  Proof.
    intros Same; destruct (top_permutation _ _ Same) as [Peak Top].
    split; [now apply unique_permutation|].
    unfold tie; now rewrite (Permutation_length Top).
  Qed.
End FiniteSelection.

Section UpstreamSelection.
  Context {N C : Type} (N_eq_dec : forall x y : N, {x = y} + {x <> y}).
  Context (Σ : Service) (table : C -> @Scoped.XComponent N Σ C).
  Context (s : @State (Scoped.Key (N := N)) Σ (Scoped.XC (N := N) (C := C))).

  Theorem scoped_select_one_pass name :
    Scoped.select N_eq_dec Σ table s name =
    unique (snd (one_pass (Scoped.candidates N_eq_dec Σ table s name))).
  Proof. rewrite one_pass_agrees_with_fold_filter; reflexivity. Qed.

  Theorem scoped_tied_one_pass name :
    Scoped.tied N_eq_dec Σ table s name =
    tie (snd (one_pass (Scoped.candidates N_eq_dec Σ table s name))).
  Proof. rewrite one_pass_agrees_with_fold_filter; reflexivity. Qed.

  Theorem scoped_select_tied_permutation (other : @State (Scoped.Key (N := N)) Σ (Scoped.XC (N := N) (C := C))) name :
    Permutation (Scoped.candidates N_eq_dec Σ table s name) (Scoped.candidates N_eq_dec Σ table other name) ->
    Scoped.select N_eq_dec Σ table s name = Scoped.select N_eq_dec Σ table other name /\
    Scoped.tied N_eq_dec Σ table s name = Scoped.tied N_eq_dec Σ table other name.
  Proof. apply select_tie_permutation. Qed.
End UpstreamSelection.
