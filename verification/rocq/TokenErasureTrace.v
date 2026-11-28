(** Pending operation provenance in the concrete state supplies the
    live-token premise of the core erasure bridge. *)
From Stdlib Require Import List Permutation.
From Cordis Require Import Service Calculus Listeners Recovery ServiceSeq
  StateInv Termination Confluence.
Require Import Extract TokenErasure.
Import ListNotations.
Set Implicit Arguments.

Local Arguments UOp {K Σ} k pid tok g.
Local Arguments pid {Σ} b.
Local Arguments bst {Σ} b.
Local Arguments acc_of {K Σ C} l.

Section CoreTrace.
  Context {K C : Type}
    (key_eq : forall a b : K, {a = b} + {a <> b})
    (table : C -> @Component K reference_service C).

  Local Notation RState := (@State K reference_service C).
  Local Notation AState := (@State K contrib_service C).
  Local Definition abstract_table c := abstract_core_component (table c).

  Lemma inverse_identifies_entry a b t :
    actual_inverse a t = actual_inverse b t -> live_entry a t = live_entry b t.
  Proof.
    intro Same.
    destruct (entry_eq (live_entry a t) (live_entry b t)) as [E|Different]; [exact E|].
    pose proof (f_equal (fun f => f [live_entry a t]) Same) as E.
    change (remove_first Entries entry_eq (live_entry a t) [live_entry a t] =
            remove_first Entries entry_eq (live_entry b t) [live_entry a t]) in E.
    rewrite rf_head in E.
    rewrite rf_notin in E; [discriminate|].
    cbn; intros [Absurd|[]]; now apply Different.
  Qed.

  Lemma replay_keeps_live_entries items initial final :
    @Replay reference_service items initial final ->
    incl initial final /\
    forall a t, In (a, t) items -> In (live_entry a t) final.
  Proof.
    intros ReplaySteps.
    induction ReplaySteps as [s|a t items s s1 g o final Step More [Old Added]].
    - split; [intros e Member; exact Member|intros a t []].
    - rewrite put_sets_actual_entry in Step.
      inversion Step; subst; clear Step.
      split.
      + intros e Member; apply Old; now right.
      + intros b u [Pair|Member].
        * inversion Pair; subst; apply Old; now left.
        * now apply Added.
  Qed.

  Lemma live_tokens_of_sinv bound γ :
    SInv key_eq reference_service table bound γ -> LiveTokens γ.
  Proof.
    intros Inv n f At; apply Forall_forall.
    intros u Member; destruct u as [k p t g|k p|m]; cbn [LiveUndo]; try exact I.
    intros a b Inverse Bind Provision; subst g.
    assert (Pending : In (k, p, t, actual_inverse a t) (uacc reference_service f)).
    { unfold uacc; apply (proj2 (in_uops reference_service k p t (actual_inverse a t) _)).
      exact Member. }
    pose proof (s_gf key_eq reference_service table bound γ Inv n f At) as GF.
    destruct (proj2 GF k p t (actual_inverse a t) Pending)
      as (a' & Logged & Operation & s0 & s1 & o & Run).
    rewrite put_sets_actual_entry in Run.
    assert (Same : live_entry a t = live_entry a' t).
    { apply inverse_identifies_entry; now inversion Run. }
    destruct (s_inv key_eq reference_service table bound γ Inv k b Bind)
      as (initial & items & final & Initial & [_ Pend] & Replayed & BoundState).
    assert (Present : In (a', t) items).
    { apply (proj2 (Pend a' t)); split; [|exact Logged].
      rewrite Provision; exists n, f, (actual_inverse a t); auto. }
    rewrite Same.
    eapply Permutation_in.
    - apply Permutation_sym; exact BoundState.
    - eapply (proj2 (replay_keeps_live_entries Replayed)); exact Present.
  Qed.

  Lemma reference_uniform_inverse
      (a : Put) t s1 s2 s1' s2' g1 g2 o1 o2 :
    @run reference_service a t s1 = Some (s1', g1, o1) ->
    @run reference_service a t s2 = Some (s2', g2, o2) ->
    @fun_eq reference_service g1 g2.
  Proof.
    rewrite !put_sets_actual_entry; intros Run1 Run2.
    inversion Run1; inversion Run2; subst; intro s; apply Permutation_refl.
  Qed.

  Context (bound : nat)
    (BoundedBodies : forall c, Bounded reference_service bound (body reference_service (table c)))
    (TotalBodies : forall c k, In k (provs reference_service (table c)) ->
        AllDoneProv reference_service k (body reference_service (table c))).

  Lemma reference_sinv_step γ γ' ℓ :
    SInv key_eq reference_service table bound γ ->
    step key_eq reference_service table γ ℓ = Some γ' ->
    SInv key_eq reference_service table bound γ'.
  Proof.
    eapply (sinv_step key_eq reference_service table bound BoundedBodies TotalBodies
      reference_well_behaved reference_uniform_inverse).
    intros k a b ta tb g _ Different.
    apply revert_indep_after, reference_indep, Different.
  Qed.

  Local Notation core_run := (run_labels key_eq reference_service table).
  Local Notation erased_core_run := (run_labels key_eq contrib_service abstract_table).

  Lemma core_run_preserves_sinv γ labels γ' :
    SInv key_eq reference_service table bound γ ->
    core_run γ labels = Some γ' ->
    SInv key_eq reference_service table bound γ'.
  Proof.
    revert γ; induction labels as [|label labels IH]; intros γ Inv Run.
    - cbn [run_labels] in Run; injection Run as Equal; subst γ'; exact Inv.
    - cbn [run_labels] in Run.
      destruct (step key_eq reference_service table γ label) as [next_state|] eqn:Step;
        [|discriminate].
      eapply IH; [eapply reference_sinv_step; eassumption|exact Run].
  Qed.

  Theorem reachable_core_live_tokens labels γ :
    core_run (@init K reference_service C) labels = Some γ ->
    LiveTokens γ.
  Proof.
    intros Run; eapply live_tokens_of_sinv.
    eapply core_run_preserves_sinv; [apply sinv_init|exact Run].
  Qed.

  Theorem erase_core_run γ δ labels :
    StateErases γ δ -> SInv key_eq reference_service table bound γ ->
    option_erases StateErases (core_run γ labels) (erased_core_run δ labels).
  Proof.
    revert γ δ; induction labels as [|l labels IH]; intros γ δ Related Inv.
    - exact Related.
    - pose proof (live_tokens_of_sinv Inv) as Live.
      pose proof (@erase_step K C key_eq table γ δ l Related Live) as Pair.
      change (option_erases StateErases
        (step key_eq reference_service table γ l)
        (step key_eq contrib_service abstract_table δ l)) in Pair.
      cbn [run_labels].
      destruct (step key_eq reference_service table γ l) as [γ'|] eqn:Concrete,
        (step key_eq contrib_service abstract_table δ l) as [δ'|];
        cbn in Pair; try contradiction; [|exact I].
      apply IH; [exact Pair|eapply reference_sinv_step; eassumption].
  Qed.

  Corollary erase_core_run_from_init labels :
    option_erases StateErases
      (core_run (@init K reference_service C) labels)
      (erased_core_run (@init K contrib_service C) labels).
  Proof. apply erase_core_run; [apply erase_init|apply sinv_init]. Qed.
End CoreTrace.
