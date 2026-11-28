(** Failure confluence for the erased interpretation of managed programs.
    This specializes the original upstream's DynamicF theorem. The TypeScript
    validation and complete concrete-to-erased run comparison are separate. *)
From Stdlib Require Import List PeanoNat.
From Cordis Require Import Service Calculus Recovery Progress Episode ServiceSeq Compose Summary.
From CordisErr Require Import ViewFail Classify SpawnConfF DynamicF.
Require Import Extract.
Import ListNotations.

Section Declarations.
  Context (Σ : Service).

  (** A provision consumes its key's declaration for the remainder of its path. *)
  Inductive DeclaredProvisions : list nat -> @Prog nat Σ nat -> Prop :=
  | declares_done keys : DeclaredProvisions keys PDone
  | declares_fail keys : DeclaredProvisions keys PFail
  | declares_op keys k a more :
      (forall out, DeclaredProvisions keys (more out)) ->
      DeclaredProvisions keys (POp k a more)
  | declares_provide keys k s tail :
      In k keys -> DeclaredProvisions (remove Nat.eq_dec k keys) tail ->
      DeclaredProvisions keys (PProvide k s tail)
  | declares_spawn keys child tail :
      DeclaredProvisions keys tail -> DeclaredProvisions keys (PSpawn child tail).

  Context (table : nat -> @Component nat Σ nat).
  Hypothesis declarations : forall c, DeclaredProvisions (provs Σ (table c)) (body Σ (table c)).

  Lemma trace_declared_provisions c env evs p :
      Tr Nat.eq_dec Σ table c env evs p ->
      exists remaining, DeclaredProvisions remaining p /\
        forall k, In k remaining ->
          In k (provs Σ (table c)) /\ find_prov Nat.eq_dec Σ evs k = None.
  Proof.
    intros T; induction T as [|evs k a more s0 s1 s' g out T IH R Rep Run
                              |evs k s tail T IH|evs child tail T IH].
    - exists (provs Σ (table c)); split; [apply declarations | cbn; auto].
    - destruct IH as (remaining & Remaining & Fresh).
      inversion Remaining; subst.
      exists remaining; split; [auto | cbn; exact Fresh].
    - destruct IH as (remaining & Remaining & Fresh).
      inversion Remaining; subst.
      exists (remove Nat.eq_dec k remaining); split; [assumption |].
      intros other InOther.
      apply in_remove in InOther as [InOld Distinct].
      destruct (Fresh other InOld) as [Declared NotUsed]; split; [exact Declared|].
      cbn; destruct (Nat.eq_dec other k); congruence.
    - destruct IH as (remaining & Remaining & Fresh).
      inversion Remaining; subst.
      exists remaining; split; [assumption | cbn; exact Fresh].
  Qed.

  Lemma trace_provide_fresh c env evs k s p :
      Tr Nat.eq_dec Σ table c env evs (PProvide k s p) ->
      In k (provs Σ (table c)) /\ find_prov Nat.eq_dec Σ evs k = None.
  Proof.
    intros T.
    destruct (trace_declared_provisions _ _ _ _ T) as (remaining & Remaining & Fresh).
    inversion Remaining; subst; apply Fresh; assumption.
  Qed.
End Declarations.

Lemma erase_declared_provisions keys p :
  DeclaredProvisions reference_service keys p ->
  DeclaredProvisions contrib_service keys (abstract_program p).
Proof. intros H; induction H; cbn; constructor; auto. Qed.

Lemma managed_operation_total (a : Op contrib_service) t s :
    @run contrib_service a t s <> None.
Proof. destruct a; discriminate. Qed.

Section ManagedFailureConfluence.
  Variable program : nat -> RComponent.
  Local Definition erased_table c := abstract_component (program c).
  Local Notation Frag := (@ViewFail.VState nat contrib_service nat).
  Variable bound : nat.
  Variable rank : nat -> nat.
  Variable rank_bound : nat.

  Hypothesis bounded_rank : Obligations reference_service program bound rank rank_bound.
  Hypothesis total : TotalProv reference_service program.
  Hypothesis declarations : forall c,
    DeclaredProvisions reference_service (provs reference_service (program c)) (body reference_service (program c)).
  Hypothesis child_local : forall parent child,
    SpawnIn reference_service child (body reference_service (program parent)) ->
    provs reference_service (program child) = [].

  Lemma erased_child_local parent child :
    SpawnIn contrib_service child (body contrib_service (erased_table parent)) ->
    provs contrib_service (erased_table child) = [].
  Proof. intros S; apply (child_local parent), abstract_spawn, S. Qed.

  (** Quiet runs with the same surviving roots agree on fiber identity
      up to renaming, active and failed bits, providers, and observations. *)
  Theorem managed_vdynamic_agree ins_left ins_right (left right : Frag) roots_left roots_right :
    DRunV Nat.eq_dec contrib_service erased_table (vinit contrib_service) [] ins_left left roots_left ->
    DRunV Nat.eq_dec contrib_service erased_table (vinit contrib_service) [] ins_right right roots_right ->
    Dynamic.scomps ins_left = Dynamic.scomps ins_right ->
    vquiet Nat.eq_dec contrib_service erased_table left ->
    vquiet Nat.eq_dec contrib_service erased_table right ->
    AgreeL contrib_service (Dynamic.slab roots_left ins_left) (Dynamic.slab roots_right ins_right)
      (vcore contrib_service left) (vcore contrib_service right).
  Proof.
    intros DL DR SameSurvivors QL QR.
    pose proof (abstract_obligations program bound rank rank_bound bounded_rank) as (B & R & RB).
    pose proof (abstract_total_provisions program total) as T.
    pose proof (abstract_covers program) as Cover.
    destruct erased_contrib_hyps as [WB UI TI Undo Comm].
    eapply (DynamicF.vdynamic_agree Nat.eq_dec contrib_service erased_table bound B rank rank_bound R RB
      T WB UI TI) with (rootb := fun _ => true); try eassumption.
    - intros k a b ta tb inv Pair Distinct Yields state AfterPair.
      eapply Undo; [exact (Cover k a b Pair) | exact Distinct | exact Yields |].
      eapply after_mono; [intros other Meet; exact (Cover k a other Meet) | exact AfterPair].
    - intros k a b ta tb Pair Distinct.
      exact (Comm a b ta tb (Cover k a b Pair) Distinct).
    - intros; apply managed_operation_total.
    - apply trace_provide_fresh; intros c; apply erase_declared_provisions, declarations.
    - intros p c d Spawn Overlap; rewrite (erased_child_local p c Spawn) in Overlap; discriminate.
    - intros p c Spawn _; exact (erased_child_local p c Spawn).
    - intros p q c Spawn _ Nonempty; contradiction (Nonempty (erased_child_local p c Spawn)).
    - intros p c Spawn Nonempty; contradiction (Nonempty (erased_child_local p c Spawn)).
    - intros c env evs child tail Trace Nonempty.
      exfalso; apply Nonempty.
      apply (erased_child_local c child).
      (* No providing children also follows for a reachable spawn instruction. *)
      eapply SpawnIn_Sub; [eapply SpawnConfF.tr_sub; exact Trace | constructor].
    - intros c _; reflexivity.
    - intros c _; reflexivity.
  Qed.

  Corollary managed_vdynamic_confluence ins (left right : Frag) roots_left roots_right :
    DRunV Nat.eq_dec contrib_service erased_table (vinit contrib_service) [] ins left roots_left ->
    DRunV Nat.eq_dec contrib_service erased_table (vinit contrib_service) [] ins right roots_right ->
    vquiet Nat.eq_dec contrib_service erased_table left ->
    vquiet Nat.eq_dec contrib_service erased_table right ->
    AgreeL contrib_service (Dynamic.slab roots_left ins) (Dynamic.slab roots_right ins)
      (vcore contrib_service left) (vcore contrib_service right).
  Proof. intros; eapply managed_vdynamic_agree; eauto. Qed.

  Corollary managed_vstatic_assembly ins (dynamic static : Frag) roots_dynamic roots_static :
    DRunV Nat.eq_dec contrib_service erased_table (vinit contrib_service) [] ins dynamic roots_dynamic ->
    DRunV Nat.eq_dec contrib_service erased_table (vinit contrib_service) []
      (map Dynamic.IIns (Dynamic.scomps ins)) static roots_static ->
    vquiet Nat.eq_dec contrib_service erased_table dynamic ->
    vquiet Nat.eq_dec contrib_service erased_table static ->
    AgreeL contrib_service (Dynamic.slab roots_dynamic ins)
      (Dynamic.slab roots_static (map Dynamic.IIns (Dynamic.scomps ins)))
      (vcore contrib_service dynamic) (vcore contrib_service static).
  Proof.
    intros; eapply managed_vdynamic_agree; eauto.
    symmetry; apply Dynamic.scomps_static.
  Qed.
End ManagedFailureConfluence.

Lemma managed_host_observation l1 l2 (left right : @State nat contrib_service nat) :
  AgreeL contrib_service l1 l2 left right ->
  forall k b_left b_right slot,
    binds contrib_service left k = Some b_left ->
    binds contrib_service right k = Some b_right ->
    observe_slot (bst contrib_service b_left) slot = observe_slot (bst contrib_service b_right) slot.
Proof.
  intros (_ & _ & _ & _ & _ & _ & _ & _ & Bindings) k b_left b_right slot BL BR.
  apply observe_slot_permutation.
  exact (Bindings k b_left b_right BL BR).
Qed.
