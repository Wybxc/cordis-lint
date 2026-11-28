(** An accepted local scope fork adds no new held generation. If a preexisting
    host pin has an exact physical Intersect representation, the fork can
    reuse that witness with the same upstream state. The lemma assumes that
    representation and does not allocate another core fiber. *)
From Stdlib Require Import List.
From Cordis Require Import Service Calculus Preservation Ext.Intersect.
Require InvocationLifetime InvocationReplay DirectLifecycle JointLifecycle.

Module I := InvocationLifetime.Invocation.
Module C := InvocationReplay.Checker.
Module D := DirectLifecycle.DirectReplay.
Module J := JointLifecycle.JointReplay.

Section ExistingRepresentation.
  Context {K Comp Event : Type}.
  Context (key_eq : forall x y : K, {x = y} + {x <> y}).
  Context (sigma : Service) (table : Comp -> @Intersect.IComponent K sigma Comp Event).

  Lemma accepted_scope_reuses_represented_generation
      s after parent ticket child (model : @Calculus.State K sigma Comp) generation provider pid :
    J.next_lifecycle s (J.Lifecycle (D.LocalScope parent ticket child)) = Some after ->
    I.represented_hold sigma (C.model (J.invocation s)) model generation provider pid ->
    I.represented_hold sigma (C.model (J.invocation after)) model generation provider pid.
  Proof.
    intros Accepted Represented i view status At Live Pinned.
    pose proof (J.accepted_local_scope_projects_atomic_fork _ _ _ _ _ Accepted)
      as (_ & _ & Fork & _).
    assert (Held : I.held (C.model (J.invocation after)) generation) by (exists i, view, status; auto).
    apply (J.fork_invocation_retains_exact_held_generations _ _ _ _ _ Fork) in Held.
    destruct Held as (old & snapshot & prior & Found & LiveBefore & Pin).
    exact (Represented old snapshot prior Found LiveBefore Pin).
  Qed.

  Corollary accepted_scope_retains_actual_intersect_unload_block
      s after parent ticket child (model : @Calculus.State K sigma Comp) generation provider
      f acc captured error key pid :
    J.next_lifecycle s (J.Lifecycle (D.LocalScope parent ticket child)) = Some after ->
    I.held (C.model (J.invocation after)) generation ->
    I.represented_hold sigma (C.model (J.invocation s)) model generation provider pid ->
    WF key_eq sigma (Intersect.progE sigma table None) model ->
    fibers sigma model provider = Some f ->
    life sigma f = Unloading sigma acc captured error ->
    In (UProv sigma key pid) acc ->
    Intersect.istep key_eq sigma table model (Intersect.ICore (LUndo provider)) = None /\
    Intersect.istep key_eq sigma table model (Intersect.ICore (LRetireChild provider)) = None.
  Proof.
    intros Accepted Held Represented Wf At Departed Undo.
    eapply I.represented_pin_blocks_intersect_unload; try eassumption.
    eapply accepted_scope_reuses_represented_generation; eassumption.
  Qed.
End ExistingRepresentation.
