(** A checked reaction allocation leaves the unique visible bindings intact.
    The immediate accepted LBegin therefore captures the exact nominated
    subject PID whenever the actual handler instance requires that key. *)
From Stdlib Require Import List PeanoNat Lia.
From Cordis Require Import Service Calculus Preservation Runtime Ext.Intersect.
Import ListNotations.

Section SubjectCapture.
  Context {K C E : Type} (key_eq : forall a b : K, {a = b} + {a <> b}).
  Context (sigma : Service) (table : C -> @Intersect.IComponent K sigma C E).
  Local Abbreviation Table := (Intersect.progE sigma table None).
  Local Abbreviation IStep := (Intersect.istep key_eq sigma table).
  Local Abbreviation S := (@Calculus.State K sigma C).

  Lemma accepted_react_freshens_child_without_changing_visibility
      (before staged : S) parent index event :
    WF key_eq sigma Table before ->
    IStep before (IReact parent index event) = Some staged ->
    (exists child, fibers sigma staged (next sigma before) = Some
      (mkFiber sigma child (Some parent) false (Inactive sigma None))) /\
    (forall key, visible sigma staged key = visible sigma before key).
  Proof.
    intros WellFormed React.
    cbn [Intersect.istep] in React.
    destruct (Runtime.react_shape key_eq sigma (Intersect.progE sigma table (Some event))
      _ _ _ _ React) as (f & acc & w & child & Found & Life & _ & _ & ->).
    pose proof (fresh_none key_eq sigma Table before WellFormed) as Fresh.
    assert (Nat.eqb (next sigma before) parent = false) as Separate.
    { apply Nat.eqb_neq. intro Same. rewrite Same, Found in Fresh. discriminate. }
    split.
    - exists child. unfold set_life, set_fiber, with_fibers, fupd.
      cbn [fibers bump]. now rewrite Separate, Nat.eqb_refl.
    - intro key. unfold visible, set_life, set_fiber, with_fibers, fupd.
      cbn [fibers binds bump]. destruct (binds sigma before key) as [b|]; [|reflexivity].
      destruct (Nat.eqb (owner sigma b) parent) eqn:Parent.
      + apply Nat.eqb_eq in Parent. now rewrite Parent, Found, Life.
      + destruct (Nat.eqb (owner sigma b) (next sigma before)) eqn:New; [|reflexivity].
        apply Nat.eqb_eq in New. now rewrite New, Fresh.
  Qed.

  Theorem accepted_reaction_begin_captures_exact_subject_pid
      (before staged after : S) parent index event subject key binding:
    WF key_eq sigma Table before ->
    IStep before (IReact parent index event) = Some staged ->
    IStep staged (ICore (LBegin (next sigma before))) = Some after ->
    binds sigma before key = Some binding -> owner sigma binding = subject ->
    (exists provider, fibers sigma before subject = Some provider /\
      is_active sigma (life sigma provider) = true) ->
    exists child captured,
      fibers sigma after (next sigma before) = Some
        (mkFiber sigma child (Some parent) false
          (Loading sigma (body sigma (Table child)) [] captured)) /\
      (forall p, In (key, p) captured <->
        In key (deps sigma (Table child)) /\ p = pid sigma binding).
  Proof.
    intros WellFormed React Begin OwnKey Owner (provider & At & Active).
    destruct (accepted_react_freshens_child_without_changing_visibility _ _ _ _ _ WellFormed React)
      as ([child Fresh] & Visibility).
    assert (Visible : visible sigma staged key = Some (pid sigma binding)).
    { rewrite Visibility. unfold visible. now rewrite OwnKey, Owner, At, Active. }
    cbn [Intersect.istep Calculus.step] in Begin. rewrite Fresh in Begin.
    unfold target in Begin. rewrite Fresh in Begin. cbn [disposed comp life] in Begin.
    destruct (resolve sigma staged (deps sigma (Table child))) as [captured|] eqn:Resolved; [|discriminate].
    injection Begin as <-. exists child, captured. split.
    - unfold set_life, set_fiber, with_fibers, fupd. cbn [fibers comp Calculus.parent disposed].
      now rewrite Nat.eqb_refl.
    - destruct (resolve_spec sigma _ _ _ Resolved) as [Keys Exact].
      rewrite <- Keys. intros p. split.
      + intro Present. split.
        * apply (in_map fst) in Present. exact Present.
        * specialize (Exact key p Present). congruence.
      + intros [Present ->]. apply in_map_iff in Present as ([k p] & Equal & Captured).
        cbn [fst] in Equal. subst k. specialize (Exact key p Captured).
        rewrite Visible in Exact. now injection Exact as <-.
  Qed.
End SubjectCapture.

Print Assumptions accepted_react_freshens_child_without_changing_visibility.
Print Assumptions accepted_reaction_begin_captures_exact_subject_pid.
