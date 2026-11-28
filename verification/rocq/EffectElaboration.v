(** The boundary starts at a completed list of concrete effects. It does
    not evaluate the TypeScript source or any host callback. *)
From Stdlib Require Import Bool List PeanoNat.
From Cordis Require Import Calculus Confluence Progress Recovery Termination.
Require Import Extract FailureConfluence.
Import ListNotations.

Lemma key_in_spec key keys : key_in key keys = true <-> In key keys.
Proof.
  unfold key_in; rewrite existsb_exists.
  split.
  - intros (value & Member & Equal); apply Nat.eqb_eq in Equal; now subst value.
  - intros Member; exists key; split; [exact Member | apply Nat.eqb_refl].
Qed.

Lemma compiled_effect_bound effects bound :
  length effects <= bound -> Bounded reference_service bound (compile_effects effects).
Proof.
  revert bound; induction effects as [|effect tail IH]; intros bound H.
  - constructor.
  - destruct bound as [|bound]; [inversion H|].
    apply Nat.succ_le_mono in H.
    destruct effect; cbn [compile_effects rprovide rspawn rfail]; constructor; auto.
Qed.

Lemma checked_provision_premises effects available remaining :
  check_effects available remaining effects = true ->
  DeclaredProvisions reference_service remaining (compile_effects effects) /\
  (forall k, In k remaining -> AllDoneProv reference_service k (compile_effects effects)).
Proof.
  revert available remaining.
  induction effects as [|effect tail IH]; intros available remaining H.
  - destruct remaining as [|k rest]; [|discriminate].
    split; [constructor|contradiction].
  - destruct effect as [key initial|key op|child|]; cbn [check_effects] in H.
    + apply andb_true_iff in H as [Declared Rest].
      apply key_in_spec in Declared.
      destruct (IH _ _ Rest) as (Provisions & Total).
      cbn [compile_effects rprovide]; split; [constructor; assumption|].
      intros k Member; destruct (Nat.eq_dec k key) as [->|Different].
      * apply adp_here.
      * apply adp_prov, Total, in_in_remove; assumption.
    + apply andb_true_iff in H as [_ Rest].
      destruct (IH _ _ Rest) as (Provisions & Total).
      cbn [compile_effects]; split; [constructor; auto|].
      intros k Member; constructor; auto.
    + destruct (IH _ _ H) as (Provisions & Total).
      cbn [compile_effects rspawn]; split; [constructor; assumption|].
      intros k Member; constructor; auto.
    + destruct tail; [|discriminate].
      split; [constructor | intros; constructor].
Qed.

Theorem certified_recording_premises bound available remaining effects :
  certify_effects bound available remaining effects = true ->
  Bounded reference_service bound (compile_effects effects) /\
  DeclaredProvisions reference_service remaining (compile_effects effects) /\
  (forall k, In k remaining -> AllDoneProv reference_service k (compile_effects effects)).
Proof.
  unfold certify_effects; intros H; apply andb_true_iff in H as [Limit Accepted].
  split.
  - apply compiled_effect_bound, Nat.leb_le, Limit.
  - eapply checked_provision_premises; exact Accepted.
Qed.

Lemma compiled_effect_depth effects bound :
  recorded_effect_depth effects <= bound ->
  Bounded reference_service bound (compile_effects effects).
Proof.
  revert bound; induction effects as [|effect tail IH]; intros bound H; [constructor|].
  destruct effect; cbn [recorded_effect_depth] in H;
    cbn [compile_effects rprovide rspawn rfail]; try solve [constructor].
  all: destruct bound as [|bound]; [inversion H|].
  all: apply Nat.succ_le_mono in H; constructor; auto.
Qed.

Theorem certified_effect_depth_premises bound available remaining effects :
  certify_effect_depth bound available remaining effects = true ->
  Bounded reference_service bound (compile_effects effects) /\
  DeclaredProvisions reference_service remaining (compile_effects effects) /\
  (forall k, In k remaining -> AllDoneProv reference_service k (compile_effects effects)).
Proof.
  unfold certify_effect_depth; intros H; apply andb_true_iff in H as [Limit Accepted].
  split.
  - apply compiled_effect_depth, Nat.leb_le, Limit.
  - eapply checked_provision_premises; exact Accepted.
Qed.

Theorem checked_effect_access_at_prefix prefix suffix available remaining key op :
  check_effects available remaining (prefix ++ RecordContribute key op :: suffix) = true ->
  In key available \/ exists initial, In (RecordProvide key initial) prefix.
Proof.
  revert available remaining.
  induction prefix as [|first prefix IH]; intros available remaining H.
  - apply andb_true_iff in H as [Accessible _]; left; now apply key_in_spec.
  - destruct first as [prior initial|other contribution|child|];
      cbn [app check_effects] in H.
    + apply andb_true_iff in H as [_ Rest].
      destruct (IH _ _ Rest) as [[Same|Known] | [earlier Provided]].
      * subst prior; right; exists initial; now left.
      * now left.
      * right; exists earlier; now right.
    + apply andb_true_iff in H as [_ Rest].
      destruct (IH _ _ Rest) as [Known | [earlier Provided]].
      * now left.
      * right; exists earlier; now right.
    + destruct (IH _ _ H) as [Known | [earlier Provided]].
      * now left.
      * right; exists earlier; now right.
    + destruct prefix; discriminate.
Qed.

Theorem checked_effect_compile_op_iff effects available remaining key op :
  check_effects available remaining effects = true ->
  (OpAt reference_service key op (compile_effects effects) <->
   In (RecordContribute key op) effects).
Proof.
  revert available remaining.
  induction effects as [|effect tail IH]; intros available remaining H.
  - split; [intros At; inversion At|contradiction].
  - destruct effect as [k initial|k contribution|child|]; cbn [check_effects] in H.
    + apply andb_true_iff in H as [_ Rest].
      specialize (IH _ _ Rest).
      cbn [compile_effects rprovide In]; split.
      * intros At; inversion At; subst; right; now apply IH.
      * intros [Impossible|InTail]; [discriminate|].
        apply at_prov; now apply IH.
    + apply andb_true_iff in H as [_ Rest].
      specialize (IH _ _ Rest).
      cbn [compile_effects In]; split.
      * intros At; inversion At; subst; [now left|right; now apply IH].
      * intros [Equal|InTail].
        -- inversion Equal; subst; apply at_here.
        -- eapply at_cont with (o := None); now apply IH.
    + specialize (IH _ _ H).
      cbn [compile_effects rspawn In]; split.
      * intros At; inversion At; subst; right; now apply IH.
      * intros [Impossible|InTail]; [discriminate|].
        apply at_spawn; now apply IH.
    + destruct tail; [|discriminate].
      split; [intros At; inversion At| intros [Impossible|[]]; discriminate].
Qed.

Theorem checked_effect_compile_spawn_iff effects available remaining child :
  check_effects available remaining effects = true ->
  (SpawnIn reference_service child (compile_effects effects) <->
   In (RecordSpawn child) effects).
Proof.
  revert available remaining.
  induction effects as [|effect tail IH]; intros available remaining H.
  - split; [intros Spawn; inversion Spawn|contradiction].
  - destruct effect as [k initial|k contribution|spawn|]; cbn [check_effects] in H.
    + apply andb_true_iff in H as [_ Rest].
      specialize (IH _ _ Rest).
      cbn [compile_effects rprovide In]; split.
      * intros Spawn; inversion Spawn; subst; right; now apply IH.
      * intros [Impossible|InTail]; [discriminate|].
        apply spi_prov; now apply IH.
    + apply andb_true_iff in H as [_ Rest].
      specialize (IH _ _ Rest).
      cbn [compile_effects In]; split.
      * intros Spawn; inversion Spawn; subst; right; now apply IH.
      * intros [Impossible|InTail]; [discriminate|].
        eapply spi_op with (o := None); now apply IH.
    + specialize (IH _ _ H).
      cbn [compile_effects rspawn In]; split.
      * intros Spawn; inversion Spawn; subst; [now left|right; now apply IH].
      * intros [Equal|InTail].
        -- inversion Equal; subst; apply spi_here.
        -- apply spi_spawn; now apply IH.
    + destruct tail; [|discriminate].
      split; [intros Spawn; inversion Spawn| intros [Impossible|[]]; discriminate].
Qed.


(** Main theorem for the option-valued function used by the native loader. *)
Theorem compile_checked_effects_sound bound available remaining effects program :
  compile_checked_effects bound available remaining effects = Some program ->
  Bounded reference_service bound program /\
  DeclaredProvisions reference_service remaining program /\
  (forall k, In k remaining -> AllDoneProv reference_service k program) /\
  (forall key op, OpAt reference_service key op program <-> In (RecordContribute key op) effects) /\
  (forall child, SpawnIn reference_service child program <-> In (RecordSpawn child) effects) /\
  (forall prefix suffix key op,
    effects = prefix ++ RecordContribute key op :: suffix ->
    In key available \/ exists initial, In (RecordProvide key initial) prefix).
Proof.
  unfold compile_checked_effects.
  destruct (certify_effects bound available remaining effects) eqn:Certified; [|discriminate].
  intros H; injection H as <-.
  destruct (certified_recording_premises _ _ _ _ Certified) as (BoundedProgram & Declared & Total).
  unfold certify_effects in Certified; apply andb_true_iff in Certified as [_ Accepted].
  split; [exact BoundedProgram|].
  split; [exact Declared|].
  split; [exact Total|].
  split; [intros key op; eapply checked_effect_compile_op_iff; exact Accepted|].
  split; [intros child; eapply checked_effect_compile_spawn_iff; exact Accepted|].
  intros prefix suffix key op ->; eapply checked_effect_access_at_prefix; exact Accepted.
Qed.
