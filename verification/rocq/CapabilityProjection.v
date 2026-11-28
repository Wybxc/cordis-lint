(** Executable member-level projected authority. A projection token
    is an authority handle. It always selects using its base service ID. *)
From Stdlib Require Import List Bool PeanoNat.
Require DirectLifecycle.
Import ListNotations.

Module CapabilityProjection.
Module D := DirectLifecycle.DirectReplay.

Local Notation "'let?' x ':=' value 'in' body" :=
  (D.then_check value (fun x => body))
  (at level 10, x name, value at level 100, body at level 200).

Inductive Use := Activate | Invoke | Startup.
Record Mask := mask_full {
  active_members : list nat;
  invocation_members : list nat;
  startup_members : list nat
}.
Definition mask activation invocation := mask_full activation invocation [].
Record Projection := projection {
  base_service : nat;
  rights : Mask
}.
Definition members permission m :=
  match permission with
  | Activate => active_members m
  | Invoke => invocation_members m
  | Startup => startup_members m
  end.
Definition allowed m permission member := D.member member (members permission m).
Definition restrict_members left right := filter (fun member => D.member member right) left.
Definition meet left right := mask_full
  (restrict_members (active_members left) (active_members right))
  (restrict_members (invocation_members left) (invocation_members right))
  (restrict_members (startup_members left) (startup_members right)).
Definition attenuate p narrower := projection (base_service p) (meet (rights p) narrower).

Lemma member_restrict left right member :
  D.member member (restrict_members left right) = (D.member member left && D.member member right).
Proof.
  apply Bool.eq_true_iff_eq. rewrite andb_true_iff, !(D.member_spec member left), (D.member_spec member _).
  unfold restrict_members. now rewrite filter_In.
Qed.

Theorem allowed_meet permission left right member :
  allowed (meet left right) permission member =
  (allowed left permission member && allowed right permission member).
Proof. destruct permission; apply member_restrict. Qed.

Theorem attenuation_keeps_base p narrower : base_service (attenuate p narrower) = base_service p.
Proof. reflexivity. Qed.

Theorem attenuation_never_enlarges p narrower permission member :
  allowed (rights (attenuate p narrower)) permission member = true ->
  allowed (rights p) permission member = true /\ allowed narrower permission member = true.
Proof. cbn [attenuate rights].
  rewrite allowed_meet, andb_true_iff. auto. Qed.

Theorem attenuation_composition p first second permission member :
  allowed (rights (attenuate (attenuate p first) second)) permission member =
  allowed (rights (attenuate p (meet first second))) permission member.
Proof. cbn [attenuate rights]. rewrite !allowed_meet. now rewrite andb_assoc. Qed.

Definition aliases := D.Map Projection.
Definition grant a (tokens : list nat) alias permission member :=
  let? p := (D.get a alias) in
  D.guarded (D.member alias tokens && allowed (rights p) permission member) (base_service p).

Theorem checked_grant_is_exact a tokens alias permission member service :
  grant a tokens alias permission member = Some service <->
  exists p, D.get a alias = Some p /\ In alias tokens /\
    allowed (rights p) permission member = true /\ base_service p = service.
Proof.
  unfold grant. destruct (D.get a alias) as [p|] eqn:At; cbn [D.then_check].
  - split.
    + intros Checked. apply D.guarded_accept in Checked as [Granted ->].
      apply andb_true_iff in Granted as [Token Allowed]. apply D.member_spec in Token.
      exists p; auto.
    + intros (other & Equal & Token & Allowed & Base). injection Equal as <-.
      apply D.member_spec in Token. now unfold D.guarded; rewrite Token, Allowed, Base.
  - split; [discriminate|intros (? & Impossible & _); discriminate].
Qed.

Corollary ungranted_alias_cannot_substitute_at_same_service a tokens alias permission member :
  ~ In alias tokens -> grant a tokens alias permission member = None.
Proof.
  intros Missing. destruct (grant a tokens alias permission member) as [service|] eqn:Answer; [|reflexivity].
  apply checked_grant_is_exact in Answer as (_ & _ & Present & _). contradiction.
Qed.

Record Grant := grant_set {
  granted_projections : list nat;
  granted_bases : list nat
}.
Record Stamp := stamp {
  projection_id : nat;
  member_id : nat
}.
Definition same_stamp left right :=
  Nat.eqb (projection_id left) (projection_id right) && Nat.eqb (member_id left) (member_id right).

Definition base_in_declaration (row : D.Declaration) service :=
  D.member service (map D.service (D.requirements row) ++ map fst (D.provisions row)).
Definition base_in_projection a grants service :=
  existsb (fun alias =>
    match D.get a alias with Some p => Nat.eqb (base_service p) service | None => false end)
    (granted_projections grants).
Definition valid_grant a row grants :=
  D.nonempty (granted_projections grants) && D.unique_ids (granted_projections grants) &&
  D.unique_ids (granted_bases grants) && forallb (base_in_declaration row) (granted_bases grants) &&
  forallb (fun alias =>
    match D.get a alias with Some p => base_in_declaration row (base_service p) | None => false end)
    (granted_projections grants) &&
  forallb (fun dependency =>
    D.member (D.service dependency) (granted_bases grants) || base_in_projection a grants (D.service dependency))
    (D.requirements row).

Theorem checked_grant_has_physical_base a row grants handle permission member service :
  valid_grant a row grants = true ->
  grant a (granted_projections grants) handle permission member = Some service ->
  In service (map D.service (D.requirements row)) \/ In service (map fst (D.provisions row)).
Proof.
  intros Grant Use. apply checked_grant_is_exact in Use as (p & Defined & Exact & _ & <-).
  unfold valid_grant in Grant. repeat rewrite andb_true_iff in Grant.
  destruct Grant as [[[[[_ _] _] _] Good] _]. rewrite forallb_forall in Good.
  specialize (Good handle Exact). rewrite Defined in Good. unfold base_in_declaration in Good.
  apply D.member_spec, in_app_iff in Good. exact Good.
Qed.

Record Book := book {
  known_aliases : aliases;
  component_grants : D.Map Grant;
  scoped_reads : D.Map (D.Map Stamp)
}.
Definition empty := book [] [] [].

Definition declare_alias_full before alias service activation invocation startup :=
  D.guarded (negb (D.has (known_aliases before) alias) && D.unique_ids activation &&
    D.unique_ids invocation && D.unique_ids startup)
    (book (D.put (known_aliases before) alias (projection service (mask_full activation invocation startup)))
      (component_grants before) (scoped_reads before)).
Definition declare_alias before alias service activation invocation :=
  declare_alias_full before alias service activation invocation [].

Definition declare_grants before component row grants :=
  D.guarded (negb (D.has (component_grants before) component) && valid_grant (known_aliases before) row grants)
    (book (known_aliases before) (D.put (component_grants before) component grants) (scoped_reads before)).

Definition stored_stamp before call ticket :=
  let? tickets := (D.get (scoped_reads before) call) in D.get tickets ticket.
Definition mark_read before call ticket witness :=
  let tickets := match D.get (scoped_reads before) call with Some tickets => tickets | None => [] end in
  book (known_aliases before) (component_grants before)
    (D.put (scoped_reads before) call (D.put tickets ticket witness)).
Definition drop_call before call :=
  book (known_aliases before) (component_grants before) (D.drop (scoped_reads before) call).

Definition generation_component d generation :=
  let? e := (D.episode_at d generation) in
  let? instance := (D.instance_of d e) in Some (D.component instance).
Definition call_owner d call := option_map D.handler_owner (D.get (D.calls d) call).

Definition direct_allowed before d generation service :=
  let? owner := (generation_component d generation) in
  let? row := (D.get (D.declarations d) owner) in
  let permitted := match D.get (component_grants before) owner with
    | None => true
    | Some restrictions => D.member service (granted_bases restrictions ++ map fst (D.provisions row))
    end in
  D.guarded permitted tt.

Definition projected_allowed before d generation permission witness service :=
  let? owner := (generation_component d generation) in
  let? restrictions := (D.get (component_grants before) owner) in
  let? base := (grant (known_aliases before) (granted_projections restrictions)
    (projection_id witness) permission (member_id witness)) in
  D.guarded (Nat.eqb base service) tt.

Definition projected_host_allowed before witness service :=
  let? base := (grant (known_aliases before) [projection_id witness]
    (projection_id witness) Invoke (member_id witness)) in
  D.guarded (Nat.eqb base service) tt.

Theorem declared_projection_full_is_frozen_at_exact_id before after alias service activation invocation startup :
  declare_alias_full before alias service activation invocation startup = Some after ->
  D.get (known_aliases before) alias = None /\
  D.get (known_aliases after) alias = Some (projection service (mask_full activation invocation startup)).
Proof.
  intros Accepted. apply D.guarded_accept in Accepted as [Guard ->].
  repeat rewrite andb_true_iff in Guard. destruct Guard as [[[Fresh _] _] _].
  apply negb_true_iff in Fresh. unfold D.has in Fresh.
  destruct (D.get _ _) eqn:At; try discriminate. split; [reflexivity|].
  cbn [known_aliases]. apply D.get_put_same.
Qed.

Corollary declared_projection_is_frozen_at_exact_id before after alias service activation invocation :
  declare_alias before alias service activation invocation = Some after ->
  D.get (known_aliases before) alias = None /\
  D.get (known_aliases after) alias = Some (projection service (mask activation invocation)).
Proof. exact (declared_projection_full_is_frozen_at_exact_id before after alias service activation invocation []). Qed.

Theorem checked_projected_use_has_exact_owner_member_and_base before d generation permission witness service :
  projected_allowed before d generation permission witness service = Some tt ->
  exists owner restrictions p,
    generation_component d generation = Some owner /\
    D.get (component_grants before) owner = Some restrictions /\
    D.get (known_aliases before) (projection_id witness) = Some p /\
    In (projection_id witness) (granted_projections restrictions) /\
    allowed (rights p) permission (member_id witness) = true /\ base_service p = service.
Proof.
  unfold projected_allowed.
  destruct (generation_component d generation) as [owner|] eqn:Owner; [|discriminate].
  cbn [D.then_check]. destruct (D.get (component_grants before) owner) as [restrictions|] eqn:Restrictions;
    [|discriminate]. cbn [D.then_check].
  destruct (grant _ _ _ _ _) as [base|] eqn:At; [|discriminate]. cbn [D.then_check].
  intros Accepted. apply D.guarded_accept in Accepted as [Base _]. apply Nat.eqb_eq in Base as ->.
  apply checked_grant_is_exact in At as (p & Defined & Granted & Allowed & Exact).
  exists owner, restrictions, p. tauto.
Qed.

Theorem exact_stamp_keeps_projection_and_member left right :
  same_stamp left right = true <-> left = right.
Proof.
  unfold same_stamp. rewrite andb_true_iff, !Nat.eqb_eq.
  destruct left, right; cbn [projection_id member_id]; split.
  - intros [-> ->]. reflexivity.
  - intros [= -> ->]. auto.
Qed.

Theorem local_scope_resolves_same_projection_owner before after parent ticket child :
  D.next before (D.LocalScope parent ticket child) = Some after ->
  (let? owner := (call_owner after child) in generation_component after owner) =
  (let? owner := (call_owner before parent) in generation_component before owner).
Proof.
  intros Local. apply D.local_scope_duplicates_exact_base_holder in Local
    as (scope & Parent & _ & Child & Episodes & Instances).
  unfold call_owner, generation_component, D.episode_at, D.instance_of.
  rewrite Parent, Child. cbn [D.then_check D.handler_owner option_map]. now rewrite Episodes, Instances.
Qed.

Theorem provider_scope_resolves_provider_projection_owner before after caller work child service provider pins :
  D.next before (D.ProviderCall caller work child service provider pins) = Some after ->
  (let? owner := (call_owner after child) in generation_component after owner) =
  generation_component before provider.
Proof.
  intros Provider. apply D.provider_call_admits_exact_provider_view in Provider
    as (scope & episode & _ & _ & _ & _ & _ & _ & _ & Child & Episodes & Instances).
  unfold call_owner, generation_component, D.episode_at, D.instance_of.
  rewrite Child. cbn [D.then_check D.handler_owner option_map]. now rewrite Episodes, Instances.
Qed.

End CapabilityProjection.
