(** The catalog stores one immutable, already flattened entry per imported
    logical service. A source is an existing realm; attenuation is by exact
    access handle. The runtime keeps the physical lane in captured views. *)
From Stdlib Require Import List Bool PeanoNat Arith.
Require DirectLifecycle PublishedObservation.
Import ListNotations.

Module RealmModel.
Module D := DirectLifecycle.DirectReplay.
Module B := PublishedObservation.SealedReads.
Local Notation "'let?' x ':=' value 'in' body" :=
  (D.then_check value (fun x => body))
  (at level 10, x name, value at level 100, body at level 200).

Definition Lane := (nat * nat)%type.
Definition Allowance := option (list nat).
Record Entry := entry { lane : Lane; allowed : Allowance }.
Definition Realm := D.Map Entry.
Definition Catalog := D.Map Realm.
Record Import := import { service : nat; from : nat; narrow : Allowance }.

Definition allows rights handle :=
  match rights with None => true | Some handles => D.member handle handles end.

Definition resolve_unchecked (catalog : Catalog) context protocol :=
  let? realm := (D.get catalog context) in
  Some (match D.get realm protocol with
   | Some imported => imported
   | None => entry (context, protocol) None
   end).

Definition resolve (logical : nat -> option nat) catalog context handle :=
  let? protocol := (logical handle) in
  let? location := (resolve_unchecked catalog context protocol) in
  D.guarded (allows (allowed location) handle) (lane location).

Definition export (catalog : Catalog) context protocol :=
  let? realm := (D.get catalog context) in
  D.guarded (negb (D.has realm protocol)) (context, protocol).
Definition private_lane (context protocol : nat) : Lane := (context, protocol).

Definition restrict logical protocol inherited requested : option Allowance :=
  match requested with
  | None => Some inherited
  | Some handles =>
      D.guarded (D.unique_ids handles && forallb (fun handle =>
        match logical handle with
        | Some p => Nat.eqb p protocol && allows inherited handle
        | None => false
        end) handles) (Some handles)
  end.

Theorem checked_restriction_cannot_widen logical protocol inherited expected actual :
  restrict logical protocol inherited expected = Some actual ->
  forall handle, allows actual handle = true -> allows inherited handle = true.
Proof.
  destruct expected as [handles|]; cbn [restrict].
  - intros Checked handle Allowed. apply D.guarded_accept in Checked as [Valid ->].
    apply andb_true_iff in Valid as [_ Good]. cbn [allows] in Allowed.
    apply D.member_spec in Allowed. rewrite forallb_forall in Good. specialize (Good handle Allowed).
    destruct (logical handle); [|discriminate]. now apply andb_true_iff in Good as [_ Good].
  - intros [= <-]. auto.
Qed.

Definition flatten_one logical catalog row :=
  let? origin := (resolve_unchecked catalog (from row) (service row)) in
  let? rights := (restrict logical (service row) (allowed origin) (narrow row)) in
  Some (entry (lane origin) rights).

Fixpoint flatten logical catalog rows : option Realm :=
  match rows with
  | [] => Some []
  | row :: rest =>
      let? actual := (flatten_one logical catalog row) in
      let? later := (flatten logical catalog rest) in
      Some ((service row, actual) :: later)
  end.

Definition introduce logical catalog context rows :=
  if negb (D.has catalog context) && D.unique_ids (map service rows) then
    let? realm := (flatten logical catalog rows) in
    Some (D.put catalog context realm)
  else None.

Lemma introduced_realm_is_fresh logical catalog after context rows :
  introduce logical catalog context rows = Some after ->
  exists flat, D.get catalog context = None /\ flatten logical catalog rows = Some flat /\
  after = D.put catalog context flat.
Proof.
  unfold introduce. destruct (negb (D.has catalog context) && D.unique_ids (map service rows))
    eqn:Valid; [|discriminate].
  destruct (flatten logical catalog rows) as [flat|] eqn:Flat; [|discriminate].
  cbn [D.then_check]. intros [= <-].
  apply andb_true_iff in Valid as [Fresh _]. apply negb_true_iff in Fresh.
  unfold D.has in Fresh. destruct (D.get catalog context) eqn:Present in Fresh; [discriminate|].
  exists flat; auto.
Qed.

Theorem new_realm_preserves_every_prior_resolution logical catalog after context rows prior protocol handle :
  introduce logical catalog context rows = Some after ->
  D.has catalog prior = true ->
  resolve_unchecked after prior protocol = resolve_unchecked catalog prior protocol /\
  resolve logical after prior handle = resolve logical catalog prior handle /\
  export after prior protocol = export catalog prior protocol.
Proof.
  intros Added Known. apply introduced_realm_is_fresh in Added as (flat & Fresh & _ & ->).
  assert (Other : prior <> context) by (intros ->; unfold D.has in Known; now rewrite Fresh in Known).
  unfold resolve_unchecked at 1. rewrite B.get_put_other by exact Other.
  split; [reflexivity|]. unfold resolve, export, resolve_unchecked. now rewrite !B.get_put_other by exact Other.
Qed.

Lemma listed_flat_import_has_source logical catalog rows flat protocol item :
  flatten logical catalog rows = Some flat -> In (protocol, item) flat ->
  exists row source,
    In row rows /\ service row = protocol /\
    resolve_unchecked catalog (from row) protocol = Some source /\
    lane item = lane source /\
    (forall handle, allows (allowed item) handle = true -> allows (allowed source) handle = true).
Proof.
  revert flat. induction rows as [|row rest IH]; intros flat; cbn [flatten].
  - intros [= <-]. contradiction.
  - destruct (flatten_one logical catalog row) as [located|] eqn:Located; [|discriminate].
    cbn [D.then_check]. destruct (flatten logical catalog rest) as [later|]; [|discriminate].
    cbn [D.then_check]. intros [= <-] [Eq|Other].
    + injection Eq as <- <-. unfold flatten_one in Located.
      destruct (resolve_unchecked catalog (from row) (service row)) as [source|] eqn:Source in Located;
        [|discriminate]. cbn [D.then_check] in Located.
      destruct (restrict logical (service row) (allowed source) (narrow row)) as [rights|] eqn:Restricted in Located;
        [|discriminate]. cbn [D.then_check] in Located. injection Located as <-.
      exists row, source. repeat split; try assumption; try reflexivity; [now left|].
      exact (checked_restriction_cannot_widen _ _ _ _ _ Restricted).
    + destruct (IH _ eq_refl Other) as (request & source & Present & Key & Resolved & Same & Less).
      exists request, source. split; [now right|]. repeat split; assumption.
Qed.

Theorem imported_access_keeps_lane_and_never_enlarges_source logical catalog after context rows protocol item :
  introduce logical catalog context rows = Some after ->
  (exists local, D.get after context = Some local /\ D.get local protocol = Some item) ->
  exists row source,
    In row rows /\ service row = protocol /\ resolve_unchecked catalog (from row) protocol = Some source /\
    lane item = lane source /\
    (forall handle, allows (allowed item) handle = true -> allows (allowed source) handle = true).
Proof.
  intros Added (local & RealmAt & Imported).
  apply introduced_realm_is_fresh in Added as (flat & _ & Flat & ->).
  rewrite D.get_put_same in RealmAt. injection RealmAt as ->.
  apply D.get_recorded in Imported.
  exact (listed_flat_import_has_source _ _ _ _ _ _ Flat Imported).
Qed.

Definition OwnOrigin (catalog : Catalog) := forall context protocol item,
  resolve_unchecked catalog context protocol = Some item ->
  snd (lane item) = protocol /\ exists owner,
    D.get catalog (fst (lane item)) = Some owner /\ D.get owner protocol = None.

Theorem introduction_preserves_canonical_owned_origins logical catalog after context rows :
  introduce logical catalog context rows = Some after -> OwnOrigin catalog -> OwnOrigin after.
Proof.
  intros Added Canonical realm protocol item Resolved.
  pose proof (introduced_realm_is_fresh _ _ _ _ _ Added) as (flat & Fresh & Flat & ->).
  destruct (Nat.eq_dec realm context) as [->|Other].
  - unfold resolve_unchecked in Resolved. rewrite D.get_put_same in Resolved. cbn [D.then_check] in Resolved.
    destruct (D.get flat protocol) as [imported|] eqn:Imported in Resolved; injection Resolved as <-.
    + apply D.get_recorded in Imported.
      destruct (listed_flat_import_has_source _ _ _ _ _ _ Flat Imported) as (? & source & _ & _ & Source & Same & _).
      destruct (Canonical _ _ _ Source) as (Key & owner & At & Own).
      rewrite Same. split; [exact Key|]. exists owner; split; [|exact Own].
      rewrite B.get_put_other; [exact At|intros Equal; now rewrite Equal, Fresh in At].
    + split; [reflexivity|]. exists flat. cbn [lane fst]. now rewrite D.get_put_same.
  - unfold resolve_unchecked in Resolved. rewrite B.get_put_other in Resolved by exact Other.
    destruct (Canonical _ _ _ Resolved) as (Key & owner & At & Own).
    split; [exact Key|]. exists owner. split; [|exact Own].
    rewrite B.get_put_other; [exact At|intros Equal; now rewrite Equal, Fresh in At].
Qed.

Inductive Admitted (logical : nat -> option nat) : Catalog -> Prop :=
| admitted_empty : Admitted logical []
| admitted_next before after context rows :
    Admitted logical before -> introduce logical before context rows = Some after -> Admitted logical after.

Theorem flattened_catalog_routes_only_to_existing_owned_lanes logical catalog :
  Admitted logical catalog -> OwnOrigin catalog.
Proof.
  induction 1.
  - intros ? ? ? Impossible; discriminate.
  - eapply introduction_preserves_canonical_owned_origins; eassumption.
Qed.

Theorem imported_lane_cannot_be_shadow_exported catalog context service item :
  (exists local, D.get catalog context = Some local /\ D.get local service = Some item) ->
  export catalog context service = None.
Proof.
  intros (local & At & Imported). unfold export.
  change (@D.get Realm catalog context = Some local) in At. rewrite At. cbn [D.then_check].
  unfold D.has. now rewrite Imported.
Qed.

Theorem imported_shared_lane_is_disjoint_from_the_private_own_lane logical catalog context protocol item :
  Admitted logical catalog ->
  (exists local, D.get catalog context = Some local /\ D.get local protocol = Some item) ->
  lane item <> private_lane context protocol.
Proof.
  intros AdmittedCatalog (local & Realm & Imported) SameLane.
  pose proof (flattened_catalog_routes_only_to_existing_owned_lanes _ _ AdmittedCatalog) as Origins.
  assert (Resolved : resolve_unchecked catalog context protocol = Some item).
  { unfold resolve_unchecked. change (@D.get RealmModel.Realm catalog context = Some local) in Realm.
    rewrite Realm. cbn [D.then_check]. now rewrite Imported. }
  destruct (Origins _ _ _ Resolved) as (_ & owner & At & NotImported).
  rewrite SameLane in At. cbn [private_lane fst] in At.
  assert (owner = local) by congruence. subst owner. congruence.
Qed.

End RealmModel.
Print Assumptions RealmModel.checked_restriction_cannot_widen.
Print Assumptions RealmModel.new_realm_preserves_every_prior_resolution.
Print Assumptions RealmModel.imported_access_keeps_lane_and_never_enlarges_source.
Print Assumptions RealmModel.flattened_catalog_routes_only_to_existing_owned_lanes.
Print Assumptions RealmModel.imported_lane_cannot_be_shadow_exported.
Print Assumptions RealmModel.imported_shared_lane_is_disjoint_from_the_private_own_lane.
