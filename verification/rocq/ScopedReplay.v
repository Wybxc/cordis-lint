(** Executable projections of the token-owned and token-erased service
    instances of upstream [Scoped.kstep]. Both use the admitted finite rows. *)
From Stdlib Require Import List PeanoNat.
From Cordis Require Import Calculus.
From CordisKeys Require Import Scoped.
Require Import Extract ScopedExtract ScopedSpawnConfluence.

Definition RKAbstractState := @State RKKey contrib_service RKInst.

Definition rkeinit : RKAbstractState := @init RKKey contrib_service RKInst.
Definition rkestep rows (s : RKAbstractState) (label : RLabel) :=
  Scoped.kstep Nat.eq_dec contrib_service (rkabstract_table rows) s label.

Definition rkenabled_rows rows := rkenabled (rktable rows).
Definition rkbinding_rows rows := rkbindings (Σ := reference_service) (fun data => data) (rktable rows).
Definition rkexport_rows rows := rkexports (rktable rows).
Definition rkeenabled rows := rkenabled (rkabstract_table rows).
Definition rkebinding_rows rows := rkbindings (Σ := contrib_service) (fun data => data) (rkabstract_table rows).
Definition rkeexport_rows rows := rkexports (rkabstract_table rows).

From Stdlib Require Extraction ExtrOcamlBasic ExtrOcamlNatInt.
Extraction Language OCaml.
Set Extraction Output Directory ".".
Extraction "scoped_reference.ml"
  rkinit rkstep rktable rkenabled_rows rkfibers rkscope_metadata rkbinding_rows rkexport_rows
  rkeinit rkestep rkeenabled rkebinding_rows rkeexport_rows
  rkcertificate rknospawn rk_child_globals_inherited next erase.
