(** A direct executable instance of the pinned FIFO admission relation. *)
From Stdlib Require Import List PeanoNat.
From Cordis Require Import Calculus.
From CordisErr Require Import Queue.
Require Import Extract.
Import ListNotations.

Definition RQState := @QState nat reference_service nat.
Definition RQLabel := @QLabel nat.

Definition rqinit : RQState := @qinit nat reference_service nat.
Definition rqstep (component : nat -> RComponent) (s : RQState) (l : RQLabel) :=
  qstep Nat.eq_dec reference_service component (fun _ => true) s l.
Definition rqcore (s : RQState) : RState := core reference_service s.
Definition rqpending (s : RQState) := queue reference_service s.
Definition rqcore_label (s : RQState) (l : RQLabel) := qcore_label reference_service s l.
Definition rqnext_ticket (s : RQState) := ticket reference_service s.

Definition rqenabled (component : nat -> RComponent) (s : RQState) : list RQLabel :=
  filter (fun l => match rqstep component s l with Some _ => true | None => false end)
    (QAdmit :: map (@QCore nat) (rlabels (rqcore s))).

From Stdlib Require Extraction ExtrOcamlBasic ExtrOcamlNatInt.
Extraction Language OCaml.
Set Extraction Output Directory ".".
Extraction "queue_reference.ml"
  rqinit rqstep rqcore rqpending rqcore_label rqnext_ticket rqenabled
  rdone rfail rspawn rput rprovide rcomponent next.
