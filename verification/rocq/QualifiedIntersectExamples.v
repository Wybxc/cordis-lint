(** Two providers at one ambient priority have different physical keys. *)
From Stdlib Require Import List PeanoNat.
From Cordis Require Import Service Calculus Services.Registry Ext.Intersect.
Require QualifiedIntersectCapture.
Import ListNotations.

Module QualifiedExample.
Module Q := QualifiedIntersectCapture.QualifiedIntersect.
Module D := Q.D.
Module J := Q.J.
Module RC := Q.RC.

Definition Sigma := Registry nat nat Nat.eq_dec.

Inductive Component :=
| Provider (key : Q.Key)
| ReactionOwner
| Attachment (captured : list Q.Key).

Definition native_table (c : Component) : @IComponent Q.Key Sigma Component (list Q.Key) :=
  match c with
  | Provider key => mkI Sigma [] [key] (PProvide (Σ := Sigma) key (fun _ => None) PDone) []
  | ReactionOwner => mkI Sigma [] [] PDone [Attachment]
  | Attachment capture => mkI Sigma capture [] PDone []
  end.

Definition core (label : @Label Component) : @ILabel Component (list Q.Key) := ICore label.
Definition native_boot first second :=
  irun Q.key_eq Sigma native_table (@init Q.Key Sigma Component)
    (map core [OInsert (Provider first); OInsert (Provider second); OInsert ReactionOwner;
       LBegin 0; LStep 0; LStep 0;
       LBegin 1; LStep 1; LStep 1;
       LBegin 2; LStep 2]).

(** Runnable restricted bridge input for a concrete two-provider anchor.
    The native PID clock is independent of the direct generation identifier. *)
Definition capture_from_two_providers lane first second reported selected : option (@View Q.Key) :=
  let left := (lane, first) in
  let right := (lane, second) in
  D.then_check (native_boot left right) (fun before =>
    option_map snd (Q.check_frozen_reaction Sigma native_table before
      [Q.provision left 0 3; Q.provision right 1 4] 2 0 reported reported selected)).

Fixpoint direct_run s word :=
  match word with
  | [] => Some s
  | command :: rest => D.then_check (RC.next s command) (fun next => direct_run next rest)
  end.
Definition lifecycle event := RC.Ordinary (J.Lifecycle event).
Definition declare component row := RC.Ordinary (J.Declare component row []).
Definition provider_start instance provider slot lane :=
  map lifecycle [D.Root instance 0 slot; D.Begin instance provider []; D.Effect provider;
    D.Provide provider lane false; D.EffectEnd provider true; D.Publish provider].

Definition direct_boot lane first second :=
  direct_run RC.initial
    ([declare 0 (D.declaration 1 [] [(lane, Some 50)] []);
      declare 2 (D.declaration 0 [D.dependency lane false false] [] []);
      RC.DeclareReactions (J.Declare 1 (D.declaration 0 [] [] []) [])
        [RC.make_edge 2 lane None];
      lifecycle (D.Root 0 1 0); lifecycle (D.Begin 0 0 []); lifecycle (D.Publish 0)] ++
    provider_start 1 first 1 lane ++ provider_start 2 second 2 lane).

Definition direct_capture s lane nominated :=
  D.then_check (direct_run s
    [RC.AttachReaction 0 nominated lane 0 2 3; lifecycle (D.Begin 3 12 [(lane, nominated)])])
    (fun begun => option_map D.view (D.episode_at (RC.direct begun) 12)).

Example tied_direct_lane_exposes_two_distinct_native_captures :
  match direct_boot 7 21 22 with
  | None => False
  | Some direct =>
      D.select_export (RC.direct direct) 7 = None /\
      RC.exported_binding (RC.direct direct) 21 7 = true /\
      RC.exported_binding (RC.direct direct) 22 7 = true /\
      D.then_check (direct_capture direct 7 21) (fun view =>
        capture_from_two_providers 7 21 22 view (7, 21)) = Some [((7, 21), 3)] /\
      D.then_check (direct_capture direct 7 22) (fun view =>
        capture_from_two_providers 7 21 22 view (7, 22)) = Some [((7, 22), 4)]
  end.
Proof. vm_compute. repeat split; reflexivity. Qed.

Example substituting_other_live_provider_is_refused :
  capture_from_two_providers 7 21 22 [(7, 21)] (7, 22) = None.
Proof. vm_compute. reflexivity. Qed.

Print Assumptions tied_direct_lane_exposes_two_distinct_native_captures.
Print Assumptions substituting_other_live_provider_is_refused.
End QualifiedExample.
