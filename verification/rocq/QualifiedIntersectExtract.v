(** Extract native Intersect and the generic pending reducer for the driver. *)
Require QualifiedIntersectExamples PendingIntersectAttachment.
From Stdlib Require Extraction ExtrOcamlBasic ExtrOcamlNatInt.
Extraction Language OCaml.
Set Extraction Output Directory ".".
Extraction "qualified_intersect_reference.ml"
  QualifiedIntersectExamples.QualifiedExample.capture_from_two_providers
  PendingIntersectAttachment.PendingIntersect.step
  PendingIntersectAttachment.PendingIntersect.has_child_edge
  PendingIntersectAttachment.PendingIntersect.has_capture
  PendingIntersectAttachment.PendingIntersect.member.
