(** Extract the native two-provider seam used by the sealed reaction fixture. *)
Require QualifiedIntersectExamples.
From Stdlib Require Extraction ExtrOcamlBasic ExtrOcamlNatInt.
Extraction Language OCaml.
Set Extraction Output Directory ".".
Extraction "qualified_intersect_reference.ml"
  QualifiedIntersectExamples.QualifiedExample.capture_from_two_providers.
