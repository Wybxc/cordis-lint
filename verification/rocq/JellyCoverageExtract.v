From Stdlib Require Import Extraction ExtrOcamlBasic ExtrOcamlNatInt.
Require JellyCoverageCertificate JellyHandoffDecision.

Extraction "jelly_coverage_reference.ml"
  JellyCoverageCertificate.CoverageCertificate.audit_completed_adapter
  JellyHandoffDecision.HandoffDecision.decide.
