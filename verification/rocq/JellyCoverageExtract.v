From Stdlib Require Import Extraction ExtrOcamlBasic ExtrOcamlNatInt.
Require JellyCoverageCertificate.

Extraction "jelly_coverage_reference.ml"
  JellyCoverageCertificate.CoverageCertificate.audit_adapter.
