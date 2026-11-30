From Stdlib Require Import Extraction ExtrOcamlBasic ExtrOcamlNatInt.
Require Import LayeredValue.

Extraction Language OCaml.
Extraction "layered_value_reference.ml" ValueLayer.observe_layer_wire.
