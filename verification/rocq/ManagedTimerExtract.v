(** Use one extraction for both invocation and managed timer receipt drivers. *)
Require InvocationReplay ManagedTimerReplay.
From Stdlib Require Extraction ExtrOcamlBasic ExtrOcamlNatInt.
Extraction Language OCaml.
Set Extraction Output Directory ".".
Extraction "invocation_reference.ml"
  InvocationReplay.Checker.start
  InvocationReplay.Checker.replay_one
  ManagedTimerReplay.TimerReplay.initial
  ManagedTimerReplay.TimerReplay.replay_one.
