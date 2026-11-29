(* Replay the invocation lifetime checker over the shared receipt transport. *)
open Invocation_reference

let () = Invocation_wire.replay Checker.start Checker.replay_one Invocation_wire.command
