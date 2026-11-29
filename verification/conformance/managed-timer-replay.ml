(* The timer envelope shares the invocation snapshot and action decoder. *)
open Invocation_reference
open Invocation_wire
open TimerReplay

let command = function
  | ["timer"; timer; owner; "once"] -> Register (nat timer, nat owner, TimerOnce)
  | ["timer"; timer; owner; "interval"] -> Register (nat timer, nat owner, TimerPeriodic)
  | "deliver" :: timer :: snapshot ->
      (match Invocation_wire.command ("admit" :: snapshot) with
       | Checker.AdmitCaptured (call, Some view) -> Deliver (nat timer, call, view)
       | _ -> invalid_arg "expected a captured timer invocation")
  | ["cancel"; timer] -> Cancel (nat timer)
  | ["release"; timer; leaked] -> Release (nat timer, ready leaked)
  | words -> Invocation (Invocation_wire.command words)

let () = Invocation_wire.replay initial replay_one command
