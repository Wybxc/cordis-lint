(* Decode trusted numeric observations. The extracted checker makes every decision. *)
open Joint_reference
open DirectReplay

let nat word =
  let value = int_of_string word in
  if value < 0 then invalid_arg ("negative lifecycle identifier " ^ word);
  value

let boolean = function
  | "0" -> false
  | "1" -> true
  | word -> invalid_arg ("invalid lifecycle flag " ^ word)

let csv parse word =
  if word = "-" then [] else List.map parse (String.split_on_char ',' word)

let optional parse = function
  | "-" -> None
  | word -> Some (parse word)

let mode = function
  | "selection" -> Selection
  | "broadcast" -> Broadcast
  | word -> invalid_arg ("unknown routing mode " ^ word)

let result = function
  | "value" -> RouteValue
  | "absent" -> RouteAbsent
  | "conflict" -> RouteConflict
  | word -> invalid_arg ("unknown routing result " ^ word)

let pair word =
  match String.split_on_char ':' word with
  | [service; generation] -> (nat service, nat generation)
  | _ -> invalid_arg ("invalid binding " ^ word)

let dependency word =
  match String.split_on_char ':' word with
  | [service; local; optional] ->
      { service = nat service; local = boolean local; optional = boolean optional }
  | _ -> invalid_arg ("invalid dependency " ^ word)

let provision word =
  match String.split_on_char ':' word with
  | [service; "-1"] -> (nat service, None)
  | [service; priority] -> (nat service, Some (nat priority))
  | _ -> invalid_arg ("invalid provision " ^ word)

let kind = function
  | "0" -> Registry
  | "1" -> Data
  | "2" -> Synchronous
  | "3" -> Startup
  | word -> invalid_arg ("unknown journal entry kind " ^ word)

let asynchronous = function
  | "sync" -> false
  | "async" -> true
  | word -> invalid_arg ("unknown provision mode " ^ word)

let lifecycle_command = function
  | ["root"; instance; component; root] -> Root (nat instance, nat component, nat root)
  | ["request"; instance; "restart"] -> Request (nat instance, Restart)
  | ["request"; instance; "dispose"] -> Request (nat instance, Dispose)
  | ["begin"; instance; generation; view] -> Begin (nat instance, nat generation, csv pair view)
  | ["effect"; generation] -> Effect (nat generation)
  | ["effect-end"; generation; successful] -> EffectEnd (nat generation, boolean successful)
  | ["provide"; generation; service; mode] ->
      Provide (nat generation, nat service, asynchronous mode)
  | ["spawn"; generation; instance; component; slot] ->
      Spawn (nat generation, nat instance, nat component, nat slot)
  | ["own"; generation; token; code; binding; position; priority] ->
      Own (nat generation, nat token, {
        kind = kind code;
        binding = optional pair binding;
        position = optional nat position;
        priority = optional nat priority;
      })
  | ["fault"; generation] -> Fault (nat generation)
  | ["starting"; generation] -> StartingEvent (nat generation)
  | ["startup-done"; generation] -> StartupDone (nat generation)
  | ["publish"; generation] -> Publish (nat generation)
  | ["close"; generation; ids] -> Close (nat generation, csv nat ids)
  | ["select"; request; position; observed; registrations] ->
      Select (nat request, nat position, result observed, csv nat registrations)
  | ["call"; request; id; owner; registry; registration; pins] ->
      CallEvent (nat request, nat id, nat owner, nat registry, nat registration, csv nat pins)
  | ["route-end"; request; successful] -> RouteEnd (nat request, boolean successful)
  | ["routing-complete"] -> RoutingComplete
  | ["ack"; id] -> Ack (nat id)
  | ["clean"; generation] -> Clean (nat generation)
  | ["claim"; generation; token] -> Claim (nat generation, nat token)
  | ["undo"; generation; token] -> Undo (nat generation, nat token)
  | ["finish"; generation] -> Finish (nat generation)
  | ["remove"; instance] -> Remove (nat instance)
  | words -> invalid_arg ("unknown lifecycle command " ^ String.concat " " words)

let reason = function
  | "body" -> Invocation.BodyEnded
  | "signal" -> Invocation.SignalRevoked
  | "projection" -> Invocation.ProjectionRefused
  | word -> invalid_arg ("unknown cleanup reason " ^ word)

let local_action = function
  | ["call-start"; ticket; service; generation] ->
      Invocation.StartCall (nat service, nat generation, nat ticket)
  | ["operation-start"; ticket] -> Invocation.StartTracked (nat ticket)
  | ["operation-finish"; ticket] -> Invocation.FinishWork (nat ticket)
  | ["reserve"; resource; ticket] -> Invocation.ReserveResource (nat resource, nat ticket)
  | ["acquired"; ticket] -> Invocation.AcquisitionSucceeded (nat ticket)
  | ["refused"; ticket] -> Invocation.AcquisitionRefused (nat ticket)
  | ["claim"; ticket; cause] -> Invocation.ClaimCleanup (nat ticket, reason cause)
  | ["released"; ticket] -> Invocation.FinishCleanup (nat ticket, false)
  | ["leaked"; ticket] -> Invocation.FinishCleanup (nat ticket, true)
  | ["signal"] -> Invocation.Signal
  | ["body-end"] -> Invocation.BodyFinished
  | ["scope-closed"] -> Invocation.Acknowledge
  | words -> invalid_arg ("unknown local invocation action " ^ String.concat " " words)

let ticket_action = function
  | "start" -> JointReplay.TicketStarted
  | "acquired" -> JointReplay.TicketAcquired
  | "refused" -> JointReplay.TicketRefused
  | "prepared" -> JointReplay.TicketPrepared
  | "claim" -> JointReplay.TicketClaimed
  | "released" -> JointReplay.TicketReleased
  | "leaked" -> JointReplay.TicketLeaked
  | word -> invalid_arg ("unknown startup ticket action " ^ word)

let command = function
  | ["joint-complete"] -> JointReplay.JointComplete
  | ["declare"; component; budget; deps; provisions; children; resources] ->
      JointReplay.Declare (nat component, {
        max_effects = nat budget;
        requirements = csv dependency deps;
        provisions = csv provision provisions;
        children = csv nat children;
      }, csv nat resources)
  | ["route"; request; caller; work; service; dispatch; observed; generation] ->
      JointReplay.Route (nat request, optional nat caller, optional nat work,
        nat service, mode dispatch, result observed, optional nat generation)
  | "invocation" :: id :: action -> JointReplay.Local (nat id, local_action action)
  | ["startup"; generation; ticket; action] ->
      JointReplay.StartupEvent (nat generation, nat ticket, ticket_action action)
  | words -> JointReplay.Lifecycle (lifecycle_command words)

let () =
  let state = ref JointReplay.initial in
  try
    while true do
      let line = String.trim (read_line ()) in
      if line <> "" then begin
        let accepted, next = JointReplay.replay_one !state (command (String.split_on_char ' ' line)) in
        state := next;
        Printf.printf "{\"accepted\":%b}\n%!" accepted
      end
    done
  with End_of_file -> ()
