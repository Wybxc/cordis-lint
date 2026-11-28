(* Decode trusted numeric observations. The extracted checker makes every decision. *)
open Direct_reference.DirectReplay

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

let command = function
  | ["declare"; component; budget; deps; provisions; children] ->
      Declare (nat component, {
        max_effects = nat budget;
        requirements = csv dependency deps;
        provisions = csv provision provisions;
        children = csv nat children;
      })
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
  | ["route"; request; caller; service; dispatch; observed; generation] ->
      Route (nat request, optional nat caller, nat service, mode dispatch,
        result observed, optional nat generation)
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

let () =
  let state = ref initial in
  try
    while true do
      let line = String.trim (read_line ()) in
      if line <> "" then begin
        let accepted, next = replay_one !state (command (String.split_on_char ' ' line)) in
        state := next;
        Printf.printf "{\"accepted\":%b}\n%!" accepted
      end
    done
  with End_of_file -> ()
