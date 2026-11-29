(* The native transport only decodes interned commands and prints Rocq's reply. *)
open Invocation_reference
open Invocation
open Checker

let nat word =
  let value = int_of_string word in
  if value < 0 then invalid_arg ("negative invocation identifier " ^ word);
  value

let fields parse word =
  if word = "-" then [] else List.map parse (String.split_on_char ',' word)

let binding word =
  match String.split_on_char ':' word with
  | [service; generation] -> (nat service, nat generation)
  | _ -> invalid_arg ("expected service:generation, got " ^ word)

let ready = function
  | "0" -> false
  | "1" -> true
  | word -> invalid_arg ("expected 0 or 1 for base teardown, got " ^ word)

let reason = function
  | "body" -> BodyEnded
  | "signal" -> SignalRevoked
  | "projection" -> ProjectionRefused
  | word -> invalid_arg ("unknown cleanup reason " ^ word)

let event invocation action = InvocationEvent (nat invocation, action)

let command = function
  | ["publish"; generation] -> Publish (nat generation)
  | ["close"; generation] -> Close (nat generation)
  | ["dispose"; generation; base_ready] -> Dispose (nat generation, ready base_ready)
  | ["admit"; invocation; "-"] -> AdmitCaptured (nat invocation, None)
  | ["admit"; invocation; owner; registry; view; ancestors; resources] ->
      AdmitCaptured (nat invocation, Some {
        owner_generation = nat owner;
        registry_generation = nat registry;
        provider_view = fields binding view;
        ancestor_generations = fields nat ancestors;
        permitted_resources = fields nat resources;
      })
  | ["call-start"; invocation; ticket; service; generation] ->
      event invocation (StartCall (nat service, nat generation, nat ticket))
  | ["operation-start"; invocation; ticket] -> event invocation (StartTracked (nat ticket))
  | ["operation-finish"; invocation; ticket] -> event invocation (FinishWork (nat ticket))
  | ["reserve"; invocation; resource; ticket] -> event invocation (ReserveResource (nat resource, nat ticket))
  | ["acquired"; invocation; ticket] -> event invocation (AcquisitionSucceeded (nat ticket))
  | ["refused"; invocation; ticket] -> event invocation (AcquisitionRefused (nat ticket))
  | ["claim"; invocation; ticket; cause] -> event invocation (ClaimCleanup (nat ticket, reason cause))
  | ["released"; invocation; ticket] -> event invocation (FinishCleanup (nat ticket, false))
  | ["leaked"; invocation; ticket] -> event invocation (FinishCleanup (nat ticket, true))
  | ["signal"; invocation] -> event invocation Signal
  | ["body-end"; invocation] -> event invocation BodyFinished
  | ["ack"; invocation] -> event invocation Acknowledge
  | words -> invalid_arg ("unknown invocation command " ^ String.concat " " words)

let replay initial step decode =
  let state = ref initial in
  try
    while true do
      let line = String.trim (read_line ()) in
      if line <> "" then begin
        let accepted, next = step !state (decode (String.split_on_char ' ' line)) in
        state := next;
        Printf.printf "{\"accepted\":%b}\n%!" accepted
      end
    done
  with End_of_file -> ()
