(* A process-local, deterministic adapter for the extracted Rocq model.
   All protocol fields use non-negative, interned integer IDs and spaces. *)
open Reference

let fields line = String.split_on_char ' ' line
let integer word =
  let n = int_of_string word in
  if n < 0 then invalid_arg "negative protocol identifier";
  n
let ints word =
  if word = "-" then [] else List.map integer (String.split_on_char ',' word)

let pair word =
  match String.split_on_char ':' word with
  | [ x; y ] -> (integer x, integer y)
  | _ -> invalid_arg ("invalid pair " ^ word)
let pairs word =
  if word = "-" then [] else List.map pair (String.split_on_char ',' word)

let parse_op = function
  | [ "provide"; k; initial ] -> RecordProvide (integer k, pairs initial)
  | [ ("put" | "acquire" as kind); k; slot; priority; value ] ->
      RecordContribute (integer k, (kind = "acquire", (integer slot, (integer priority, integer value))))
  | [ "spawn"; c ] -> RecordSpawn (integer c)
  | [ "fail" ] -> RecordFail
  | op -> invalid_arg ("invalid instruction " ^ String.concat " " op)

let world_answers word =
  let answer field =
    match String.split_on_char ':' field with
    | [ request; "none" ] -> (integer request, None)
    | [ request; value ] -> (integer request, Some (integer value))
    | _ -> invalid_arg ("invalid world answer " ^ field)
  in
  if word = "-" then [] else List.map answer (String.split_on_char ',' word)

let rec prepared_program bindings = function
  | [] -> radone
  | instruction :: rest ->
      let tail () = prepared_program bindings rest in
      (match instruction with
       | [ "read"; request; binding ] ->
           raread (integer request) (fun reply ->
             prepared_program ((integer binding, reply) :: bindings) rest)
       | [ "provide"; key; initial ] ->
           raprovide (integer key) (pairs initial) (tail ())
       | [ "put"; key; slot; priority; value ] ->
           raput (integer key) (integer slot) (integer priority) (integer value) (tail ())
       | [ "put-read"; key; slot; priority; binding ] ->
           let value = List.assoc (integer binding) bindings in
           raput (integer key) (integer slot) (integer priority) value (tail ())
       | [ "spawn"; component ] -> raspawn (integer component) (tail ())
       | [ "fail" ] -> rafail
       | _ -> invalid_arg ("invalid prepared instruction " ^ String.concat " " instruction))

let parse_label = function
  | [ "install"; c ] -> OInsert (integer c)
  | [ "dispose"; n ] -> ODispose (integer n)
  | [ "reset"; n ] -> OReset (integer n)
  | [ "restart"; n ] -> ORestart (integer n)
  | [ "react"; n; i ] -> OReact (integer n, integer i)
  | [ "begin"; n ] -> LBegin (integer n)
  | [ "step"; n ] -> LStep (integer n)
  | [ "divert"; n ] -> LDivert (integer n)
  | [ "leave"; n ] -> LLeave (integer n)
  | [ "undo"; n ] -> LUndo (integer n)
  | [ "retire-child"; n ] -> LRetireChild (integer n)
  | [ "unloaded"; n ] -> LUnloaded (integer n)
  | [ "remove"; n ] -> LRemove (integer n)
  | label -> invalid_arg ("invalid label " ^ String.concat " " label)

let encode_label = function
  | LBegin n -> Printf.sprintf "[\"begin\",%d]" n
  | LStep n -> Printf.sprintf "[\"step\",%d]" n
  | LDivert n -> Printf.sprintf "[\"divert\",%d]" n
  | LLeave n -> Printf.sprintf "[\"leave\",%d]" n
  | LUndo n -> Printf.sprintf "[\"undo\",%d]" n
  | LRetireChild n -> Printf.sprintf "[\"retire-child\",%d]" n
  | LUnloaded n -> Printf.sprintf "[\"unloaded\",%d]" n
  | LRemove n -> Printf.sprintf "[\"remove\",%d]" n
  | _ -> invalid_arg "expected lifecycle label"

let encode_list f xs = "[" ^ String.concat "," (List.map f xs) ^ "]"
let encode_parent = function Some n -> string_of_int n | None -> "null"
let encode_pair (k, p) = Printf.sprintf "[%d,%d]" k p
let encode_undo (((u, a), b), c) = Printf.sprintf "[%d,%d,%d,%d]" u a b c
let encode_view = encode_list encode_pair
let encode_history = function Some view -> encode_view view | None -> "null"
let encode_fiber (((((((((n, c), p), l), disposed), error), view), undo), optional), history) =
  Printf.sprintf "[%d,%d,%s,%d,%b,%d,%s,%s,%s,%s]"
    n c (encode_parent p) l disposed error (encode_view view)
    (encode_list encode_undo undo) (encode_list string_of_int optional) (encode_history history)
let encode_entry ((tag, slot), (priority, value)) =
  Printf.sprintf "[%d,%d,%d,%d]" tag slot priority value
let encode_observation ((slot, kind), value) = Printf.sprintf "[%d,%d,%d]" slot kind value
let encode_binding (((((k, n), p), visible), entries), slots) =
  Printf.sprintf "[%d,%d,%d,%b,%s,%s]" k n p visible
    (encode_list encode_entry entries) (encode_list encode_observation slots)

type model = Core | Optional | Intersection | Superseded | ViewScopedFailures | Resource | PreparedReads

let main () =
  let core_components = Hashtbl.create 16 in
  let opt_components = Hashtbl.create 16 in
  let intersection_components = Hashtbl.create 16 in
  let core_component id = Hashtbl.find core_components id in
  let opt_component id = Hashtbl.find opt_components id in
  let intersection_component id = Hashtbl.find intersection_components id in
  let keys = ref [] in
  let model = ref Core in
  let started = ref false in
  let core_state = ref rinit in
  let opt_state = ref rxinit in
  let view_state = ref rvinit in
  let resource_state = ref rrinit in
  let print_state ?ledger accepted next_id enabled clears fibers bindings =
    let labels = List.map encode_label enabled @
                 List.map (Printf.sprintf "[\"clear-failure\",%d]") clears in
    let resources = match ledger with
      | None -> ""
      | Some (held, released, leaked) ->
          let tokens = encode_list string_of_int in
          Printf.sprintf ",\"held\":%s,\"released\":%s,\"leaked\":%s"
            (tokens held) (tokens released) (tokens leaked)
    in
    Printf.printf
      "{\"accepted\":%b,\"next\":%d,\"enabled\":%s,\"fibers\":%s,\"bindings\":%s%s}\n%!"
      accepted next_id (encode_list Fun.id labels) (encode_list encode_fiber fibers)
      (encode_list encode_binding bindings) resources
  in
  let respond accepted =
    match !model with
    | Core | Superseded | PreparedReads ->
        let enabled = if !model = Superseded then rsenabled else renabled in
        print_state accepted (next reference_service !core_state)
          (enabled core_component !core_state) [] (rfibers !core_state) (rbindings !keys !core_state)
    | Intersection ->
        print_state accepted (next reference_service !core_state)
          (rienabled intersection_component !core_state) [] (rfibers !core_state) (rbindings !keys !core_state)
    | Optional ->
        print_state accepted (next reference_service !opt_state)
          (rxenabled opt_component !opt_state) [] (rxfibers !opt_state) (rbindings !keys !opt_state)
    | ViewScopedFailures ->
        let core = rvcore !view_state in
        print_state accepted (next reference_service core)
          (renabled core_component core) (rvclears core_component !view_state)
          (rvfibers !view_state) (rbindings !keys core)
    | Resource ->
        let s = !resource_state in
        let core = rrcore s in
        print_state ~ledger:(rrheld s, rrreleased s, rrleaked s)
          accepted (next reference_service core) (rrenabled core_component s)
          [] (rfibers core) (rbindings !keys core)
  in
  let read_instructions count = List.init (integer count) (fun _ -> fields (input_line stdin)) in
  let read_program available provided count =
    let effects = List.map parse_op (read_instructions count) in
    match compile_checked_effects (integer count) available provided effects with
    | Some program -> program
    | None -> invalid_arg "linear program violates declared access, provision, or failure order"
  in
  let read_prepared_program count =
    match fields (input_line stdin) with
    | [ "world"; outcomes ] ->
        let source = prepared_program [] (read_instructions count) in
        raunfold (world_answers outcomes) source
    | _ -> invalid_arg "expected a prepared component world"
  in
  let read_variant required provided =
    match fields (input_line stdin) with
    | [ "variant"; presence; count ] ->
        let present = ints presence in
        (present, read_program (required @ present) provided count)
    | _ -> invalid_arg "expected a presence variant"
  in
  let payload code = if code = 0 then None else Some (code - 1) in
  let read_family () =
    match fields (input_line stdin) with
    | [ "handler"; entries ] -> List.map (fun (k, v) -> (payload k, v)) (pairs entries)
    | _ -> invalid_arg "expected an event handler"
  in
  let plain family = match List.assoc_opt None family with Some c -> c | None -> 0 in
  let apply step state label =
    match step !state label with
    | None -> respond false
    | Some successor -> state := successor; respond true
  in
  let rec commands () =
    match input_line stdin with
    | exception End_of_file -> ()
    | line ->
        let declare () = if !started then invalid_arg "the initialized plan is immutable" in
        let require_initialized () = if not !started then invalid_arg "initialize the plan with new" in
        (match fields line with
         | [ "version" ] -> Printf.printf "{\"protocol\":%d,\"revision\":\"%s\"}\n%!" Revision.protocol Revision.pin
         | [ "snapshot" ] -> require_initialized (); respond true
         | [ "model"; "core" ] -> declare (); model := Core
         | [ "model"; "optional" ] -> declare (); model := Optional
         | [ "model"; "intersection" ] -> declare (); model := Intersection
         | [ "model"; "superseded" ] -> declare (); model := Superseded
         | [ "model"; "view-scoped-failures" ] -> declare (); model := ViewScopedFailures
         | [ "model"; "resource" ] -> declare (); model := Resource
         | [ "model"; "prepared-reads" ] -> declare (); model := PreparedReads
         | [ "keys"; ks ] -> declare (); keys := ints ks
         | [ "component"; id; required; optional; provided; handlers; count; variant_count ] ->
             declare ();
             let families = List.init (integer handlers) (fun _ -> read_family ()) in
             let required_keys, provided_keys = (ints required, ints provided) in
             let body =
               if !model = PreparedReads then begin
                 if optional <> "-" || variant_count <> "0" then
                   invalid_arg "prepared-read replay uses core components";
                 read_prepared_program count
               end else read_program required_keys provided_keys count
             in
             let variants = List.init (integer variant_count) (fun _ -> read_variant required_keys provided_keys) in
             Hashtbl.add core_components (integer id) (rcomponent required_keys provided_keys (List.map plain families) body);
             Hashtbl.add opt_components (integer id)
               (rxcomponent required_keys (ints optional) provided_keys (List.map plain families) body variants);
             Hashtbl.add intersection_components (integer id)
               (ricomponent required_keys provided_keys body families)
         | [ "new" ] -> declare (); started := true; respond true
         | [ "apply"; "clear-failure"; id ] ->
             require_initialized ();
             if !model <> ViewScopedFailures then invalid_arg "clear-failure requires view-scoped-failures";
             apply (rvclear core_component) view_state (integer id)
         | [ "apply"; "release-failed"; id ] ->
             require_initialized ();
             if !model <> Resource then invalid_arg "release-failed requires the resource model";
             apply (rrrelease_failed core_component) resource_state (integer id)
         | [ "apply"; "react-payload"; n; index; encoded ] ->
             require_initialized ();
             if !model <> Intersection then invalid_arg "react-payload requires intersection";
             let choose s payload_value = rireact intersection_component s (integer n) (integer index) payload_value in
             apply choose core_state (payload (integer encoded))
         | "apply" :: label ->
             require_initialized ();
             let parsed = parse_label label in
             (match !model with
              | Core | PreparedReads -> apply (rstep core_component) core_state parsed
              | Optional -> apply (rxstep opt_component) opt_state parsed
              | Intersection -> apply (ristep intersection_component) core_state parsed
              | Superseded -> apply (rsstep core_component) core_state parsed
              | ViewScopedFailures -> apply (rvstep core_component) view_state parsed
              | Resource -> apply (rrstep core_component) resource_state parsed)
         | _ -> invalid_arg ("invalid command " ^ line));
        commands ()
  in
  commands ()

let () =
  try main () with exn ->
    prerr_endline (Printexc.to_string exn);
    exit 1
