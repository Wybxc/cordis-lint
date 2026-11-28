(* Line interface for the extracted Scoped.kstep. Names and values are interned
   integers. Scopes are printed most-recent segment first, as in Scoped.v. *)
open Scoped_reference

let words = String.split_on_char ' '
let nat word =
  let value = int_of_string word in
  if value < 0 then invalid_arg "negative scoped identifier";
  value

let fields parse word = if word = "-" then [] else List.map parse (String.split_on_char ',' word)
let pair word =
  match String.split_on_char ':' word with
  | [x; y] -> (nat x, nat y)
  | _ -> invalid_arg ("invalid pair " ^ word)

let instruction = function
  | ["provide"; name; initial] -> RecordProvide (nat name, fields pair initial)
  | ["put"; name; slot; priority; value] ->
      RecordContribute (nat name, (false, (nat slot, (nat priority, nat value))))
  | ["spawn"; child] -> RecordSpawn (nat child)
  | ["fail"] -> RecordFail
  | op -> invalid_arg ("unknown scoped instruction " ^ String.concat " " op)

let parse_label = function
  | ["install"; c] -> OInsert (nat c)
  | ["dispose"; n] -> ODispose (nat n)
  | ["restart"; n] -> ORestart (nat n)
  | ["reset"; n] -> OReset (nat n)
  | ["react"; n; i] -> OReact (nat n, nat i)
  | ["begin"; n] -> LBegin (nat n)
  | ["step"; n] -> LStep (nat n)
  | ["divert"; n] -> LDivert (nat n)
  | ["leave"; n] -> LLeave (nat n)
  | ["undo"; n] -> LUndo (nat n)
  | ["retire-child"; n] -> LRetireChild (nat n)
  | ["unloaded"; n] -> LUnloaded (nat n)
  | ["remove"; n] -> LRemove (nat n)
  | label -> invalid_arg ("unknown scoped label " ^ String.concat " " label)

let label_json = function
  | LBegin n -> Printf.sprintf "[\"begin\",%d]" n
  | LStep n -> Printf.sprintf "[\"step\",%d]" n
  | LDivert n -> Printf.sprintf "[\"divert\",%d]" n
  | LLeave n -> Printf.sprintf "[\"leave\",%d]" n
  | LUndo n -> Printf.sprintf "[\"undo\",%d]" n
  | LRetireChild n -> Printf.sprintf "[\"retire-child\",%d]" n
  | LUnloaded n -> Printf.sprintf "[\"unloaded\",%d]" n
  | LRemove n -> Printf.sprintf "[\"remove\",%d]" n
  | _ -> invalid_arg "expected a scoped lifecycle label"

let list_json f values = "[" ^ String.concat "," (List.map f values) ^ "]"
let option_json f = function Some x -> f x | None -> "null"
let scope_json = list_json (fun ((kind, id), tick) ->
  match tick with
  | None -> Printf.sprintf "[%d,%d]" kind id
  | Some t -> Printf.sprintf "[%d,%d,%d]" kind id t)
let key_json (scope, name) = Printf.sprintf "[%s,%d]" (scope_json scope) name
let view_json (key, provision) = Printf.sprintf "[%s,%d]" (key_json key) provision
let undo_json (((kind, key), provision), token) =
  Printf.sprintf "[%d,%s,%d,%d]" kind (key_json key) provision token
let fiber_json ((((((((id, component), parent), life), disposed), error), scope), view), undo) =
  Printf.sprintf "[%d,%d,%s,%d,%b,%d,%s,%s,%s]" id component
    (option_json string_of_int parent) life disposed error (scope_json scope)
    (list_json view_json view) (list_json undo_json undo)
let entry_json ((token, slot), (priority, value)) =
  Printf.sprintf "[%d,%d,%d,%d]" token slot priority value
let slot_json ((slot, kind), value) = Printf.sprintf "[%d,%d,%d]" slot kind value
let binding_json (((((key, owner), provision), visible), entries), slots) =
  Printf.sprintf "[%s,%d,%d,%b,%s,%s]" (key_json key) owner provision visible
    (list_json entry_json entries) (list_json slot_json slots)
let candidate_json (scope, priority) = Printf.sprintf "[%s,%d]" (scope_json scope) priority
let export_json (((name, winner), tied), candidates) =
  Printf.sprintf "[%d,%s,%b,%s]" name
    (option_json scope_json winner) tied (list_json candidate_json candidates)

let main () =
  let definitions = Hashtbl.create 16 in
  let rows () = List.init (Hashtbl.length definitions) (Hashtbl.find definitions) in
  let loaded = ref [] in
  let exports = ref [] in
  let started = ref false in
  let state = ref rkinit in
  let abstract = ref rkeinit in
  (* Exact undo retains its token in the stack. The binding observation
     forgets that allocation tag but preserves the multiplicity of equal puts. *)
  let normalize_bindings abstract_entries bindings =
    List.map (fun ((binding, entries), slots) ->
      ((binding, List.sort compare (abstract_entries entries)), List.sort compare slots)) bindings
  in
  let reply action accepted =
    let s = !state and e = !abstract and declarations = !loaded in
    let counter = next reference_service s in
    let enabled = rkenabled_rows declarations s in
    let fibers = rkfibers reference_service s in
    let bindings = rkbinding_rows declarations s in
    let choices = rkexport_rows declarations s !exports in
    let compare field actual expected =
      if actual <> expected then failwith ("scoped erasure diverged after " ^ action ^ ": " ^ field)
    in
    compare "allocator" counter (next contrib_service e);
    compare "enabled labels" enabled (rkeenabled declarations e);
    compare "fibers, views and undo stacks" fibers (rkfibers contrib_service e);
    compare "scope metadata" (rkscope_metadata reference_service s) (rkscope_metadata contrib_service e);
    compare "binding bags and slot resolutions" (normalize_bindings erase bindings)
      (normalize_bindings Fun.id (rkebinding_rows declarations e));
    compare "export choices" choices (rkeexport_rows declarations e !exports);
    Printf.printf
      "{\"accepted\":%b,\"next\":%d,\"enabled\":%s,\"fibers\":%s,\"bindings\":%s,\"exports\":%s}\n%!"
      accepted counter (list_json label_json enabled)
      (list_json fiber_json fibers) (list_json binding_json bindings) (list_json export_json choices)
  in
  let declare () = if !started then invalid_arg "scoped plan is already sealed" in
  let initialized () = if not !started then invalid_arg "scoped plan is not initialized" in
  let dependency word =
    match pair word with
    | name, 0 -> (name, false)
    | name, 1 -> (name, true)
    | _ -> invalid_arg "scope dependency mode is 0 (local) or 1 (global)"
  in
  let rec loop () =
    match input_line stdin with
    | exception End_of_file -> ()
    | line ->
        (match words line with
         | ["exports"; names] -> declare (); exports := fields nat names
         | ["component"; id; dependencies; private_names; public_names; handlers; count] ->
             declare ();
             let program = List.init (nat count) (fun _ -> instruction (words (input_line stdin))) in
             Hashtbl.add definitions (nat id)
               { rkdeps = fields dependency dependencies;
                 rkprivate = fields nat private_names;
                 rkpublic = fields pair public_names;
                 rkhandlers = fields nat handlers;
                 rkeffects = program;
                 rkinstance = nat id }
         | ["instance"; alias; source; scope] ->
             declare ();
             let alias = nat alias in
             if Hashtbl.mem definitions alias then invalid_arg "scoped instance row already declared";
             Hashtbl.add definitions alias
               { (Hashtbl.find definitions (nat source)) with rkinstance = nat scope }
         | ["certify"; bound; rank_bound; ranks] ->
             declare ();
             let declared = rows () in
             Printf.printf "{\"liveness\":%b,\"noStartupSpawn\":%b,\"childGlobalsInherited\":%b}\n%!"
               (rkcertificate declared (fields nat ranks) (nat bound) (nat rank_bound))
               (rknospawn declared) (rk_child_globals_inherited declared)
         | ["new"] -> declare (); loaded := rows (); started := true; reply line true
         | ["snapshot"] -> initialized (); reply line true
         | "apply" :: label ->
             initialized ();
             let parsed = parse_label label in
             (match rkstep (rktable !loaded) !state parsed, rkestep !loaded !abstract parsed with
              | Some successor, Some erased_successor ->
                  state := successor; abstract := erased_successor; reply line true
              | None, None -> reply line false
              | _ -> failwith ("scoped erasure disagreed on admission of " ^ line))
         | _ -> invalid_arg ("invalid scoped command " ^ line));
        loop ()
  in
  loop ()

let () =
  try main () with exn ->
    prerr_endline (Printexc.to_string exn);
    exit 1
