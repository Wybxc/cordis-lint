(* Replay the admission relation and report its projected core labels.
   The shared core replay checks the states reached by those labels. *)
open Queue_reference

let words = String.split_on_char ' '
let integer word =
  let n = int_of_string word in
  if n < 0 then invalid_arg "negative protocol identifier";
  n
let separated f word =
  if word = "-" then [] else List.map f (String.split_on_char ',' word)
let ints = separated integer
let pairs = separated (fun entry ->
  match String.split_on_char ':' entry with
  | [ x; y ] -> (integer x, integer y)
  | _ -> invalid_arg "invalid initial service entry")

let handler () =
  match words (input_line stdin) with
  | [ "handler"; entry ] ->
      (match pairs entry with [ (0, child) ] -> child | _ -> invalid_arg "expected a static reaction")
  | _ -> invalid_arg "expected an event handler"

let operation = function
  | [ "provide"; k; initial ] -> rprovide (integer k) (pairs initial)
  | [ "put"; k; slot; priority; value ] ->
      rput (integer k) (integer slot) (integer priority) (integer value)
  | [ "spawn"; c ] -> rspawn (integer c)
  | [ "fail" ] -> fun _ -> rfail
  | _ -> invalid_arg "invalid instruction"

let core_label = function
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
  | _ -> invalid_arg "invalid core label"

let queue_label = function
  | [ "enqueue"; c ] -> QIns (integer c)
  | [ "cancel"; t ] -> QCancel (integer t)
  | [ "admit" ] -> QAdmit
  | "core" :: label -> QCore (core_label label)
  | _ -> invalid_arg "invalid queue label"

let show_core_label = function
  | OInsert c -> Printf.sprintf "install %d" c
  | ODispose n -> Printf.sprintf "dispose %d" n
  | OReset n -> Printf.sprintf "reset %d" n
  | ORestart n -> Printf.sprintf "restart %d" n
  | OReact (n, i) -> Printf.sprintf "react %d %d" n i
  | LBegin n -> Printf.sprintf "begin %d" n
  | LStep n -> Printf.sprintf "step %d" n
  | LDivert n -> Printf.sprintf "divert %d" n
  | LLeave n -> Printf.sprintf "leave %d" n
  | LUndo n -> Printf.sprintf "undo %d" n
  | LRetireChild n -> Printf.sprintf "retire-child %d" n
  | LUnloaded n -> Printf.sprintf "unloaded %d" n
  | LRemove n -> Printf.sprintf "remove %d" n

let show_enabled = function
  | QAdmit -> "\"admit\""
  | QCore label -> Printf.sprintf "%S" (show_core_label label)
  | _ -> invalid_arg "expected an enabled lifecycle label"

let list f xs = "[" ^ String.concat "," (List.map f xs) ^ "]"
let pair (ticket, component) = Printf.sprintf "[%d,%d]" ticket component

let main () =
  let components = Hashtbl.create 16 in
  let component id = Hashtbl.find components id in
  let state = ref rqinit in
  let report accepted projection =
    let projected = match projection with None -> "null" | Some l -> Printf.sprintf "%S" (show_core_label l) in
    Printf.printf
      "{\"accepted\":%b,\"next\":%d,\"ticket\":%d,\"pending\":%s,\"enabled\":%s,\"coreLabel\":%s}\n%!"
      accepted (next reference_service (rqcore !state)) (rqnext_ticket !state)
      (list pair (rqpending !state)) (list show_enabled (rqenabled component !state)) projected
  in
  let rec loop () =
    match input_line stdin with
    | exception End_of_file -> ()
    | line ->
        (match words line with
         | [ "model"; "core" ] | [ "keys"; _ ] -> ()
         | [ "component"; id; requires; "-"; provides; reacts; count; "0" ] ->
             let reactions = List.init (integer reacts) (fun _ -> handler ()) in
             let instructions = List.init (integer count) (fun _ -> operation (words (input_line stdin))) in
             let body = List.fold_right (fun op tail -> op tail) instructions rdone in
             Hashtbl.add components (integer id) (rcomponent (ints requires) (ints provides) reactions body)
         | [ "new" ] -> state := rqinit; report true None
         | "apply" :: command ->
             let label = queue_label command in
             (match rqstep component !state label with
              | None -> report false None
              | Some successor ->
                  let projection = rqcore_label !state label in
                  state := successor;
                  report true projection)
         | _ -> invalid_arg "expected a core queue replay command");
        loop ()
  in
  loop ()

let () =
  try main () with exn ->
    prerr_endline (Printexc.to_string exn);
    exit 1
