open Qualified_intersect_reference

let nat word =
  let value = int_of_string word in
  if value < 0 then invalid_arg ("negative qualified identity " ^ word);
  value

let verdict accepted =
  Printf.printf "{\"accepted\":%b}\n" accepted

(* The host lists the finite scenario labels. The extracted reducer checks
   every transition, including every refusal and the final physical snapshot. *)
module Pending = PendingIntersect

let sigma = QualifiedExample.coq_Sigma
let step =
  Pending.step QualifiedExample.Q.key_eq sigma QualifiedExample.native_table
let core label = Pending.Native (QualifiedExample.core label)
let run state word =
  List.fold_left (fun previous command ->
    Option.bind previous (fun current -> step current command)) (Some state) word

let visible_pid state key pid =
  visible sigma (Pending.native sigma state) key = Some pid

let with_attachment lane peer subject test =
  let nominated = lane, subject in
  Option.value ~default:false
    (let open Option in
     bind (QualifiedExample.native_boot (lane, peer) nominated) (fun ready ->
       let state = Pending.{ native = ready; edges = []; begun = [] } in
       bind (step state (Pending.Attach (2, 0, [nominated], nominated, 1, 4))) test))

let close_before_begin lane peer subject =
  with_attachment lane peer subject (fun attached ->
    let open Option in
    bind (run attached [core (ODispose 1); core (LLeave 1)]) (fun closed ->
      bind (step closed (Pending.Cancel 5)) (fun canceled ->
        map (fun retired ->
          is_none (step closed (Pending.Begin 5)) &&
          is_none (step closed (core (LUndo 1))) &&
          Pending.has_child_edge sigma canceled 5 &&
          is_none (step canceled (core (LUndo 1))) &&
          not (Pending.has_child_edge sigma retired 5) &&
          is_none ((Pending.native sigma retired).fibers 1) &&
          visible_pid retired (lane, peer) 3)
          (run canceled [Pending.Remove 5; core (LUndo 1);
            core (LUnloaded 1); core (LRemove 1)]))))

let begin_after_unrelated lane peer subject =
  with_attachment lane peer subject (fun attached ->
    let open Option in
    bind (run attached [core (OInsert QualifiedExample.ReactionOwner);
      core (LBegin 6); core (LStep 6); Pending.Begin 5]) (fun begun ->
      map (fun row ->
        Pending.member 5 (Pending.begun sigma begun) &&
        Pending.has_capture QualifiedExample.Q.key_eq sigma (Pending.native sigma begun) row &&
        row.Pending.subject_pid = 4 &&
        visible_pid begun (lane, peer) 3)
        (Pending.edge_at sigma begun 5)))

(* A single qualified Intersect state follows the structural subsequence of
   an actual direct run. Direct IDs name anchors. Every fiber and provision
   ID comes from the extracted state's own clock and binding map. *)
module LiveSchedule = struct
  type anchor = { fiber : int; root : int }

  let native = ref Pending.{ native = init sigma; edges = []; begun = [] }
  let roots = Hashtbl.create 8
  let active_slots = Hashtbl.create 8
  let children = Hashtbl.create 8
  let physical () = Pending.native sigma !native
  let actor direct = Hashtbl.find roots direct
  let child direct = Hashtbl.find children direct

  let sequence commands =
    let continue state command = Option.bind state (fun s -> step s command) in
    match List.fold_left continue (Some !native) commands with
    | Some after -> native := after; true
    | None -> false

  let open_root direct root provision component =
    let n = (physical ()).next in
    if Hashtbl.mem roots direct || Hashtbl.mem active_slots root then false
    else if sequence ([core (OInsert component); core (LBegin n); core (LStep n)] @
        (if provision then [core (LStep n)] else []))
    then (Hashtbl.add roots direct {fiber = n; root};
      Hashtbl.add active_slots root direct; true)
    else false

  let attach owner subject lane keygen direct index =
    let o = (actor owner).fiber and s = (actor subject).fiber in
    let key = lane, keygen in
    let f = (physical ()).next in
    if Hashtbl.mem children direct then false else
    match (physical ()).binds key with
    | None -> false
    | Some binding ->
        if sequence [Pending.Attach (o, index, [key], key, s, binding.pid)]
        then (Hashtbl.add children direct f; true) else false

  let begin_child direct lane provider =
    let n = child direct in
    match Pending.edge_at sigma !native n with
    | Some row when row.subject_key = (lane,provider) -> sequence [Pending.Begin n]
    | _ -> false

  let finish_root direct =
    let {fiber = n; root; _} = actor direct in
    match (physical ()).fibers n with
    | Some { life0 = Unloading (undo, _, _); _ } ->
        if sequence (List.map (fun _ -> core (LUndo n)) undo @ [core (LUnloaded n); core (LRemove n)])
        then (Hashtbl.remove active_slots root; true)
        else false
    | _ -> false

  let remove_child direct =
    let n = child direct in
    match (physical ()).fibers n with
    | Some f when f.disposed -> sequence [Pending.Remove n]
    | Some _ ->
        (match Pending.edge_at sigma !native n with
        | Some row when not (Pending.accepting_at sigma (physical ()) row.owner_fiber) ||
            not (Pending.accepting_at sigma (physical ()) row.subject_fiber) ->
            sequence [Pending.Cancel n; Pending.Remove n]
        | _ -> false)
    | None -> false

  let binding lane direct =
    let key = lane, direct in
    match (physical ()).binds key with
    | None -> "{\"binding\":null}"
    | Some b -> Printf.sprintf "{\"binding\":{\"generation\":%d,\"fiber\":%d,\"pid\":%d,\"visible\":%b}}"
        direct b.owner b.pid (visible sigma (physical ()) key = Some b.pid)

  let observe_edge direct =
    let n = child direct in
    match Pending.edge_at sigma !native n with
    | None -> "{\"edge\":null}"
    | Some row ->
        let lane,target = row.subject_key in
        Printf.sprintf "{\"edge\":{\"owner\":%d,\"fiber\":%d,\"lane\":%d,\"generation\":%d,\"subject\":%d,\"pid\":%d,\"begun\":%b,\"capture\":%b}}"
          row.owner_fiber n lane target row.subject_fiber row.subject_pid
          (List.mem n !native.begun) (Pending.has_capture QualifiedExample.Q.key_eq sigma (physical ()) row)

  let observe_root direct =
    let { fiber; root; _ } = actor direct in
    let present = Option.is_some ((physical ()).fibers fiber) in
    Printf.printf "{\"root\":{\"slot\":%d,\"fiber\":%d,\"present\":%b,\"accepting\":%b}}\n"
      root fiber present (Pending.accepting_at sigma (physical ()) fiber)

  let complete () =
    Hashtbl.length active_slots = 0 &&
    !native.edges = [] && !native.begun = [] &&
    Hashtbl.fold (fun _ f absent -> absent && Option.is_none ((physical ()).fibers f))
      children true &&
    Hashtbl.fold (fun _ a absent -> absent && Option.is_none ((physical ()).fibers a.fiber))
      roots true

  let replay words =
    let checked = function
      | ["owner"; g; slot] -> verdict (open_root (nat g) (nat slot) false QualifiedExample.ReactionOwner)
      | ["provider"; lane; generation; slot] ->
          let key = nat lane, nat generation in
          verdict (open_root (nat generation) (nat slot) true (QualifiedExample.Provider key))
      | ["attach"; owner; subject; lane; capture; instance; index] ->
          verdict (attach (nat owner) (nat subject) (nat lane) (nat capture) (nat instance) (nat index))
      | ["begin"; c; l; g] -> verdict (begin_child (nat c) (nat l) (nat g))
      | ["publish"; c] -> verdict (sequence [core (LStep (child (nat c)))])
      | ["close-root"; g] ->
          let n = (actor (nat g)).fiber in verdict (sequence [core (ODispose n); core (LLeave n)])
      | ["close-child"; c] ->
          let n = child (nat c) in verdict (sequence [Pending.Cancel n; core (LLeave n)])
      | ["finish-root"; g] -> verdict (finish_root (nat g))
      | ["finish-child"; c] -> verdict (sequence [core (LUnloaded (child (nat c)))])
      | ["remove-child"; c] -> verdict (remove_child (nat c))
      | ["check-undo"; g] -> verdict (sequence [core (LUndo (actor (nat g)).fiber)])
      | ["binding"; l; g] -> print_endline (binding (nat l) (nat g))
      | ["edge"; c] -> print_endline (observe_edge (nat c))
      | ["root"; g] -> observe_root (nat g)
      | ["complete"] -> verdict (complete ())
      | words -> invalid_arg ("invalid live qualified reaction " ^ String.concat " " words)
    in
    try checked words with Not_found -> verdict false
end

let replay = function
  | "live" :: command -> LiveSchedule.replay command
  | ["cancel"; lane; peer; subject] ->
      verdict (close_before_begin (nat lane) (nat peer) (nat subject))
  | ["delayed"; lane; peer; subject] ->
      verdict (begin_after_unrelated (nat lane) (nat peer) (nat subject))
  | [lane; peer; subject; selected; capture_lane; capture_generation] ->
      let lane, peer, subject, selected, capture_lane, capture_generation =
        (nat lane, nat peer, nat subject, nat selected, nat capture_lane, nat capture_generation) in
      (match QualifiedExample.capture_from_two_providers lane peer subject
          [capture_lane, capture_generation] (lane, selected) with
       | None -> print_endline "{\"accepted\":false}"
       | Some [((captured_lane, generation), pid)] ->
           Printf.printf "{\"accepted\":true,\"binding\":[%d,%d,%d]}\n" captured_lane generation pid
       | Some _ -> failwith "expected one captured native provision")
  | words -> invalid_arg ("invalid qualified capture " ^ String.concat " " words)

let () =
  try
    while true do
      let line = String.trim (read_line ()) in
      if line <> "" then replay (String.split_on_char ' ' line)
    done
  with End_of_file -> ()
