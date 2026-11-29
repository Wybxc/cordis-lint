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

let replay = function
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
