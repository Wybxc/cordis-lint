open Qualified_intersect_reference

let nat word =
  let value = int_of_string word in
  if value < 0 then invalid_arg ("negative qualified identity " ^ word);
  value

let replay = function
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
