(* Each line encodes a base value and a snapshot of token, priority, value triples. *)
let natural word =
  let value = int_of_string word in
  if value < 0 then invalid_arg ("negative fixture identifier: " ^ word);
  value

let rec entries = function
  | [] -> []
  | token :: priority :: value :: rest ->
      ((natural token, natural priority), natural value) :: entries rest
  | _ -> invalid_arg "expected token, priority, value triples"

let observe line =
  match String.split_on_char ' ' (String.trim line) with
  | [ "" ] -> ()
  | base :: fields ->
      let status, value =
        Layered_value_reference.ValueLayer.observe_layer_wire (natural base) (entries fields)
      in
      Printf.printf "%d %d\n" status value
  | [] -> assert false

let () =
  try while true do observe (read_line ()) done
  with End_of_file -> ()
