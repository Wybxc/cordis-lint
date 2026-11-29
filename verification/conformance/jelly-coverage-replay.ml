module Coverage = Jelly_coverage_reference.CoverageCertificate

let items input = if input = "-" then [] else String.split_on_char ',' input

let natural input =
  let value = int_of_string input in
  if value < 0 then invalid_arg "Expected a natural number";
  value

let fact input =
  match String.split_on_char ':' input with
  | [slot; value] ->
      let target = if value = "o" then Coverage.Open else Coverage.Known (natural value) in
      { Coverage.slot = natural slot; target }
  | _ -> invalid_arg "Expected SLOT:TARGET or SLOT:o"

let () =
  let grounds = List.map fact (items Sys.argv.(1)) in
  let proposed = List.map fact (items Sys.argv.(2)) in
  let sought = natural Sys.argv.(3) in
  let proved = List.map natural (items Sys.argv.(4)) in
  match Coverage.audit_adapter { Coverage.grounds; forwarding = [] } proposed sought proved with
  | Certified -> print_endline "Certified"
  | MissingFact { slot; target } ->
      let name = match target with Coverage.Open -> "Open" | Known id -> string_of_int id in
      Printf.printf "MissingFact %d %s\n" slot name
  | OpenSite -> print_endline "OpenSite"
  | EmptySite -> print_endline "EmptySite"
  | UnprovedTarget id -> Printf.printf "UnprovedTarget %d\n" id
