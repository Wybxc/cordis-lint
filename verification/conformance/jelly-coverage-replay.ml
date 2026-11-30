module Coverage = Jelly_coverage_reference.CoverageCertificate
module Handoff = Jelly_coverage_reference.HandoffDecision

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

let audit complete grounds proposed sought proved =
  let grounds = List.map fact (items grounds) in
  let proposed = List.map fact (items proposed) in
  let sought = natural sought in
  let proved = List.map natural (items proved) in
  match Coverage.audit_completed_adapter (bool_of_string complete)
      { Coverage.grounds; forwarding = [] } proposed sought proved with
  | None -> print_endline "IncompleteEngine"
  | Some Certified -> print_endline "Certified"
  | Some (MissingFact { slot; target }) ->
      let name = match target with Coverage.Open -> "Open" | Known id -> string_of_int id in
      Printf.printf "MissingFact %d %s\n" slot name
  | Some OpenSite -> print_endline "OpenSite"
  | Some EmptySite -> print_endline "EmptySite"
  | Some (UnprovedTarget id) -> Printf.printf "UnprovedTarget %d\n" id

let handoff source engine_complete acquire factory release close proposed =
  let source =
    match source with
    | "-" -> None
    | "protected" -> Some Handoff.ProtectedSource
    | "refused" -> Some Handoff.AuthoredViolation
    | "unresolved" -> Some Handoff.UnresolvedSource
    | _ -> invalid_arg "Expected SOURCE"
  in
  let observed = List.map fact (items proposed) in
  let row input =
    let authenticated, expected =
      match String.split_on_char '/' input with
      | [proof; "-"] -> (bool_of_string proof, None)
      | [proof; ground] ->
          let { Coverage.slot; target } = fact ground in
          let expected = match target with Known id -> Some (slot, id) | Open -> None in
          (bool_of_string proof, expected)
      | _ -> invalid_arg "Expected AUTHENTICATED/FACT"
    in
    { Handoff.expected; authenticated; observed }
  in
  let coverage = {
    Handoff.engine_complete = bool_of_string engine_complete;
    acquire = row acquire;
    factory = row factory;
    release = row release;
    close = row close;
  } in
  match Handoff.decide source coverage with
  | VerifiedConditional -> print_endline "verified"
  | RefusedByWitness -> print_endline "refuted"
  | UnknownSource -> print_endline "unknown source"
  | UnknownCoverage slot ->
      let name =
        match slot with
        | Handoff.Acquire -> "acquire"
        | Factory -> "factory"
        | PrivateRelease -> "private-release"
        | Close -> "close"
      in
      Printf.printf "unknown %s\n" name

let () =
  match Array.to_list Sys.argv with
  | [_; "coverage"; complete; grounds; proposed; sought; proved] ->
      audit complete grounds proposed sought proved
  | [_; "handoff"; source; complete; acquire; factory; release; close; proposed] ->
      handoff source complete acquire factory release close proposed
  | _ -> invalid_arg "Expected a coverage audit or handoff query"
