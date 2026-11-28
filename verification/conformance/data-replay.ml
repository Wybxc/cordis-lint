(* The fixture supplies published generations and owner visibility. Entry insertion,
   its captured inverse, and all observations use the extracted proof. *)
open Data_reference
open ContributionMember

type binding = {
  priority : int;
  mutable active : bool;
  mutable entries : coq_MemberEntry list;
}

let nat word =
  let number = int_of_string word in
  if number < 0 then invalid_arg ("negative data identifier " ^ word);
  number

let token = function
  | "[" -> Key.OpenArray
  | "]" -> Key.CloseArray
  | "t" -> Key.AtomToken (Key.BooleanAtom true)
  | "f" -> Key.AtomToken (Key.BooleanAtom false)
  | "z" -> Key.AtomToken Key.NullAtom
  | word ->
      if String.length word < 2 then invalid_arg ("invalid structural token " ^ word);
      let id = nat (String.sub word 1 (String.length word - 1)) in
      Key.AtomToken (match word.[0] with
        | 's' -> Key.StringAtom id
        | 'n' -> Key.NumberAtom id
        | 'b' -> Key.BigIntAtom id
        | 'i' -> Key.IdentityAtom id
        | _ -> invalid_arg ("invalid structural token " ^ word))

let path member encoded =
  let tokens = List.map token (String.split_on_char ',' encoded) in
  match Key.decode (List.length tokens) tokens with
  | Some (key, []) -> Key.method_path (nat member) key
  | _ -> invalid_arg ("invalid complete structural key " ^ encoded)

let selection_json = function
  | Missing -> "{\"kind\":\"absent\"}"
  | Conflict -> "{\"kind\":\"conflict\"}"
  | Value id -> Printf.sprintf "{\"kind\":\"value\",\"value\":%d}" id

let multiset_json counts =
  let pairs = List.map (fun (value, count) -> Printf.sprintf "[%d,%d]" value count) counts in
  "{\"kind\":\"value\",\"value\":[" ^ String.concat "," pairs ^ "]}"

let () =
  let bindings = Hashtbl.create 4 in
  let live_owners = Hashtbl.create 16 in
  let tokens = Hashtbl.create 32 in
  let inverses = Hashtbl.create 32 in
  let binding generation = Hashtbl.find bindings (nat generation) in
  let active token = Hashtbl.mem live_owners (Hashtbl.find tokens token) in
  let observed mode key =
    let candidates = Hashtbl.fold (fun generation binding candidates ->
      if binding.active then (generation, binding.priority) :: candidates else candidates
    ) bindings [] in
    match provider candidates with
    | Value generation ->
        let { entries; _ } = Hashtbl.find bindings generation in
        (match mode with
          | "priority" -> selection_json (priority_register active key entries)
          | "selected" -> selection_json (selected_callback active key entries)
          | "multiset" -> multiset_json (multiset active key entries)
          | _ -> invalid_arg ("unknown member observation " ^ mode))
    | missing_or_tied -> selection_json missing_or_tied
  in
  let command = function
    | ["provider"; generation; priority] ->
        let id = nat generation in
        if Hashtbl.mem bindings id then invalid_arg "duplicate generation";
        Hashtbl.add bindings id { priority = nat priority; active = true; entries = [] }
    | ["retire"; generation] -> (binding generation).active <- false
    | ["activate"; owner] -> Hashtbl.replace live_owners (nat owner) ()
    | ["close"; owner] -> Hashtbl.remove live_owners (nat owner)
    | ["put"; generation; owner; identifier; member; key; priority; value] ->
        let binding = binding generation in
        let id = nat identifier in
        if Hashtbl.mem tokens id then invalid_arg "duplicate contribution token";
        (match put binding.entries id (path member key) (nat priority) (nat value) with
          | None -> failwith "extracted contribution refused a valid put"
          | Some (entries, undo) ->
              binding.entries <- entries;
              Hashtbl.add tokens id (nat owner);
              Hashtbl.add inverses id (fun () -> binding.entries <- undo binding.entries))
    | ["withdraw"; identifier] ->
        let id = nat identifier in
        if not (Hashtbl.mem tokens id) then invalid_arg "unknown contribution token";
        Option.iter (fun undo -> undo ()) (Hashtbl.find_opt inverses id);
        Hashtbl.remove inverses id
    | ["bucket"; generation; member; key] ->
        let { entries; _ } = binding generation in
        let ids = List.map string_of_int (bucket_tokens entries (path member key)) in
        Printf.printf "[%s]\n" (String.concat "," ids)
    | ["observe"; mode; member; key] -> print_endline (observed mode (path member key))
    | words -> invalid_arg ("unknown data command " ^ String.concat " " words)
  in
  try
    while true do
      let line = String.trim (read_line ()) in
      if line <> "" then command (String.split_on_char ' ' line)
    done
  with End_of_file -> ()
