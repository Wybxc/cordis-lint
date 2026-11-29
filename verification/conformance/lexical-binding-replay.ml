open Lexical_reference

let natural text =
  if text = "" || not (String.for_all (fun c -> c >= '0' && c <= '9') text) then
    invalid_arg "lexical identifier";
  let value = int_of_string text in
  if value > 1_000_000 then invalid_arg "lexical identifier bound";
  value

let boolean = function
  | "true" -> true
  | "false" -> false
  | _ -> invalid_arg "lexical boolean"

let layout = function
  | "-" -> []
  | text ->
      let fields = String.split_on_char ',' text in
      if List.length fields > 8192 then invalid_arg "lexical layout bound";
      List.map natural fields

let numeric bits =
  if Sys.word_size <> 64 || String.length bits <> 16 ||
     not (String.for_all (fun c -> (c >= '0' && c <= '9') || (c >= 'a' && c <= 'f')) bits)
  then invalid_arg "binary64 literal";
  let bits = Int64.of_string ("0x" ^ bits) in
  let negative = Int64.logand bits Int64.min_int <> 0L in
  let exponent = Int64.(to_int (logand (shift_right_logical bits 52) 0x7ffL)) in
  let fraction = Int64.(logand bits 0x000fffffffffffffL) in
  if exponent = 2047 then
    if fraction = 0L then LexicalWire.infinity negative else LexicalWire.nan
  else if exponent = 0 then
    if fraction = 0L then LexicalWire.zero negative
    else LexicalWire.number negative (Int64.to_int fraction) (-1074)
  else
    let mantissa = Int64.(to_int (logor 0x0010000000000000L fraction)) in
    LexicalWire.number negative mantissa (exponent - 1075)

let value word =
  match String.split_on_char ':' word with
  | ["bool"; answer] -> LexicalWire.boolean (boolean answer)
  | ["f64"; bits] -> numeric bits
  | ["undefined"] -> LexicalWire.undefined
  | ["opaque"] -> LexicalWire.opaque
  | ["closure"; id] -> LexicalWire.closure_reference (natural id)
  | _ -> invalid_arg "lexical value"

let command = function
  | ["enter-root"; frame; slots] -> LexicalWire.enter_root (natural frame) (layout slots)
  | ["enter-block"; frame; slots] -> LexicalWire.enter_block (natural frame) (layout slots)
  | ["capture"; id] -> LexicalWire.capture (natural id)
  | ["invoke"; id; frame; slots] ->
      LexicalWire.invoke (natural id) (natural frame) (layout slots)
  | ["initialize"; frame; slot; initial] ->
      LexicalWire.initialize (natural frame) (natural slot) (value initial)
  | ["read"; frame; slot; defining; observed] ->
      LexicalWire.read_value (natural frame) (natural slot) (natural defining) (value observed)
  | ["read-tdz"; frame; slot; defining] ->
      LexicalWire.read_tdz (natural frame) (natural slot) (natural defining)
  | ["read-missing"; frame; slot] ->
      LexicalWire.read_missing (natural frame) (natural slot)
  | ["leave"; frame] -> LexicalWire.leave (natural frame)
  | ["check-is-number"; frame; slot; defining; negated; answer] ->
      LexicalWire.check_is_number (natural frame) (natural slot) (natural defining)
        (boolean negated) (boolean answer)
  | ["check-order"; frame; slot; defining; pivot; operator; reversed; negated; answer] ->
      (match LexicalWire.check_order (natural frame) (natural slot) (natural defining)
        (value pivot) (natural operator) (boolean reversed) (boolean negated) (boolean answer) with
       | Some command -> command
       | None -> invalid_arg "lexical order command")
  | _ -> invalid_arg "lexical command"

let run state input =
  try
    let fields = String.split_on_char ' ' input in
    LexicalWire.step state (command fields)
  with Invalid_argument _ | Failure _ -> None

let rec replay state =
  match read_line () with
  | input ->
      (match run state input with
       | None ->
           print_endline "{\"accepted\":false}";
           replay state
       | Some next ->
           print_endline "{\"accepted\":true}";
           replay next)
  | exception End_of_file -> ()

let () = replay LexicalWire.initial
