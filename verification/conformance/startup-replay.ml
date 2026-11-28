(* The native transport only decodes startup commands and prints Rocq's reply. *)
open Startup_reference.Startup

let nat word =
  let index = int_of_string word in
  if index < 0 then invalid_arg ("negative startup identifier " ^ word);
  index

let dependencies word =
  if word = "-" then [] else List.map nat (String.split_on_char ',' word)

let action generation action = Perform (nat generation, action)

let command = function
  | ["begin"; generation; deps] -> Begin (nat generation, dependencies deps)
  | ["reserve"; generation; ticket] -> action generation (Reserve (nat ticket))
  | ["start"; generation; ticket] -> action generation (Start (nat ticket))
  | ["acquired"; generation; ticket] -> action generation (Acquired (nat ticket))
  | ["refused"; generation; ticket] -> action generation (Refused (nat ticket))
  | ["prepared"; generation; ticket] -> action generation (Prepare (nat ticket))
  | ["claim"; generation; ticket] -> action generation (Claim (nat ticket))
  | ["released"; generation; ticket] -> action generation (CompleteCleanup (nat ticket, false))
  | ["leaked"; generation; ticket] -> action generation (CompleteCleanup (nat ticket, true))
  | ["publish"; generation] -> action generation Publish
  | ["close"; generation] -> action generation Close
  | ["dispose"; generation] -> action generation Dispose
  | words -> invalid_arg ("unknown startup command " ^ String.concat " " words)

let () =
  let state = ref initial in
  try
    while true do
      let line = String.trim (read_line ()) in
      if line <> "" then begin
        let accepted, next = replay_one !state (command (String.split_on_char ' ' line)) in
        state := next;
        Printf.printf "{\"accepted\":%b}\n%!" accepted
      end
    done
  with End_of_file -> ()
