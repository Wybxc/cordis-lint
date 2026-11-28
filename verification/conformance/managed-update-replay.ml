(* Managed publication guards and the complete state update live in Rocq. *)
open Managed_update_reference.ManagedUpdate

let nat word =
  let value = int_of_string word in
  if value < 0 then invalid_arg ("negative managed update identifier " ^ word);
  value

let tokens word =
  if word = "-" then [] else List.map nat (String.split_on_char ',' word)

let groups word =
  if word = "!" then [] else List.map tokens (String.split_on_char '/' word)

let observed = function
  | "0" -> false
  | "1" -> true
  | value -> invalid_arg ("invalid managed attempt result " ^ value)

let lease = function
  | "start" -> Start
  | "acquired" -> Acquired
  | "refused" -> Refused
  | "prepared" -> Prepared
  | "claim" -> Claim
  | "released" -> Released
  | "leaked" -> Leaked
  | value -> invalid_arg ("invalid managed lease event " ^ value)

let draft watch number event = DraftEventAt (nat watch, nat number, event)

let command = function
  | ["watch"; id; owner; provider; entries] -> Register (nat id, nat owner, [nat provider], [tokens entries])
  | ["watch-group"; id; owner; providers; entries] -> Register (nat id, nat owner, tokens providers, groups entries)
  | ["revision"; id; rev; entries] -> Revision (nat id, nat rev, [tokens entries])
  | ["revision-group"; id; rev; entries] -> Revision (nat id, nat rev, groups entries)
  | ["attempt"; id; rev; number] -> Attempt (nat id, nat rev, nat number)
  | ["lease"; id; number; ticket; action] -> draft id number (Lease (nat ticket, lease action))
  | ["attempt-end"; id; number; successful] -> draft id number (EndAttempt (observed successful))
  | ["publish"; id; number; rev] -> draft id number (Show (nat rev))
  | ["retire"; id; number] -> draft id number Retire
  | ["call"; id; number; call] -> draft id number (Call (nat call))
  | ["ack"; id; number; call] -> draft id number (Ack (nat call))
  | ["close"; id] -> Close (nat id)
  | ["finish"; id; number] -> draft id number Finish
  | ["complete"] -> Complete
  | words -> invalid_arg ("unknown managed update command " ^ String.concat " " words)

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
