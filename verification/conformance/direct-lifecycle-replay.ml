(* Decode trusted numeric observations. The extracted checker makes every decision. *)
open Joint_reference
open DirectReplay

let nat word =
  let value = int_of_string word in
  if value < 0 then invalid_arg ("negative lifecycle identifier " ^ word);
  value

let boolean = function
  | "0" -> false
  | "1" -> true
  | word -> invalid_arg ("invalid lifecycle flag " ^ word)

let csv parse word =
  if word = "-" then [] else List.map parse (String.split_on_char ',' word)

let optional parse = function
  | "-" -> None
  | word -> Some (parse word)

let mode = function
  | "selection" -> Selection
  | "broadcast" -> Broadcast
  | "ordered" -> Middleware
  | word -> invalid_arg ("unknown routing mode " ^ word)

let result = function
  | "value" -> RouteValue
  | "absent" -> RouteAbsent
  | "conflict" -> RouteConflict
  | word -> invalid_arg ("unknown routing result " ^ word)

let pair word =
  match String.split_on_char ':' word with
  | [service; generation] -> (nat service, nat generation)
  | _ -> invalid_arg ("invalid binding " ^ word)

let realm_import word =
  let access = function "b" -> None | stamp -> Some (nat stamp) in
  let grant = function
    | "~" -> None
    | "-" -> Some []
    | mask -> Some (List.map access (String.split_on_char '/' mask)) in
  match String.split_on_char ':' word with
  | [protocol; from; allow] -> JointReplay.R.make_import (nat protocol) (nat from) (grant allow)
  | _ -> invalid_arg ("invalid Realm import " ^ word)

let published_members word =
  match String.split_on_char ':' word with
  | [service; "-"] -> (nat service, [])
  | [service; members] -> (nat service, List.map nat (String.split_on_char '/' members))
  | _ -> invalid_arg ("invalid published member table " ^ word)

let dependency word =
  match String.split_on_char ':' word with
  | [service; local; optional] ->
      { service = nat service; local = boolean local; optional = boolean optional }
  | _ -> invalid_arg ("invalid dependency " ^ word)

let provision word =
  match String.split_on_char ':' word with
  | [service; "-1"] -> (nat service, None)
  | [service; priority] -> (nat service, Some (nat priority))
  | _ -> invalid_arg ("invalid provision " ^ word)

let kind = function
  | "0" -> Registry
  | "1" -> Data
  | "2" -> Synchronous
  | "3" -> Startup
  | word -> invalid_arg ("unknown journal entry kind " ^ word)

let asynchronous = function
  | "sync" -> false
  | "async" -> true
  | word -> invalid_arg ("unknown provision mode " ^ word)

let declaration budget deps provisions children = {
  max_effects = nat budget;
  requirements = csv dependency deps;
  provisions = csv provision provisions;
  children = csv nat children;
}

let owned code binding position priority = {
  kind = kind code;
  binding = optional pair binding;
  position = optional nat position;
  priority = optional nat priority;
}

let lifecycle_command = function
  | ["root"; instance; component; root] -> Root (nat instance, nat component, nat root)
  | ["request"; instance; "restart"] -> Request (nat instance, Restart)
  | ["request"; instance; "dispose"] -> Request (nat instance, Dispose)
  | ["begin"; instance; generation; view] -> Begin (nat instance, nat generation, csv pair view)
  | ["effect"; generation] -> Effect (nat generation)
  | ["effect-end"; generation; successful] -> EffectEnd (nat generation, boolean successful)
  | ["provide"; generation; service; mode] ->
      Provide (nat generation, nat service, asynchronous mode)
  | ["spawn"; generation; instance; component; slot] ->
      Spawn (nat generation, nat instance, nat component, nat slot)
  | ["own"; generation; token; code; binding; position; priority] ->
      Own (nat generation, nat token, owned code binding position priority)
  | ["own-ordered"; generation; token; code; binding; position; priority; key] ->
      OwnOrdered (nat generation, nat token, owned code binding position priority, csv nat key)
  | ["fault"; generation] -> Fault (nat generation)
  | ["starting"; generation] -> StartingEvent (nat generation)
  | ["startup-job"; generation; job; scoped] -> StartupJob (nat generation, nat job, boolean scoped)
  | ["startup-job-start"; generation; job] -> StartupJobStart (nat generation, nat job)
  | ["startup-lease"; generation; job; ticket; token] ->
      StartupLease (nat generation, nat job, nat ticket, nat token)
  | ["startup-provide"; generation; job; service] ->
      StartupProvide (nat generation, nat job, nat service)
  | ["startup-job-end"; generation; job; successful] ->
      StartupJobEnd (nat generation, nat job, boolean successful)
  | ["startup-done"; generation] -> StartupDone (nat generation)
  | ["publish"; generation] -> Publish (nat generation)
  | ["close"; generation; ids] -> Close (nat generation, csv nat ids)
  | ["select"; request; position; observed; registrations] ->
      Select (nat request, nat position, result observed, csv nat registrations)
  | ["call"; request; id; owner; registry; registration; pins] ->
      CallEvent (nat request, nat id, nat owner, nat registry, nat registration, csv nat pins)
  | ["local-scope"; parent; work; id] ->
      LocalScope (nat parent, nat work, nat id)
  | ["provider-call"; parent; work; id; service; generation; pins] ->
      ProviderCall (nat parent, nat work, nat id, nat service, nat generation, csv nat pins)
  | ["route-end"; request; successful] -> RouteEnd (nat request, boolean successful)
  | ["routing-complete"] -> RoutingComplete
  | ["ack"; id] -> Ack (nat id)
  | ["clean"; generation] -> Clean (nat generation)
  | ["claim"; generation; token] -> Claim (nat generation, nat token)
  | ["undo"; generation; token] -> Undo (nat generation, nat token)
  | ["finish"; generation] -> Finish (nat generation)
  | ["remove"; instance] -> Remove (nat instance)
  | words -> invalid_arg ("unknown lifecycle command " ^ String.concat " " words)

let reason = function
  | "body" -> Invocation.BodyEnded
  | "signal" -> Invocation.SignalRevoked
  | "projection" -> Invocation.ProjectionRefused
  | word -> invalid_arg ("unknown cleanup reason " ^ word)

let local_action = function
  | ["call-start"; ticket; service; generation] ->
      Invocation.StartCall (nat service, nat generation, nat ticket)
  | ["operation-start"; ticket] -> Invocation.StartTracked (nat ticket)
  | ["operation-finish"; ticket] -> Invocation.FinishWork (nat ticket)
  | ["reserve"; resource; ticket] -> Invocation.ReserveResource (nat resource, nat ticket)
  | ["acquired"; ticket] -> Invocation.AcquisitionSucceeded (nat ticket)
  | ["refused"; ticket] -> Invocation.AcquisitionRefused (nat ticket)
  | ["claim"; ticket; cause] -> Invocation.ClaimCleanup (nat ticket, reason cause)
  | ["released"; ticket] -> Invocation.FinishCleanup (nat ticket, false)
  | ["leaked"; ticket] -> Invocation.FinishCleanup (nat ticket, true)
  | ["signal"] -> Invocation.Signal
  | ["body-end"] -> Invocation.BodyFinished
  | ["scope-closed"] -> Invocation.Acknowledge
  | words -> invalid_arg ("unknown local invocation action " ^ String.concat " " words)

let ticket_action = function
  | "start" -> JointReplay.TicketStarted
  | "acquired" -> JointReplay.TicketAcquired
  | "refused" -> JointReplay.TicketRefused
  | "prepared" -> JointReplay.TicketPrepared
  | "claim" -> JointReplay.TicketClaimed
  | "released" -> JointReplay.TicketReleased
  | "leaked" -> JointReplay.TicketLeaked
  | word -> invalid_arg ("unknown startup ticket action " ^ word)

let command = function
  | ["realm"; realm; imports] -> JointReplay.RealmDeclare (nat realm, csv realm_import imports)
  | ["lane"; lane; realm; protocol] -> JointReplay.LaneDeclare (nat lane, nat realm, nat protocol)
  | ["realm-placement"; component; realm; definition] ->
      JointReplay.RealmPlacement (nat component, nat realm, nat definition)
  | ["realm-admit"; roots] -> JointReplay.RealmAdmit (csv nat roots)
  | ["realm-root"; instance; component; root; realm] ->
      JointReplay.RealmRoot (nat instance, nat component, nat root, nat realm)
  | ["realm-route"; realm; request; service; dispatch; observed; provider; authority] ->
      JointReplay.RealmRoute (nat realm, nat request, nat service, mode dispatch,
        result observed, optional nat provider, optional pair authority)
  | ["realm-observe"; realm; service; observed; provider; authority] ->
      JointReplay.RealmObserve (nat realm, nat service, result observed,
        optional nat provider, optional pair authority)
  | ["joint-complete"] -> JointReplay.JointComplete
  | ["declare"; component; budget; deps; provisions; children; resources] ->
      JointReplay.Declare
        (nat component, declaration budget deps provisions children, csv nat resources)
  | ["declare-projected"; component; budget; deps; provisions; children; resources; projections; bases] ->
      JointReplay.DeclareProjected
        (nat component, declaration budget deps provisions children, csv nat resources,
          csv nat projections, csv nat bases)
  | ["declare-published"; component; budget; deps; provisions; children; resources; has_grants; projections; bases; members] ->
      let grants =
        if boolean has_grants then Some (csv nat projections, csv nat bases) else None in
      JointReplay.DeclarePublished
        (nat component, declaration budget deps provisions children, csv nat resources,
          grants, csv published_members members)
  | ["projection"; alias; base; activate; invoke; startup] ->
      JointReplay.ProjectionStartup (nat alias, nat base, csv nat activate, csv nat invoke, csv nat startup)
  | ["snapshot-seal"; generation; service; member; value] ->
      JointReplay.SnapshotSeal (nat generation, nat service, nat member, csv nat value)
  | ["snapshot-read"; generation; job; provider; service; member; value; authority] ->
      JointReplay.SnapshotRead
        (nat generation, nat job, nat provider, nat service, nat member, csv nat value, optional pair authority)
  | ["projection"; alias; base; activate; invoke] ->
      JointReplay.Projection (nat alias, nat base, csv nat activate, csv nat invoke)
  | ["projection-own"; generation; token; code; binding; position; priority; key; alias; member] ->
      JointReplay.ProjectedOwn (nat generation, nat token, owned code binding position priority,
        optional (csv nat) key, nat alias, nat member)
  | ["projection-start-call"; call; service; generation; ticket; alias; member] ->
      JointReplay.ProjectedStartCall (nat call, nat service, nat generation, nat ticket, nat alias, nat member)
  | ["projection-route"; request; caller; work; service; dispatch; observed; generation; alias; member] ->
      JointReplay.ProjectedRoute (nat request, optional nat caller, optional nat work,
        nat service, mode dispatch, result observed, optional nat generation, nat alias, nat member)
  | ["projection-observe"; service; observed; generation; alias; member] ->
      JointReplay.ProjectedObserve (nat service, result observed, optional nat generation, nat alias, nat member)
  | ["route"; request; caller; work; service; dispatch; observed; generation] ->
      JointReplay.Route (nat request, optional nat caller, optional nat work,
        nat service, mode dispatch, result observed, optional nat generation)
  | "invocation" :: id :: action -> JointReplay.Local (nat id, local_action action)
  | ["ordered-enter"; request; index; call] ->
      JointReplay.OrderedEnter (nat request, nat index, nat call)
  | ["ordered-next"; request; index; call; work] ->
      JointReplay.OrderedNext (nat request, nat index, nat call, nat work)
  | ["ordered-discard"; request; index; call] ->
      JointReplay.OrderedDiscard (nat request, nat index, nat call)
  | ["startup"; generation; ticket; action] ->
      JointReplay.StartupEvent (nat generation, nat ticket, ticket_action action)
  | words -> JointReplay.Lifecycle (lifecycle_command words)

let print_accepted accepted = Printf.printf "{\"accepted\":%b}\n%!" accepted

let for_lines consume =
  try
    while true do
      let line = String.trim (read_line ()) in
      if line <> "" then consume (String.split_on_char ' ' line)
    done
  with End_of_file -> ()

let source_binding word =
  match String.split_on_char ':' word with
  | ["a"; target; source] -> ScopeWord.Alias (nat target, nat source)
  | ["m"; target; source] -> ScopeWord.Project (nat target, nat source)
  | _ -> invalid_arg ("invalid source scope binding " ^ word)

let ordered_refusal joint = function
  | ["ordered-next-refused"; request; index; call; work] ->
      Some (OrderedHistory.observed_redemption joint (nat request) (nat index) (nat call)
        = Some (nat work))
  | _ -> None

let replay_with_ordered_refusal joint replay state words =
  match ordered_refusal (joint state) words with
  | Some accepted -> (accepted, state)
  | None -> replay state words

let marked_source_site word =
  match String.split_on_char ':' word with
  | [script; start_line; start_column; end_line; end_column] ->
      let coordinate word =
        let value = nat word in
        if value = 0 || value > 1_000_000_000 then invalid_arg "source range coordinate";
        value in
      let sl = coordinate start_line and sc = coordinate start_column in
      let el = coordinate end_line and ec = coordinate end_column in
      if el < sl || (el = sl && ec <= sc) then invalid_arg "source range order";
      SourceAttemptWire.site (nat script) sl sc el ec
  | _ -> invalid_arg "source range syntax"

let marked_source_path word =
  match String.split_on_char ';' word with
  | leaf :: via when List.length via < 256 ->
      SourceAttemptWire.path (marked_source_site leaf) (List.map marked_source_site via)
  | _ -> invalid_arg "source path syntax"

let marked_source_origin owner registry token =
  SourceFork.{ source_owner = nat owner; source_registry = nat registry;
               source_registration = nat token }

let replay_source_mark candidates state words =
  let refuse = (false, state) in
  let finish = function None -> refuse | Some next -> (true, next) in
  try
    match words with
    | ["source-repeat-candidate"; id; owner; registry; token; registration; first; next] ->
        let id = nat id in
        if Hashtbl.mem candidates id then refuse else
        let candidate = SourceAttemptWire.candidate (marked_source_site registration)
          (marked_source_origin owner registry token) (marked_source_path first) (marked_source_path next) in
        Hashtbl.add candidates id (candidate, None);
        (true, state)
    | [action; id; request; index; call; work; owner; registry; token; registration; path]
      when action = "source-mark-first" || action = "source-mark-refused" ->
        let id = nat id in
        let forward = action = "source-mark-first" in
        let mark = SourceAttemptWire.mark forward (nat request) (nat index) (nat call) (nat work)
          (marked_source_site registration) (marked_source_origin owner registry token)
          (marked_source_path path) in
        (match Hashtbl.find_opt candidates id with
         | Some (candidate, None) when forward ->
             (match SourceAttemptWire.first state candidate mark with
              | None -> refuse
              | Some next ->
                  Hashtbl.replace candidates id (candidate, Some mark);
                  (true, next))
         | Some (candidate, Some first) when not forward ->
             finish (SourceAttemptWire.refusal state candidate first mark)
         | _ -> refuse)
    | _ -> refuse
  with Invalid_argument _ | Failure _ -> refuse

let run_joint () =
  let state = ref JointReplay.initial in
  let candidates = Hashtbl.create 16 in
  let replay state = function
      | ["worker-invocation-release"; owner; ticket; acquired_owner; acquired_ticket;
         acquired; exited; exit_at; finish_at] ->
          (ExactResourceExit.check_invocation_release state (nat owner) (nat ticket)
            (nat acquired_owner) (nat acquired_ticket) (nat acquired) (nat exited)
            (nat exit_at) (nat finish_at), state)
      | ["worker-startup-release"; owner; ticket; acquired_owner; acquired_ticket;
         acquired; exited; exit_at; finish_at] ->
          (ExactResourceExit.check_startup_release state (nat owner) (nat ticket)
            (nat acquired_owner) (nat acquired_ticket) (nat acquired) (nat exited)
            (nat exit_at) (nat finish_at), state)
      | ["ingress-capture"; realm; lane; key; provider; owner; registration] ->
          (ExactIngress.check_capture state (optional nat realm) (nat lane) (nat key)
            (nat provider) (nat owner) (nat registration), state)
      | ["ingress-dispatch"; realm; lane; key; provider; owner; registration; opened; live;
         request; call; pins] ->
          (ExactIngress.check_dispatch state (optional nat realm) (nat lane) (nat key)
            (nat provider) (nat owner) (nat registration) (boolean opened) (boolean live)
            (nat request) (nat call) (csv nat pins), state)
      | ("source-repeat-candidate" | "source-mark-first" | "source-mark-refused") :: _ as words ->
          replay_source_mark candidates state words
      | ["source-fork"; parent; ticket; child; owner; registry; registration; receiver; bindings] ->
          let origin = SourceFork.{ source_owner = nat owner; source_registry = nat registry;
                                    source_registration = nat registration } in
          SourceFork.replay_source_fork state
            (nat parent) (nat ticket) (nat child) origin (csv source_binding bindings) (nat receiver)
      | ["source-mark-fork"; parent; ticket; child; owner; registry; token; registration; observed;
         expected_parent; expected_owner; expected_registry; expected_token; expected_registration;
         expected_path; receiver; bindings] ->
          (try
             let anchor = SourceAttemptWire.fork_anchor (nat expected_parent)
               (marked_source_site expected_registration)
               (marked_source_origin expected_owner expected_registry expected_token)
               (marked_source_path expected_path) (csv source_binding bindings) (nat receiver) in
             let mark = SourceAttemptWire.fork_mark (nat parent) (nat ticket) (nat child)
               (marked_source_site registration) (marked_source_origin owner registry token)
               (marked_source_path observed) in
             match SourceAttemptWire.fork state anchor mark with
             | None -> (false, state)
             | Some next -> (true, next)
           with Invalid_argument _ | Failure _ -> (false, state))
      | ["source-mark-provider-fork"; parent; ticket; child; caller; caller_work; lane; generation;
         observed_site; observed_path; anchor_parent; anchor_site; expected_path; receiver; bindings] ->
          (try
             let origin = SourceAttemptWire.provider_origin
               (nat caller) (nat caller_work) (nat lane) (nat generation) in
             match SourceAttemptWire.provider_fork state origin (nat parent) (nat ticket) (nat child)
               (marked_source_site observed_site) (marked_source_path observed_path)
               (nat anchor_parent) (marked_source_site anchor_site) (marked_source_path expected_path)
               (csv source_binding bindings) (nat receiver) with
             | None -> (false, state)
             | Some next -> (true, next)
           with Invalid_argument _ | Failure _ -> (false, state))
      | words -> JointReplay.replay_one state (command words) in
  for_lines (fun words ->
    let accepted, next = replay_with_ordered_refusal Fun.id replay !state words in
    state := next;
    print_accepted accepted)

let body_effect word =
  match String.split_on_char ':' word with
  | ["p"; service] -> DirectScopedBegin.Stage (nat service)
  | ["s"; component] -> DirectScopedBegin.Child (nat component)
  | _ -> invalid_arg ("invalid observed startup effect " ^ word)

let shadow_command = function
  | ["realm-root"; instance; component; root; _realm] -> Root (nat instance, nat component, nat root)
  | ["realm-route"; _realm; request; service; dispatch; observed; provider; _authority] ->
      Route (nat request, None, nat service, mode dispatch, result observed, optional nat provider)
  | ["declare"; component; budget; deps; provisions; children; _resources]
  | ["declare-published"; component; budget; deps; provisions; children; _resources; _; _; _; _]
  | ["declare-projected"; component; budget; deps; provisions; children; _resources; _; _] ->
      Declare (nat component, declaration budget deps provisions children)
  | ["route"; request; caller; _work; service; dispatch; observed; generation]
  | ["projection-route"; request; caller; _work; service; dispatch; observed; generation; _; _] ->
      Route (nat request, optional nat caller, nat service, mode dispatch,
        result observed, optional nat generation)
  | ["projection-own"; generation; token; code; binding; position; priority; "-"; _; _] ->
      Own (nat generation, nat token, owned code binding position priority)
  | ["projection-own"; generation; token; code; binding; position; priority; key; _; _] ->
      OwnOrdered (nat generation, nat token, owned code binding position priority, csv nat key)
  | words -> lifecycle_command words

let json_list encode entries = "[" ^ String.concat "," (List.map encode entries) ^ "]"

let json_scope = json_list (function
  | Rt root -> Printf.sprintf "[\"root\",%d]" root
  | Sp slot -> Printf.sprintf "[\"spawn\",%d]" slot
  | Re (handler, firing) -> Printf.sprintf "[\"reaction\",%d,%d]" handler firing)

let json_view = json_list (fun ((scope, service), provision) ->
  Printf.sprintf "[%s,%d,%d]" (json_scope scope) service provision)

let json_observation ((fiber, scope), view) =
  Printf.sprintf "{\"fiber\":%d,\"scope\":%s,\"view\":%s}"
    fiber (json_scope scope) (json_view view)

let json_binding ((fiber, pid), visible) =
  Printf.sprintf "{\"fiber\":%d,\"pid\":%d,\"visible\":%b}" fiber pid visible

let json_roots entries =
  json_list (fun (slot, component) -> Printf.sprintf "[%d,%d]" slot component)
    (List.sort compare entries)

let print_observation encode value =
  let observation = match value with None -> "null" | Some item -> encode item in
  Printf.printf "{\"observation\":%s}\n%!" observation

let run_shadow () =
  let rows = ref [] in
  let old_rows = ref [] in
  let state = ref None in
  let saved = ref None in
  let initial () = DirectScopedBegin.initial (List.rev !rows) in
  let current () =
    match !state with
    | Some current -> current
    | None ->
        let start = initial () in
        state := Some start;
        start
  in
  for_lines (function
    | [("row" | "old-row" as kind); component; budget; deps; provisions; children; body; fails] ->
        (match !state with
         | Some _ -> invalid_arg "reference rows precede the direct trace"
         | None ->
             let row : DirectScopedBegin.coq_Row = {
               declaration = declaration budget deps provisions children;
               body = csv body_effect body;
               fails = boolean fails;
             } in
             let table = if kind = "old-row" then old_rows else rows in
             table := (nat component, row) :: !table)
    | ["catalog-extension"] ->
        print_accepted (CatalogTransport.manifest_extension (List.rev !old_rows) (List.rev !rows))
    | ["premises"; ranks] ->
        let manifest = List.rev !rows in
        let ranks = csv pair ranks in
        Printf.printf "{\"totalProvision\":%b,\"rank\":%b,\"inheritedGlobals\":%b}\n%!"
          (DirectScopedPremises.manifest_total_provision manifest)
          (DirectScopedPremises.manifest_ranked manifest ranks)
          (DirectScopedPremises.manifest_globals_inherited manifest)
    | ["endpoint"] ->
        let here = current () in
        let roots = match ScopedEndpoint.endpoint_roots here with
          | None -> "null"
          | Some entries -> json_roots entries
        in
        Printf.printf "{\"certified\":%b,\"roots\":%s}\n%!" (ScopedEndpoint.endpoint_certified here) roots
    | ["endpoint-views"] ->
        let required_quiet, captures_fresh = CatalogOptional.endpoint_view_status (current ()) in
        Printf.printf "{\"requiredQuiet\":%b,\"capturesFresh\":%b}\n%!" required_quiet captures_fresh
    | ["optional-endpoint"] ->
        print_accepted (CatalogOptional.optional_endpoint_check (current ()))
    | ["save-endpoint"] ->
        saved := Some (current ());
        print_accepted true
    | ["reset"] ->
        state := Some (initial ());
        print_accepted true
    | ["agree"; ranks] ->
        (match !saved with
         | None -> invalid_arg "save the left endpoint before comparing"
         | Some left ->
             print_accepted (DirectAgreement.endpoint_agreement_check
               (List.rev !rows) (csv pair ranks) left (current ())))
    | ["agree-optional"; ranks] ->
        (match !saved with
         | None -> invalid_arg "save the left endpoint before comparing"
         | Some left ->
             print_accepted (CatalogOptional.optional_endpoint_agreement_check
               (List.rev !rows) (csv pair ranks) left (current ())))
    | ["fiber"; instance] ->
        print_observation json_observation (DirectScopedBegin.observe (current ()) (nat instance))
    | ["failure-view"; instance] ->
        print_observation json_view (DirectScopedBegin.observe_failure (current ()) (nat instance))
    | ["full-view"; instance] ->
        print_observation json_view (DirectScopedBegin.observe_optional_view (current ()) (nat instance))
    | ["binding"; generation; service] ->
        print_observation string_of_int
          (DirectScopedBegin.binding_pid (current ()) (nat generation) (nat service))
    | ["live-binding"; instance; service] ->
        print_observation json_binding
          (DirectScopedBegin.observed_binding (current ()) (nat instance) (nat service))
    | words ->
        let accepted, next = DirectScopedBegin.replay_one (current ()) (shadow_command words) in
        state := Some next;
        print_accepted accepted)


module Chronology = ChronologicalReplay.X
module Managed = Chronology.M

let chron_lease = function
  | "start" -> Managed.Start
  | "acquired" -> Managed.Acquired
  | "refused" -> Managed.Refused
  | "prepared" -> Managed.Prepared
  | "claim" -> Managed.Claim
  | "released" -> Managed.Released
  | "leaked" -> Managed.Leaked
  | word -> invalid_arg ("unknown reactive lease action " ^ word)

let chron_observation kind contents =
  match kind, contents with
  | "absent", "-" -> Chronology.Missing
  | "conflict", "-" -> Chronology.Conflict
  | "value", _ -> Chronology.Value (csv nat contents)
  | _ -> invalid_arg ("invalid reactive priority observation " ^ kind)

let chron_source lane provider position : Chronology.coq_Source =
  { lane = nat lane; provider = nat provider; position = nat position }

let vector parse word =
  if word = "!" then [] else List.map parse (String.split_on_char '/' word)

let source_grant word =
  match String.split_on_char ',' word with
  | [lane; provider; position; authorization] ->
      (chron_source lane provider position, optional pair authorization)
  | _ -> invalid_arg ("invalid grouped derive source " ^ word)

let observation_entry word =
  match String.split_on_char ':' word with
  | [kind; value] -> chron_observation kind value
  | _ -> invalid_arg ("invalid grouped observation " ^ word)

let reactive_draft watch draft event =
  Chronology.Reactive (Managed.DraftEventAt (nat watch, nat draft, event))

let chron_command = function
  | ["close-origin"; "sweep"; "-"] -> Chronology.StartSweep
  | ["visibility-cut"; "publish"; generation] ->
      Chronology.VisibilityBegin (Chronology.Published (nat generation))
  | ["visibility-cut"; "close"; generations] ->
      Chronology.VisibilityBegin (Chronology.Closed (csv nat generations))
  | ["visibility-end"] -> Chronology.VisibilityEnd
  | ["derive-provide"; generation; output; watch; lane; provider; position; authorization] ->
      Chronology.DeriveProvide (nat generation, nat output, nat watch,
        [(chron_source lane provider position, optional pair authorization)])
  | ["derive-provide-group"; generation; output; watch; sources] ->
      Chronology.DeriveProvide (nat generation, nat output, nat watch, vector source_grant sources)
  | ["data-own"; generation; token; lane; provider; position; priority; value; authorization] ->
      Chronology.OwnData (nat generation, nat token, chron_source lane provider position,
        (nat priority, csv nat value), optional pair authorization)
  | ["reactive"; "watch"; watch; owner; provider; lane; members] ->
      Chronology.Announce (Chronology.Opened (nat watch, nat owner, [(nat lane, nat provider)], [csv nat members]))
  | ["reactive"; "watch-group"; watch; owner; sources; groups] ->
      Chronology.Announce (Chronology.Opened (nat watch, nat owner, vector pair sources, vector (csv nat) groups))
  | ["reactive"; "revision"; watch; revision; members] ->
      Chronology.Announce (Chronology.Refreshed (nat watch, nat revision, [csv nat members]))
  | ["reactive"; "revision-group"; watch; revision; groups] ->
      Chronology.Announce (Chronology.Refreshed (nat watch, nat revision, vector (csv nat) groups))
  | ["reactive"; "close"; watch] -> Chronology.Announce (Chronology.Retired (nat watch))
  | ["reactive"; "attempt"; watch; revision; draft; kind; contents] ->
      Chronology.AttemptInput (nat watch, nat revision, nat draft, [chron_observation kind contents])
  | ["reactive"; "attempt-group"; watch; revision; draft; values] ->
      Chronology.AttemptInput (nat watch, nat revision, nat draft, vector observation_entry values)
  | ["reactive"; "publish"; watch; draft; revision] -> reactive_draft watch draft (Managed.Show (nat revision))
  | ["reactive"; "attempt-end"; watch; draft; ok] -> reactive_draft watch draft (Managed.EndAttempt (boolean ok))
  | ["reactive"; "lease"; watch; draft; ticket; action] ->
      reactive_draft watch draft (Managed.Lease (nat ticket, chron_lease action))
  | ["reactive"; "call"; watch; draft; call] -> reactive_draft watch draft (Managed.Call (nat call))
  | ["reactive"; "ack"; watch; draft; call] -> reactive_draft watch draft (Managed.Ack (nat call))
  | ["reactive"; "retire"; watch; draft] -> reactive_draft watch draft Managed.Retire
  | ["reactive"; "finish"; watch; draft] -> reactive_draft watch draft Managed.Finish
  | ["reactive"; "complete"] -> Chronology.Reactive Managed.Complete
  | words -> Chronology.Lifecycle (command words)

let publication_command = function
  | ["publication-declare"; watch; lane; provider; members] ->
      PublicationReplay.DeclarePublication (nat watch, nat lane, nat provider, csv nat members)
  | ["publication-open"; watch; draft; lease; parent; work; scope; lane; provider; projection] ->
      PublicationReplay.OpenPublication (nat watch, nat draft, nat lease, nat parent, nat work,
        nat scope, nat lane, nat provider, optional nat projection)
  | ["publication-member-start"; scope; work; watch; draft; lease; lane; provider; member] ->
      PublicationReplay.StartPublicationMember (nat scope, nat work, nat watch, nat draft,
        nat lease, nat lane, nat provider, nat member)
  | ["publication-close"; scope; watch; draft; lease] ->
      PublicationReplay.ClosePublication (nat scope, nat watch, nat draft, nat lease)
  | words -> PublicationReplay.Ordinary (chron_command words)

let print_catalog_rank state =
  let rows = JointReplay.D.declarations (JointReplay.direct state) in
  let sorted = JointReplay.R.fixed_catalog_order rows in
  Printf.printf "{\"ranked\":%b}\n%!" (Option.is_some sorted)

let publication_joint state = Chronology.base (PublicationReplay.timeline state)

let run_chronological () =
  let state = ref PublicationReplay.initial in
  let replay current words = PublicationReplay.replay_one current (publication_command words) in
  for_lines (function
    | ["ranked-catalog"] -> print_catalog_rank (publication_joint !state)
    | words ->
      let accepted, next = replay_with_ordered_refusal publication_joint replay !state words in
      state := next;
      print_accepted accepted)

let retirement_command = function
  | ["cleanup-queued"; generation] -> RetirementScheduling.EnqueueClean (nat generation)
  | ["retirement-pump-end"] -> RetirementScheduling.PumpEnd
  | words -> RetirementScheduling.Receipt (publication_command words)

let run_retirement_scheduling () =
  let state = ref RetirementScheduling.initial in
  for_lines (fun words ->
    let pending = (!state).RetirementScheduling.queued <> [] in
    let joint = publication_joint (!state).RetirementScheduling.publication in
    let (accepted, next), classified = match ordered_refusal joint words, words with
      | Some accepted, _ -> (accepted, !state), false
      | None, ["retirement-drained"] -> RetirementBarrier.replay_one !state, true
      | None, _ ->
          let command = retirement_command words in
          RetirementScheduling.replay_one !state command, DrainProfile.event_drainb command in
    state := next;
    Printf.printf "{\"accepted\":%b,\"queuePending\":%b,\"drainProfile\":%b}\n%!"
      accepted pending classified)

let run_retirement_blocks () =
  let state = ref RetirementScheduling.initial in
  let rec split current preceding = function
    | [] -> List.rev (List.rev current :: preceding)
    | "|" :: rest -> split [] (List.rev current :: preceding) rest
    | word :: rest -> split (word :: current) preceding rest in
  for_lines (fun words ->
    let commands = split [] [] words in
    let next =
      if List.exists (fun command -> command = []) commands then None
      else BlockParser.check_block !state (List.map retirement_command commands) in
    match next with
    | Some after -> state := after; print_accepted true
    | None -> print_accepted false)

let reaction_edge word =
  match String.split_on_char ':' word with
  | [component; service; access] -> {
      ReactionCheck.effect_component = nat component;
      subject_service = nat service;
      subject_projection = optional nat access;
    }
  | _ -> invalid_arg ("invalid reaction edge " ^ word)

let reaction_command = function
  | "declare-reactions" :: edges :: declaration ->
      ReactionCheck.DeclareReactions (command declaration, csv reaction_edge edges)
  | ["attach-reaction"; owner; subject; service; handler; component; instance] ->
      ReactionCheck.AttachReaction (nat owner, nat subject, nat service, nat handler, nat component, nat instance)
  | words -> ReactionCheck.Ordinary (command words)

let run_reactions () =
  let state = ref ReactionCheck.initial in
  let replay current words = ReactionStartup.replay_one current (reaction_command words) in
  for_lines (fun words ->
    let accepted, next = replay_with_ordered_refusal ReactionCheck.joined replay !state words in
    state := next;
    print_accepted accepted)

let reaction_scheduling_command = function
  | ["cleanup-queued"; generation] -> ReactionRetirement.EnqueueClean (nat generation)
  | ["retirement-pump-end"] -> ReactionRetirement.PumpEnd
  | ["retirement-drained"] -> ReactionRetirement.DrainBarrier
  | (("declare-reactions" | "attach-reaction") :: _) as words ->
      ReactionRetirement.Receipt (ReactionPublication.Ordinary (Chronology.Lifecycle (reaction_command words)))
  | words -> ReactionRetirement.Receipt (ReactionPublication.lift (publication_command words))

let run_reaction_retirement () =
  let state = ref ReactionRetirement.initial in
  let joint state = ReactionPublication.joined state.ReactionRetirement.publication in
  let replay current words = ReactionRetirement.replay_one current (reaction_scheduling_command words) in
  for_lines (fun words ->
    let accepted, next = replay_with_ordered_refusal joint replay !state words in
    state := next;
    print_accepted accepted)

let () =
  match Array.to_list Sys.argv with
  | [_] -> run_joint ()
  | [_; "shadow"] -> run_shadow ()
  | [_; "reactive"] -> run_chronological ()
  | [_; "retirement-scheduling"] -> run_retirement_scheduling ()
  | [_; "retirement-blocks"] -> run_retirement_blocks ()
  | [_; "reactions"] -> run_reactions ()
  | [_; "reaction-retirement"] -> run_reaction_retirement ()
  | _ -> invalid_arg "expected joint, shadow, reactive, retirement-scheduling, retirement-blocks, reactions or reaction-retirement replay"
