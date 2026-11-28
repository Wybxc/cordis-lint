# Agent Harness

The harness runs named workspace tools and records each session turn in SQLite. It uses a
deterministic local model that recognizes `read FILE` and `digest FILE`
among installed tool names. The file tools open actual file handles and return text or a SHA-256
digest.

Run from the workspace root with Node 22 or 24 and the built packages.

```sh
pnpm build
folder=$(mktemp -d)
mkdir "$folder/workspace"
printf 'release reviewed\n' > "$folder/workspace/release.txt"

pnpm --filter @cordis-lint/example-agent-harness start \
  --workspace "$folder/workspace" --database "$folder/sessions.sqlite" \
  --session review read release.txt

pnpm --filter @cordis-lint/example-agent-harness start \
  --workspace "$folder/workspace" --database "$folder/sessions.sqlite" \
  --session review --history
```

Pass `--catalog` to inspect the active tool directory or `--native` to
run the same workflow on Cordis 4.0.0-rc.13. An omitted database path uses in-memory
SQLite. Store durable session state outside the file workspace.

The managed harness gives registration, directory observation, policy reads and
writes, and tool invocation separate member projections. An authorization middleware
reads the tool policy before the audit and selected tool callback execute. A completion
subscriber receives committed session turns and can read the directory with its own
projection. In the integration test, its attempts to write or emit fail. Each chosen
tool runs in its caller's session scope and owns its file lease. The native adapter uses
Cordis effects for each registration and explicit bookkeeping to produce the same
directory counts, ordering, and cleanup. It waits for accepted calls when a tool unloads.

The integration test installs and removes real tool plugins at run time. A held Blue
request completes through its original file lease while a fresh request selects Green.
The test also covers duplicate tool registration, tied permission rules, exact directory
withdrawal, file-budget refusal, and workspace traversal. The application checks lexical
and resolved paths. Operating-system isolation and concurrent adversarial filesystem
mutation are outside that check's scope.

The CLI opens one harness with its own workspace and SQLite location. The Realm
integration also runs two harnesses side by side in a single managed runtime.

## Late plugins in one runtime

`node --test tests/integration/agent-realms.test.mjs` runs Alpha and Beta with separate
tool directories, policies and SQLite stores. The same shared Model provider serves both
tenants through an explicit imported projection. The native adapter shares that provider
between two isolated Cordis contexts.

The host admits a new plugin only in Alpha and mounts its audited reader and digest tool.
Beta retains its original generations, tool directory and session rows throughout.
After Alpha withdraws the reader, fresh requests select its original tool while the
already admitted request finishes using its old file lease. The managed test also checks
that a rejected batch leaves its valid plugin unadmitted.

## Versioned policy at startup

Run the paired SQLite policy and real file-index case with this command.

```sh
node --test tests/integration/agent-startup-policy.test.mjs
```

A provider seals a policy revision when it publishes. The compiler receives a startup-only
projection, reads that revision, and builds the allow-list index before its middleware can
accept a request. Editing the provider's live SQLite row leaves the sealed revision intact.
During source replacement, the fallback denies new tool calls until the new index publishes.

Both adapters discard an obsolete preparation and close its late file exactly once. The held
Blue request finishes through its original policy lease, while fresh calls follow the Green
policy. Native Cordis uses explicit version checks, captured data, and a pending-call set to
produce the same results and resource order.

## Lexical providers and fresh assembly

The lexical comparison runs Alpha and Beta in one Realm. Both branches instantiate the
same reader component. Alpha's reader uses the root profile and the middle journal.
Beta's reader uses the middle profile and the root journal. The HTTP responses come from
real SQLite connections.

The test replaces Alpha while one request holds its original bindings. Beta keeps serving
and remains in the same generations. After the old request drains, the replacement reaches
the same endpoint as assembling the surviving roots on a fresh runtime in a different
order. The native Cordis adapter produces the same responses and resource actions.

The name-only rank graph contains a cycle between the two middle components. The
fixture's scope-specialized declaration recovers a rank for these branches by distinguishing
the lexical providers and the reader's two placements.

The changing-catalog regression admits a new Alpha module while the earlier reader
still holds its SQLite leases. The admitted module becomes available for a later mount
at the same root slot. The old call finishes with its original dependencies and the
new mount matches a fresh runtime started with the final catalog and the same surviving
root slots. The replay inputs identify components, the Realm, and physical services
through their actual references in each runtime.
