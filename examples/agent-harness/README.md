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

Each harness instance has its own runtime, workspace and SQLite location. This setup models
instance isolation. Tool modules admitted by the host can be mounted at run time. The
runtime admits each tool component ahead of installation. Realm and open incremental admission remain separate work.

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
