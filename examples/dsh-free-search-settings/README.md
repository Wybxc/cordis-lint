# Migrating the DSH Free Search settings editor

This example migrates the two POST routes behind the settings editor in
`dsh-free-search@0.9.82`. It compares a native Cordis profile running the unmodified
plugin with a Cordis Safe profile using owned route callbacks. Both use the published
DSH WebServer, Connection session authentication, SettingsForms, ConfigEditor, and
Loader on temporary profiles. [Settings routes](https://github.com/DDDMUC/dsh-free-search/blob/adbbcbb2b91bf1b73b6535db8b24b0c33a6ceddb/lib/index.js#L975-L1016)
· [Report and stock-host scenarios](https://github.com/Wybxc/cordis-rocq/blob/dd021defaa23d6320e5d7af2507484c12b3276f9/checker/real/README.md)

## Run

Use Node 24 or later. The launcher runs the two profiles in a child process with
a private home, cache and credential store. It uses `sandbox-exec` on macOS and a
loopback-only network namespace on Linux. The Linux launcher needs user/network
namespaces, `unshare`, and `ip`. The comparison has been run on macOS. Package
installation fetches lockfile dependencies before the isolated execution begins.

```sh
pnpm --filter cordis-safe build
npm --prefix examples/dsh-free-search-settings/fixture ci --ignore-scripts --legacy-peer-deps
npm --prefix examples/dsh-free-search-settings/fixture test
```

## What it checks

- Both editors return the same settings metadata, redaction fields, revisioned write
  results, and error replies. The test renames Schemastery's process-local schema
  identifiers before it compares the complete schema graph. It signs in through
  the normal DSH browser-session flow and verifies that a `promptLanguage` edit
  reaches the actual profile YAML. Unauthenticated, invalid-body, wrong-method,
  unexposed-namespace, and stale-revision requests exercise the existing policy.
- The native plugin remains active when another owner has already registered the
  exact mutation route. The competing handler answers the request. Restarting
  `systemPrompt` after an explicit remount leaves an active native plugin with
  the describe route gone.
- The managed listener reserves one ingress seat per pathname. Two managed owners
  produce HTTP 409 in both registration orders. Neither handler executes, and
  the other route stays available. Removing the competing owner restores the
  mutation route.
- A real profile file lock holds an admitted mutation. After a logical provider
  restart is requested, the old generation drains and the stable HTTP listener
  refuses fresh editor requests. The admitted write completes after the lock is
  released. The editor binds to a new generation without reinstalling the plugin.

The managed adapter owns the two exact-path registrations and the profile-facing
generation. The published HTTP listener and native settings services stay live
during that logical restart. Settings edits are durable business effects.
Coexistence with additional native route owners would require those owners to share
the same ingress authority. [Managed ownership and scope](fixture/managed-routes.ts)

## Provenance

The native side loads the unmodified npm release. The managed side checks the
SHA-256 of the same release's `lib/index.js` and adds an export for its private
route factory in a temporary package copy. The original handler bodies and Config
schema are used in both profiles. The new loader entry exposes the published
schema and leaves route registration to Cordis Safe. The fixture covers the
settings read/write pair. The plugin's search, credential-management, and
maintenance routes remain separate workflows.

The published packages are MIT-licensed. The fixture installs the pinned DSH
`0.2.2-rc.5` components and Cordis `4.1.0`. The upstream notices are included with
the installed packages and the temporary copy. [Plugin license at the pinned source](https://github.com/DDDMUC/dsh-free-search/blob/adbbcbb2b91bf1b73b6535db8b24b0c33a6ceddb/LICENSE)
· [DSH source repository](https://github.com/deepseek-ai/deepseek-harness)
· [Dependency lock](fixture/package-lock.json)

## One profile from settings edit to tool invocation

The coupled comparison connects the same authenticated settings editor to the
published plugin's `cache_search` tool in each profile. Run it after the installation
above.

```sh
npm --prefix examples/dsh-free-search-settings/fixture run test:coupled
```

On native DSH, the persisted edit changes the same live `promptLanguage` reference
inside the same plugin fiber. The native tool registry and system prompt assembly
both show the new language. [Published tool registration](https://github.com/DDDMUC/dsh-free-search/blob/adbbcbb2b91bf1b73b6535db8b24b0c33a6ceddb/lib/research.js#L1375-L1415)
· [Published volatile setting](https://github.com/DDDMUC/dsh-free-search/blob/adbbcbb2b91bf1b73b6535db8b24b0c33a6ceddb/lib/index.js#L1259-L1267)

The managed HTTP bridge and tool publication share one Cordis Safe runtime and one
native DSH profile. A host-owned worker reads the committed profile revision when
DSH emits `settings/document-updated`. The revision drives a derived publication
of the actual tool definition. Real DSH prompt assembly and execution both consume
that definition. The managed profile's native tool registry stays empty.

The test pauses a turn after English prompt assembly, writes Chinese through
the real HTTP editor, and verifies the new revision on disk. A fresh turn uses the
Chinese publication. The paused turn finishes with its English publication on both
sides of the SQLite query. Both results and model-visible schemas match the native
baseline. The test also confirms that a stale revision cannot undo the setting.
This run uses the two supported languages and the upstream process-global SQLite
cache. The operating system isolation and test coverage are the same as above.
[Coupled comparison](fixture/coupled.mjs)
· [Publication lease](fixture/managed-tools.ts)

## Replay the coupled lifecycle

Install Rocq and OCaml and initialize the pinned submodule. After building
Cordis Safe and installing the fixture dependencies above, run the verifier from the repository root.

```sh
git submodule update --init formal/cordis-rocq
npm --prefix examples/dsh-free-search-settings/fixture run verify:coupled
```

The verification command extracts the checker from the pinned local sources and
runs the coupled HTTP and SQLite case in the same loopback isolation. The suite
runs offline once the dependencies and submodule are present. You can also pass
the absolute path to a `direct_lifecycle_replay` executable extracted from the
same checkout as an argument after `--`.

To include the fixture in the rest of the workspace's verification suite,
run `CORDIS_VERIFY_DSH=1 pnpm verify` from the repository root. It uses the
same chronological checker as the other lifecycle tests.

The verifier replays the managed runtime's real chronology after complete
teardown. It checks each receipt and `joint-complete`, including the published
draft held by each English and Chinese turn. It also requires the checker to
reject three changes inserted separately into that same recorded trace. They
attempt to open a future draft, redirect an admitted operation to the new draft,
and close the old lease early. All unmodified receipts still have to be accepted.
The verifier prints counts and deletes its temporary receipt file.

The replay covers managed lifecycle transitions, scope work, and publication
leases. The running fixture supplies the evidence for DSH authentication, the
profile edit, and the SQLite query. [Replay implementation](fixture/verify-coupled.mjs)
· [Reference checker](../../verification/README.md)

## Native baseline for scoped tool restrictions

Run this in-process comparison after the same dependency installation.

```sh
npm --prefix examples/dsh-free-search-settings/fixture run test:scoped-tools
```

The fixture uses the published DSH Scope and Tools services with two independent
Cordis scopes. Equal filters in one scope have independent exact disposers.
Closing a plugin lifts its own filter while the subject scope remains live.
Closing the scope first removes its filters and private registrations while the
plugin remains live. The sibling and global tool views remain intact.

This measures native DSH tool visibility and disposal through the Scope API.
A full Agent and managed interoperation with Cordis Safe have separate lifecycle
obligations, including sequencing the foreign scope's actual teardown after
managed withdrawal. [Scope fixture](fixture/scoped-tools.mjs) ·
[Upstream scoped reaction case](https://github.com/alpha-beta-eta/cordis-rocq/blob/7917602eace732fc7fec99fe100d217ebd829f21/docs/EDSL.md#L560-L623)

## Two-ended withdrawal of a DSH tool restriction

Run after the same fixture installation and workspace build.

```sh
npm --prefix examples/dsh-free-search-settings/fixture run test:scoped-reactions
```

The host attaches a Cordis Safe reaction to a plugin and one exact generation
of a published DSH scope. Two scopes export the same protocol at equal priority.
An attachment hides the native echo tool only in its intended scope, while
the sibling and unscoped views keep their own visibility. An independent native
filter survives withdrawal of the managed reaction.

The test holds the real DSH restriction's disposer during scope-first,
plugin-first, and same-turn retirement. During the pause the targeted scope's
local tool remains registered. The disposer runs once, then native scope disposal
can remove the local tool. Once retirement is requested, the host refuses a new
attachment to the closing endpoint. A new scope installed at the same root slot
receives a different generation and starts with its own tool visibility.

The fixture uses real DSH Scope and Tools packages and synthetic in-process tools.
It exercises registry visibility and teardown without opening an Agent, profile,
or model connection. [Managed fixture](fixture/scoped-reactions.mjs)

## Native tool ingress

A cached DSH tool definition can stay reachable after its managed
registration retires. The test installs the published DSH Scope, Tools,
and Native Executor in a single in-process host. The
adapter forwards the execution signal and returns the captured managed
invocation's result to the native executor.

The old tool starts an owned local process. Its execution wrapper supplies
another signal, while the host cancels the original caller's signal. The
managed child loses its ability to start new work. The test holds process
release while a replacement with the same native tool name completes. The
old and fresh requests reuse one wire call ID and have distinct native
execution tokens. An old resolved tool set cannot call the replacement,
and an open cached managed ingress cannot select a different registration.

A second test keeps the native registration and resolved tool set unchanged.
It pauses native execution, restarts the managed provider, then releases the
request. The cached ingress refuses admission. With live dispatch as the
control, the same request enters the replacement provider. Another test
withdraws and reinstalls the identical DSH tool definition and function.
The old ToolSet rejects the reused registration, while the new ToolSet
admits it.

The old native batch and managed ingress close remain pending until the
old child has been reaped and the exact managed invocation has
acknowledged. The captured ingress owns admission and drainage. The host
owns withdrawal of its native registry entry.

```sh
pnpm build
npm --prefix examples/dsh-free-search-settings/fixture ci --ignore-scripts --legacy-peer-deps
npm --prefix examples/dsh-free-search-settings/fixture run test:tool-ingress
```

With the pinned Jelly engine available, inspect the two authored adapters
from the repository root.

```sh
node packages/eslint-plugin-cordis/bin/cordis-lint.mjs candidates \
  --strict --format json --jelly "$CORDIS_JELLY_ROOT" --base-dir . \
  --project examples/dsh-free-search-settings/fixture/tsconfig.tool-ingress.json \
  --entry examples/dsh-free-search-settings/fixture/managed-tool-ingress-evidence.mjs
```

Each `hostForwardings` row identifies an authored capture, its adapter,
and the candidate delivery to the managed handler. The raw Jelly graph
has zero targets at that invocation in this fixture. The augmented graph
contains one managed handler candidate. Strict mode reports `Unknown`
for the native boundary. The running fixture observes
the exact DSH registration and verifies that the handler receives the
same argument object from the native executor. Set `CORDIS_VERIFY_DSH=1` to replay both the
ordinary lifecycle and the ingress receipts. The extracted Rocq checker
rechecks selection at capture and dispatch. The receipt checks join drain
completion with acknowledgement of the captured calls. [Runtime API](../../docs/reference/runtime.md#capture-a-callback-for-a-host-registration) ·
[Conformance checker](../../verification/conformance/native-tool-ingress.mjs)
