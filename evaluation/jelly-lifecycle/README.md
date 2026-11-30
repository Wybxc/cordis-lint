# Jelly and Cordis lifecycle comparison

This experiment follows one ordinary Cordis application through an authored HTTP callback, an asynchronous SQLite provider method, and its managed child scope. The application fixture is pinned by source SHA-256. Its separate loopback HTTP oracle observes two requests. One keeps the previous SQLite generation alive while a replacement handles the new request. Each resource is released after the child, provider, and request acknowledgments tied to its own generation.

`provider-entry.mjs` is the smaller program analyzed by Jelly. It uses the same provider definitions with SQLite in memory, invokes both authored branch paths through the same real Cordis dispatch, and checks each response. It also records the provider and child delivery and resource release. The independent loopback execution exercises the additional retire, replace, and old-call overlap.

| Layer | Input and reported result                                                                                                                                                                                                                                                                  |
| ----- | ------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------ |
| A     | The current Cordis source analyzer. Reports its existing selected property verdicts. The analyzer exposes no general call graph for these queries.                                                                                                                                         |
| B     | Pinned Jelly with ordinary JavaScript and TypeScript modeling. Counts exact source-span target matches and reports registration controls separately. Lifetime status is Unknown.                                                                                                           |
| C     | The same Jelly build and entry with authenticated Cordis framework candidates. Counts raw or added target matches and identifies the subset of explicitly modeled delivery candidates. Lifetime status is Unknown.                                                                         |
| D     | Applies the existing provider-specific source refinement to the matching candidates from C. A successful refinement reports the exact provision and guarded child-work paths conditional on runtime admission, physical view, and structured work. General scope lifetime remains Unknown. |

Target coverage is counted separately for ordinary JavaScript calls and framework dispatch sites. The rows record only targets observed in this controlled execution. Additional candidates measure search burden and remain unclassified outside the observed schedules. Missing targets say that this run of the static tool did not recover an observed graph edge. A declaration-site callback target alone cannot establish delivery. Neither runtime observation nor a candidate graph establishes completeness for arbitrary application behavior.

## Observed result

| Exact observed targets                             | B · raw Jelly | C · with framework candidates |
| -------------------------------------------------- | ------------: | ----------------------------: |
| Ordinary helper sites                              |           2/2 |                           2/2 |
| Framework sites with the right target span         |           1/3 |                           3/3 |
| Framework sites with a modelled delivery candidate |           0/3 |                           3/3 |

The ordinary Cordis analyzer already verified the two source async-work sites and left three broad lifetime checks Unknown. Raw Jelly matched the render function at the aliased fork and the callbacks at their authored registration sites. The full host dispatch and provider request had no raw target. The augmented graph recovered both and identified the fork as a child-scope candidate. D recovered the guarded source paths independently and kept general lifetime Unknown. Node 22 and 24 gave the same source and runtime identities and the same target counts.

## Reproduce

Use a built checkout of this repository and the exact Jelly checkout at `62e60eb4fd5b991c5bf4cfc992f018984f560ea4` (version `0.13.0`). The [existing external analyzer experiment](../lifecycle-analyzer-tools/README.md#reproduction) describes building that pinned engine. No registry calls occur during the comparison.

```sh
pnpm build
node evaluation/jelly-lifecycle/compare.mjs --jelly /absolute/path/to/jelly --output /tmp/jelly-cordis-provider.json
```

Both Jelly phases run on the same disposable, byte-identical copies of the application inputs and built Cordis runtime. The JSON includes the independent source and runtime evidence, both graph projections, property results and elapsed time per layer. RSS samples give the process footprint immediately before and after each layer. Earlier layers and the shared TypeScript program can contribute to later RSS values. Treat these timings as diagnostic observations from one run.

## Agent FileHandle control

Add `--with-agent` to run the same comparison with the existing Agent Harness and a real temporary workspace file. The independent [Agent file-lifetime observer](../../verification/conformance/agent-file-lifetime.mjs) authenticates the scenario’s source, exact JavaScript handles and managed lease objects, and await boundaries. It covers native compensation before handoff, normal transfers across provider replacement, and cancellation between source return and the framework acquiring the returned file. The benchmark records the exact owner, selected registration, resource ticket, and physical outcome for each role.

Raw Jelly recovers the import call to `fileLease`. The framework model pairs the two authored driver methods at `scope.acquire`, including the joined callback through `withWorkspaceOutcome`. Jelly sends the supported fulfilled lease record to the release formal and recovers the exact `lease.close()` target. The augmented graph matches all three observed code targets, up from one in raw Jelly. D uses the production handoff decision on the exact graph from C. The runtime observer supplies independent physical evidence in a separate report field.

| Agent FileHandle property                | A · source analyzer                    | B · raw Jelly | C · Cordis candidates | D · audited refinement                                            |
| ---------------------------------------- | -------------------------------------- | ------------- | --------------------- | ----------------------------------------------------------------- |
| Observed source target matches           | Unavailable                            | 1/3           | 3/3                   | 3/3 from C                                                        |
| Source handoff on successful native open | Verified under the intrinsic contracts | Unknown       | Unknown               | Verified under the same contracts, with four audited source slots |
| Physical close fulfillment               | Host contract                          | Host contract | Host contract         | Host contract                                                     |

D audits acquisition, the imported factory call, private lease delivery, and the release callback's close call. The diagnostic cost of D includes the finite coverage audit and the verdict. It reuses C's solver result. The experiment removes each of the four slots in turn from that result and requires D to identify the missing evidence as Unknown. The close target stays present when acquisition, the factory call, or the private transfer is removed. These controls measure the evidence gate. The runtime observer exercises actual cleanup and leaves the host close contract separate from static certification. General scope lifetime remains Unknown.

```sh
node evaluation/jelly-lifecycle/compare.mjs --jelly /absolute/path/to/jelly --with-agent \
  --with-agent-fault --output /tmp/jelly-cordis-agent.json
```

The fault control copies the same app and runtime, then replaces the file factory body after the successful native open with a literal throw. A and D report Refuted conditional on that open. B and C provide candidate graphs and leave the handoff property Unknown. The exact throw is sufficient source evidence for the refutation, so D can report it with the private release and close slots still Unknown.
The source analyzer from `e3fa4ec` returned Unknown on the same fault input.
The detection change comes from the new source-path check. The Jelly audit
adds a separate requirement for the positive protected-transfer result.

The independent runtime probe observes one reserved ticket, a refusal, and acknowledgment. It checks that the same real file descriptor still identifies the workspace file after application teardown, then closes it. Its observations remain in the oracle field and play no part in the static verdict. This is a controlled defect in a copy of the application.

## DSH tool publication

This comparison uses the unchanged Free Search integration. An authenticated settings edit changes the published tool while an earlier turn still holds its previous draft. The source check selects the derivation builder, the publication callback, and the three calls to the held operation table. [DSH fixture and dependency lock](../../examples/dsh-free-search-settings/README.md)

| Layer                  | Exact source targets | Typed deliveries | Publication result                                    |
| ---------------------- | -------------------: | ---------------: | ----------------------------------------------------- |
| A · source analyzer    |          Unavailable |      Unavailable | Conditional ownership of the joined callback          |
| B · raw Jelly          |                  2/5 |              0/5 | Unknown                                               |
| C · Cordis candidates  |                  5/5 |              5/5 | Unknown                                               |
| D · audited refinement |           5/5 from C |       5/5 from C | Verified conditional on an admitted exact publication |

Raw Jelly recovers the two literal callback targets. The framework model adds the three method calls through the facade for the held publication. D also requires independent source evidence for the same member and returned operation table. The check assumes a fresh non-thenable record and standard Promise and property descriptor semantics. Removing any typed delivery or substituting a different member or record returns Unknown. Complete source lifetime remains Unknown.

The isolated runtime probe separately verifies three actual turns and nine member calls. The held turn stays on the older draft within the same provider generation and continues after the fresh turn closes. The probe uses the real DSH settings editor, prompt assembly and SQLite-backed tool. Its receipts are reported alongside the static results. [Rocq replay of the coupled fixture](../../examples/dsh-free-search-settings/README.md#replay-the-coupled-lifecycle)

Use Node 24 or later and the same [loopback isolation](../../examples/dsh-free-search-settings/README.md#run) as the fixture.

```sh
pnpm build
npm --prefix examples/dsh-free-search-settings/fixture ci --ignore-scripts --legacy-peer-deps
node evaluation/jelly-lifecycle/publication-compare.mjs \
  --jelly /absolute/path/to/jelly --output /tmp/jelly-cordis-dsh-publication.json \
  --candidate-output /tmp/jelly-cordis-dsh-candidates.json
opam exec -- node verification/conformance/jelly-coverage-audit.mjs \
  --publication-capture /tmp/jelly-cordis-dsh-candidates.json
```

## DSH two-ended tool restrictions

The unchanged DSH fixture attaches a scoped tool restriction through
two opaque handles. The same helper uses the same `runtime.install` site
for both endpoint roles. Its three callers supply distinct owner and
subject paths, including a replacement at a previously occupied slot.
[DSH fixture and teardown schedules](../../examples/dsh-free-search-settings/README.md#two-ended-withdrawal-of-a-dsh-tool-restriction)

| Layer                  | Selected attachment                                                  | Refusal callback |
| ---------------------- | -------------------------------------------------------------------- | ---------------- |
| A · source analyzer    | Authored authority candidate with three caller contexts              | Unknown          |
| B · raw Jelly          | Three helper calls and the runtime method, zero child activations    | Unknown          |
| C · Cordis candidates  | One child activation target and nine contextual delivery roles       | Unknown          |
| D · audited refinement | Verified conditional on admission of both exact endpoint generations | Unknown          |

Both Jelly runs enable its built-in object spread model. The comparison
keeps the raw component candidate sets for both handles and measures the
independently matched owner, subject and activation roles for each caller. Removing any of the nine deliveries, swapping
an endpoint or replacing its caller context prevents verification while
the raw call graph stays the same. The nested refusal assertion stays
outside the selected static profile.

The independent runtime probe first runs the original fixture with its
default API. It reruns the same fixture with observers that forward to
the actual Cordis runtime and checks the same attachment triples and
cleanup effects. It observes one subject-first, one owner-first and one
dual-endpoint teardown across 111 direct and 170 chronological receipts.
In each case the reaction child finishes and is removed before endpoint
cleanup finishes. Five attempted attachments are refused without changing
the runtime state. They include attachment through the old subject handle after its slot
has been reused. [Rocq reaction replay](../../verification/README.md#dual-endpoint-reaction-replay)

Use Node 24 or later with the pinned Jelly engine and DSH packages.

```sh
pnpm build
npm --prefix examples/dsh-free-search-settings/fixture ci --ignore-scripts --legacy-peer-deps
node evaluation/jelly-lifecycle/reaction-compare.mjs \
  --jelly /absolute/path/to/jelly --output /tmp/jelly-cordis-dsh-reactions.json \
  --candidate-output /tmp/jelly-cordis-dsh-reaction-candidates.json
```

## Notebook SQLite startup

This comparison uses the unchanged Notebook startup in `examples/lifecycle-effects/app.ts`.
The authored witnesses identify the startup callback, the driver acquire method, the
named release function, its fresh lease allocation, and the staged Notes service.

| Layer                  | Exact task and acquire targets | Startup route result                                   |
| ---------------------- | -----------------------------: | ------------------------------------------------------ |
| A · source analyzer    |                    Unavailable | Startup lifetime, effects and effect count are Unknown |
| B · raw Jelly          |                            1/2 | Unknown                                                |
| C · Cordis candidates  |                            2/2 | Four typed deliveries available for audit              |
| D · audited refinement |                     2/2 from C | Verified conditional on the exact admitted startup     |

The audit checks the task, acquire, private fulfillment to release, and staged service
as separate deliveries. The report records the authentic API, non-thenable lease and
standard Promise premises. Six controls remove individual typed deliveries or substitute
a lease allocation or staged service. Each returns Unknown at the affected slot while
the ordinary candidate graph stays the same. Whole-body lifetime requires separate evidence.

The runtime probe uses the same Notebook source, a temporary SQLite database, and
loopback HTTP. Its 163 receipts include one published generation, a readiness exception
with compensation before handoff, and a closing generation that receives and releases
a late lease. Only the ready generation publishes. Disposal waits for the late release,
and the note written by the published generation remains in the database. The separate
blue-green fixture records 539 receipts for SQLite, a file index, and a listener, including
reverse cleanup of distinct resources after a stale attempt.
[Structured startup replay](../../verification/README.md)

```sh
pnpm build
node evaluation/jelly-lifecycle/startup-compare.mjs \
  --jelly /absolute/path/to/jelly --output /tmp/jelly-cordis-notebook-startup.json \
  --candidate-output /tmp/jelly-cordis-notebook-startup-candidates.json
```

## Notebook managed timer delivery

The comparison analyzes the unchanged Notebook application. Its observer periodically
flushes pending notes, reads the SQLite generation through `scope.use(Notes)`, and passes
the timer's abort signal to the configured flush callback. The source-side demands
identify the observer activation, the interval call and callback, the configured delay
and `ref: false`, and the precise `generation` implementation in `startup.provide(Notes, …)`.

| Layer                  | Exact authored targets | Timer route result                                |
| ---------------------- | ---------------------: | ------------------------------------------------- |
| A · source analyzer    |            Unavailable | Timer callback lifetime and host work are Unknown |
| B · raw Jelly          |                    1/2 | Callback candidate found, provider target Unknown |
| C · Cordis candidates  |                    2/2 | Callback and scoped provider delivery are modeled |
| D · audited refinement |             2/2 from C | Verified conditional on the exact admitted timer  |

The result concerns delivery through the admitted timer scope and the captured provider
view. The flush callback's completion, the scheduler's wall-clock progress, and delivery
of any particular native notification remain separate obligations. The comparison
opens each typed delivery in turn, substitutes a delay site, ref option, member, and
provider declaration, and removes the typed provider edge. The ordinary candidate
graph stays the same. Each control returns Unknown at the affected slot. C measures
the project inspection, including report assembly. D measures the audit and
refinement using the existing candidate graph.

The runtime probe runs separately against SQLite and loopback HTTP. The old observer
starts flushing note 1 and holds its exact SQLite generation across a restart request.
A second note waits through several timer periods before the old observer flushes it
at shutdown. The old accepted callback acknowledges before the timer token is withdrawn
and the old database closes. The replacement observer binds the new SQLite generation
and flushes note 3. A native timeout control starts retirement after Node selects a
notification and verifies that the retired callback never enters. A failed activation
records a timer without publishing or arming it. A live peer still receives its single
notification. These are runtime observations alongside the static comparison.
[Managed timer replay](../../verification/README.md)

```sh
pnpm build
node evaluation/jelly-lifecycle/timer-compare.mjs \
  --jelly /absolute/path/to/jelly --output /tmp/jelly-cordis-notebook-timers.json \
  --candidate-output /tmp/jelly-cordis-notebook-timer-candidates.json
```

## Notebook multicast delivery

A Notebook HTTP request inserts a note into SQLite. The database's scoped
provider operation emits `Notes.created` to the built-in observer and an
independently installed audit component. The comparison runs the unchanged
[application](../../examples/lifecycle-effects/app.ts) with both listeners.

| Layer                  | Targets at the emission | Selected static result                                        |
| ---------------------- | ----------------------: | ------------------------------------------------------------- |
| A · source analyzer    |             Unavailable | General handler scope ownership remains Unknown               |
| B · raw Jelly          |                     0/2 | Both listener arguments appear at their passive registrations |
| C · Cordis candidates  |                     2/2 | Two framework-modeled dispatch candidates                     |
| D · audited refinement |              2/2 from C | Verified conditional on exact runtime admission               |

D checks each exact registration and its dispatch separately. Removing either
listener's typed evidence, or replacing its callback with the other listener's,
leaves the audited result Unknown while the ordinary candidate graph still
lists both targets. The conditional claim concerns the identified callbacks
when the runtime admits them. The full dynamic audience, callback termination,
and the effects of application-supplied callback bodies remain outside it.

A separate runtime process performs two real HTTP posts. The first admits both
listeners. The audit holds its invocation open while retirement begins and the
second post reaches only the observer. The retired audit retains access to its
SQLite generation until it acknowledges, even though it rejects its first
delivery. Both inserts persist, and the audit finishes retiring after its
acknowledgment. The comparison records the runtime observations separately from
the four static configurations.

```sh
pnpm build
node evaluation/jelly-lifecycle/multicast-compare.mjs \
  --jelly /absolute/path/to/jelly --output /tmp/jelly-cordis-notebook-multicast.json
```

To check the recorded candidate evidence with the extracted Rocq coverage
auditor, capture the same project through the CLI. The audit reconstructs the
demands from the current source and compares the TypeScript and Rocq decisions.

```sh
node packages/eslint-plugin-cordis/bin/cordis-lint.mjs candidates \
  --jelly /absolute/path/to/jelly --project examples/lifecycle-effects/tsconfig.json \
  --entry evaluation/jelly-lifecycle/multicast-entry.mjs --base-dir . \
  --multicast --format json > /tmp/notebook-multicast-candidates.json
opam exec -- node verification/conformance/jelly-coverage-audit.mjs \
  --multicast-capture /tmp/notebook-multicast-candidates.json
```

## Full Agent Harness under a solver budget

This comparison uses the production `main.ts`, including its dynamic native
fallback. At the same 640 MiB V8 old-space limit, the full solver exhausts its
budget on both Node 22 and 24. When only the native `cordis` dependency is
opaque, Jelly completes 49 modules and 1,041 functions. Both authored harness
factories are visible at the CLI call. The native context constructor stays
external, and the augmented graph retains the typed middleware and multicast
targets. Both strict runs return Unknown.

```sh
pnpm build
node evaluation/jelly-lifecycle/full-agent-compare.mjs \
  --jelly /absolute/path/to/jelly --output /tmp/jelly-full-agent.json
```

The existing projected multicast auditor can also take a `candidates`
snapshot from that entry with `--multicast --jelly-opaque-package cordis`.
It reconstructs the source facts and checks that an incomplete engine cannot
certify them even when the exploratory candidates match.

## Native resource handoff

The unchanged Notebook opens SQLite in a startup driver. If preparation fails
before the lease is returned, the driver passes the exact lease to the same
release function it gives the runtime. The Agent Harness uses a FileHandle
factory with an awaited close. Both drivers must protect resources after
successful allocation and before the runtime can take ownership.

On the Notebook, raw Jelly finds two of four authored callable addresses.
The startup callback address is recorded as an external use candidate.
The direct compensation is the only role raw Jelly covers. The Cordis model
adds the owning startup and acquire edges, and binds the private release to
the exact lease flowing out of the acquire callback. Refinement checks all
four roles under the stated source contracts. Six substitutions and removals
each produce Unknown. Native constructor and close identity come from the
source contract.

The runtime probe separately tests a successful transfer, a synchronous setup
throw, and an awaited setup rejection using SQLite and loopback HTTP. The
exceptional variants have the same startup refusal receipts. The protected
driver closes the original connection. The omitted compensation and the
compensation of a new connection to the same database each leave the original
connection usable. The report also includes the existing Agent FileHandle
probe. The static data and the independent physical observations are available
as separate fields.

```sh
pnpm build
node evaluation/jelly-lifecycle/resource-handoff-compare.mjs \
  --jelly /absolute/path/to/jelly --output /tmp/jelly-cordis-notebook-resource-handoff.json \
  --candidate-output /tmp/jelly-cordis-notebook-resource-handoff-candidates.json
node verification/conformance/native-resource-handoff-evidence.mjs
opam exec -- node verification/conformance/native-resource-handoff-parity.mjs
```

## Built-in process driver

All four configurations use the TypeScript text-transform application and
its installed Cordis runtime. The comparison checks the authored
`processDriver(...)` call, the acquire method of the returned driver, and
the transfer of the private lease to the release method on that same
driver. The driver record and lease record have distinct allocation sites.
[Application](../../examples/managed-process/app.ts)

| Layer                 | Observed result                                                                                                                                                                                                                                                                           |
| --------------------- | ----------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------- |
| A · source analyzer   | Verifies framework ownership after successful acquisition, conditional on invocation admission and standard Node child-process intrinsics.                                                                                                                                                |
| B · raw Jelly         | Finds the exact driver factory. The invocation acquire edge and private lease transfer remain Unknown.                                                                                                                                                                                    |
| C · Cordis candidates | Adds the typed acquisition edge to the driver's exact acquire method and flows the private lease to its release formal. The adapter supplies identity-preserving `Object.freeze` projections for the installed driver and lease records.                                                  |
| D · coverage audit    | Covers the three exact source demands on C's graph. Removing the typed edge or the ordinary factory target, substituting the driver record for the private lease, changing the release target, or marking the engine incomplete yields Unknown. General process lifetime remains Unknown. |

The runtime probe runs the same source twice with real child processes.
It checks that the native close and reaping of each direct child precede
managed release of its own lease and acknowledgment of its child scope,
on normal completion and after cancellation. The report records these
observations separately from the static results. Both analyses use the
same pinned Jelly build, entry, and TypeScript project. Node 22 and 24
matched all source digests, graph results, and runtime event counts.
The elapsed time for A covers source analysis of a loaded TypeScript
program. C includes project loading and engine execution. D reuses C's
result and measures just the selected coverage audit.
[Physical runtime probe](../../verification/conformance/managed-process-source.mjs)

```sh
pnpm build
node evaluation/jelly-lifecycle/process-driver-compare.mjs \
  --jelly /absolute/path/to/jelly --output /tmp/jelly-managed-process.json \
  --candidate-output /tmp/jelly-managed-process-candidates.json
opam exec -- node verification/conformance/jelly-coverage-audit.mjs \
  --process-capture /tmp/jelly-managed-process-candidates.json
```

The second command compares the TypeScript coverage audit with the extracted
Rocq decision for the captured graph and two incomplete controls. Generate
the capture in the same checkout as the audit so the file identities match.

## Agent ordered middleware

The Agent Harness registers three handlers for one ordered executable.
The declared priority selects permission, audit, then the tool handler,
even though installation occurs in reverse order. The audit independently
authenticates the selector, phase-specific projections, callback operands,
first dispatch, and the two authored successors.

| Layer                  | Exact source targets | Contribution to the route check                                  |
| ---------------------- | -------------------: | ---------------------------------------------------------------- |
| A · source             |                    — | Affine bounds of 1, 1, and 0 on the authored handlers            |
| B · raw Jelly          |                  3/6 | Finds callback operands at registration                          |
| C · Cordis model       |                  6/6 | Adds the first invocation and both adjacent successors           |
| D · audited refinement |           6/6 from C | Verifies the candidate route under exact selection and admission |

The first continuation passes a replacement request. The second uses the
current request. Registration evidence binds the callable operand.
Successor evidence requires a typed edge under the selected scoped route.
The result allows short circuits. All eight graph or source controls
return Unknown at the affected obligation.

The independent runtime probe uses SQLite and a real workspace file.
Three requests enter only the permission handler and discard both
reserved successor frames. Two requests enter all three frames. The
file-size denial exercises the replacement request across the implicit
continuation. A policy update denies a new request while a previously
admitted request still holds its file. The older request subsequently
closes exactly that file and persists its transcript.

The analysis entry is the unchanged typed `app.ts` module. The runtime
probe calls its exported harness. A check rooted at the full command-line
`main.ts` reached Jelly's worker heap limit while exploring its native
Cordis fallback.

```sh
pnpm build
node evaluation/jelly-lifecycle/middleware-compare.mjs \
  --jelly /absolute/path/to/jelly --output /tmp/jelly-agent-middleware.json \
  --candidate-output /tmp/jelly-agent-middleware-candidates.json
```

## Agent multicast through projected permissions

The Agent Harness creates separate projections from the same Tools protocol.
The session driver may publish `completed` from a child invocation scope.
The journal observer may register for that member. The experiment traces the
projection used by the publisher, the driver callback and child scope, and
the separately granted projection used by the subscriber. Both Jelly runs
start from the same executable fixture that opens SQLite and reads a real
workspace file. [Application](../../examples/agent-harness/app.ts)

| Layer                  | Targets at the emission | Selected static result                              |
| ---------------------- | ----------------------: | --------------------------------------------------- |
| A · source analyzer    |             Unavailable | General handler obligations remain Unknown          |
| B · raw Jelly          |                     0/1 | The observer appears at its passive registration    |
| C · Cordis candidates  |                     1/1 | Adds the authored observer as a delivery candidate  |
| D · audited refinement |              1/1 from C | Both roles covered conditional on runtime admission |

The audit checks registration and delivery separately. Removing the typed
delivery or changing either projection, the child scope, or the listener
callback leaves the corresponding result Unknown. The ordinary candidate
graph still contains the callback in each of these controls. A source-only
control changes the driver's invocation to a separate projection with an
identical mask and no declared grant. TypeScript accepts this source and
the route remains Unknown.

The runtime fixture installs a second subscriber and holds one of its
calls open. The first completed turn reaches both subscribers. While the
second subscriber retires, a fresh turn reaches only the journal observer.
The held call keeps its original Tools generation until it acknowledges.
The runtime rejects publication through the subscription-only projection
and acquisition through an ungranted alias with the same declared member
mask. The runtime trace is independent evidence for physical delivery and
retirement. [Runtime fixture](./agent-multicast-entry.mjs)

```sh
pnpm build
node evaluation/jelly-lifecycle/agent-multicast-compare.mjs \
  --jelly /absolute/path/to/jelly --output /tmp/jelly-agent-multicast.json \
  --candidate-output /tmp/jelly-agent-multicast-candidates.json
opam exec -- node verification/conformance/jelly-coverage-audit.mjs \
  --projected-multicast-capture /tmp/jelly-agent-multicast-candidates.json
```

## Audit source call coverage

```sh
CORDIS_JELLY_ROOT=/absolute/path/to/jelly node --test evaluation/jelly-lifecycle/*.test.mjs
```

The coverage tests build demands before running Jelly. The SQLite Provider
has two caller paths and a child delivery under each path. All four slots
are covered. Removing either helper target, dropping the typed child edge
while preserving the raw code target, or adding a wrong-phase target leaves
the affected path Unknown. The overlay from Jelly still comes from a
context-insensitive graph. The authored demands distinguish the contexts.

The Agent covers four slots, for acquisition, factory call, private release
delivery, and the returned lease's close method. The audit also requires the
authored record allocation on the private release slot. Deleting the transfer,
substituting an allocation, or preserving the wrong close receiver leaves
coverage Unknown. A rejected acquisition contributes no private value. An
additional open question about native fulfillment remains Open. Independent
runs validate physical cleanup before transfer and on cancellation.

```sh
node packages/eslint-plugin-cordis/bin/cordis-lint.mjs candidates \
  --jelly /absolute/path/to/jelly --project examples/agent-harness/tsconfig.json \
  --base-dir . --entry evaluation/jelly-lifecycle/agent-entry.mjs --strict --format json
```

The unchanged Agent fixture exits 0 with all four selected routes covered.

## Published DSH Windows MCP baseline

The static baseline reads the unchanged JavaScript of `dsh-windows-mcp@0.2.11`.
It checks the hashes of the package manifest and all ten shipped JavaScript modules
before copying them into a temporary analysis project. The fixture lockfile
selects the same published package used by the runtime comparison.

```sh
pnpm build
npm --prefix examples/dsh-windows-mcp/fixture ci --ignore-scripts
node evaluation/jelly-lifecycle/dsh-windows-mcp-baseline.mjs \
  --package examples/dsh-windows-mcp/fixture/node_modules/dsh-windows-mcp \
  --jelly "$CORDIS_JELLY_ROOT"
```

The native migration audit emits `CL4000` plus two `CL4005` Unknown
obligations. They locate the suspension before the first mirror attempt
and the awaited attempt from which a retry can resume. The direct effects
check emits `CL6000`. The default Jelly framework model discovers zero
Cordis route bindings. The ordinary graph independently matches the
lexical attempt helper for both source slices. The whole native lifecycle
verdict stays Unknown. The pinned engine completes with nine modules, 284
functions, zero errors, and 28 warnings. The baseline analyzes the package
without importing it or supplying a DSH host.

The script also queries the pinned solver at exact locations in those bytes.
These queries supply coordinates. The engine provides the candidate functions.

| Published call site                                                       | Pinned Jelly observation                          |
| ------------------------------------------------------------------------- | ------------------------------------------------- |
| `index.js:1213`, detached prepare installation                            | `updater.js:442`, installation entry              |
| `index.js:1240`, cancel request                                           | `updater.js:539`, cancellation entry              |
| `updater.js:468`, install-time probe                                      | `mirrors.js:152`, mirror probe                    |
| `updater.js:478`, per-mirror attempt                                      | `updater.js:344`, attempt entry                   |
| `updater.js:369`, start attempt                                           | `dependency.js:241`, process creation wrapper     |
| `index.js:982` and `index.js:1410`, host injection and route registration | Mapped sites with empty function candidate sets   |
| `updater.js:545` and `dependency.js:257`, child kill and spawn            | External calls with empty function candidate sets |

The probe and attempt edges identify a useful cancellation analysis slice.
Establishing post-cancel work requires the ordering of the suspension, the
cancel request, and the later attempt. Child release additionally requires a
close observation for the same child. The selected error and close listener
sites expose callback candidates while these ownership and ordering
obligations stay Unknown. The baseline counts only the audit's static
conclusions.

The managed counterpart uses the same analyzer on the authored installer.
The plain effects check identifies the `attempt.acquire(ProcessResource, …)`
site as conditionally Verified when the invocation is admitted and the
acquisition succeeds. The pinned engine covers the installed driver factory,
the acquisition method, and the private lease transferred to release. Strict
checking still exits 1 for the complete project. The measured report has 6
Verified obligations and 10 Unknown obligations, including the scope body
and the host's `started` callback.

```sh
node packages/eslint-plugin-cordis/bin/cordis-lint.mjs check \
  --effects --strict --format json \
  --project examples/dsh-windows-mcp/fixture/tsconfig.json \
  --entry examples/dsh-windows-mcp/fixture/managed-updater.ts \
  --base-dir . --jelly "$CORDIS_JELLY_ROOT"
```

The static evidence is scoped to the authored lease handoff. The late-probe
and cancellation schedules, native child close, and teardown ordering use
the separate runtime and replay evidence.

### Cancellation controls

The source audit checks the phase field of one lexically owned, own-data
record. It records the active and cancellation writes, a selected
suspension, and the attempt helper. The two source slices carry premises
for the live factory instance, normal resumption, and nonreentrant phase
updates. The result reports a recognized local guard or a missing guard
along that path. Raw Jelly contributes only the candidate helper. The
report leaves native invocation identity, host scheduling, and
acquisition and close of the underlying process open.

| Authenticated source variant              | Local check before first attempt / retry | Actual late child / retry             |
| ----------------------------------------- | ---------------------------------------- | ------------------------------------- |
| Published bytes                           | Missing / missing                        | Yes / yes                             |
| Same phase check at loop head             | Present / present                        | No / no                               |
| Same phase check after the probe only     | Present / missing                        | No / yes                              |
| Guard of a different record               | Unresolved / unresolved                  | Yes / yes                             |
| Opaque callback receives the phase record | Unresolved / unresolved                  | No / no with the cooperative callback |

The opaque control passes the mutable record to a callback. This run uses
a callback that only observes the phase. The test keeps that observation
separate from the static verdict.

```sh
CORDIS_JELLY_ROOT=/absolute/path/to/jelly \
  node --test evaluation/jelly-lifecycle/dsh-cancellation.test.mjs
```

## Published Prime Memory Worker payload

This comparison stages the exact package-local Worker sources from
`dsh-prime-memory@0.26.72`. It checks the published hashes and uses one
authored host component to describe the launch. The same authored host,
Worker bytes and Node environment feed the source and Jelly runs.

Plain Jelly sees the host application and leaves all eight Worker call
probes unmapped. The framework run binds the installed driver and opens a
separate Jelly analysis for the Worker entry. In the pinned run it parses
30 archived modules and records 62 candidate loads. Those include
`node:worker_threads` and the published `./sqlite.js` implementation.

The independent source inventory also records the authored
`createRequire` sites for SQLite and optional native extensions. Those
loads are outside the observed Jelly journal. The published payload's
read-only judgment stays Unknown. Small controls exercise a supported
read, a direct durable write and an opaque import. The comparison only
analyzes these sources and checks that the on-disk artifacts match.

```sh
pnpm build
npm --prefix examples/dsh-prime-memory-worker/fixture ci --ignore-scripts --legacy-peer-deps
node evaluation/jelly-lifecycle/prime-memory-worker-compare.mjs \
  --jelly /absolute/path/to/jelly --controls
```

[Worker CLI options](../../docs/reference/cli.md#inspect-worker-payloads) ·
[Runtime migration and startup failure comparison](../../examples/dsh-prime-memory-worker)
