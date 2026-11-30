# cordis-lint

`eslint-plugin-cordis` installs the `cordis-lint` executable. It checks finite lifecycle plans,
analyzes direct effects, and audits migration candidates. TypeScript checks read compiler bindings
and inline declarations without loading the project's modules. See the [API reference](api.md) for
programmatic entry points.

## Commands

```sh
cordis-lint init
cordis-lint check --effects --project tsconfig.json --format json
cordis-lint inspect --effects --project tsconfig.json --entry src/assembly.ts --format json
cordis-lint compile --project tsconfig.json --entry src/plan.ts --export plan --output plan.json
cordis-lint check cordis.plan.json --strict
cordis-lint check a.plan.json b.plan.json --strict --format json
cordis-lint check scoped.plan.json --scoped --strict
cordis-lint inspect scoped.plan.json --scoped
cordis-lint check --project tsconfig.json --strict --format sarif
cordis-lint check --project tsconfig.json --native --format sarif
cordis-lint explain CL1012
cordis-lint inspect cordis.plan.json --format json
```

## Check JSON or TypeScript plans

`check` takes one or more explicit JSON plan files or a single TypeScript configuration. With no
explicit input it checks `tsconfig.json` if present, then `cordis.plan.json`. With `--scoped`, the
default input is `cordis.plan.json`. In a TypeScript plan
declaration, import `definePlan` or `defineScopedPlan` directly from `cordis-safe` and call it with inline data in
a top-level `const`. A project scope that includes sources without a recognized plan can produce
unknown coverage. Pass a TypeScript configuration scoped to plan declarations for a strict plan check. For JSON, pass `--scoped` to check or inspect a scoped declaration
with its roots, dependency kinds and exports. TypeScript checking selects the model from
the constructor binding. `CL1033` identifies a spawn or reaction edge whose parent is missing a
global dependency that its child must inherit. A component function requires its own elaboration evidence.
The checker reports CL5001 when that evidence is missing, and reports CL5002 or CL5003
for recognized ambient operations in the render source.

## Check direct effects

Use `check --effects` with a TypeScript project to analyze components written with the direct
[`defineComponent` API](components.md). Reports contain separate source obligations for synchronous activation, scope lifetime,
managed effects and effect bounds. The typed ESLint `cordis.configs.effects` preset may also
report definite refusals as you edit.

The immediate host-effect scan skips branches ruled out by literal conditions, including
short-circuited expressions. Coverage of other conditions and full function reachability
depends on the supported analysis fragment.

Known host operations directly in module code, such as installing a process listener,
produce a separate CL6006 `module-initialization` Unknown obligation at the operation
site. An imported project source can contribute this obligation even when the component
callbacks verify. Strict CLI checks fail while that obligation is Unknown. The ESLint
direct-effects rule reports Refused diagnostics, so CL6006 does not add an editor error.
Calls through opaque initializers and dependencies outside the TypeScript source audit
still require separate evidence.

An `async-work-ownership` obligation describes a particular scheduling site. A successful
`withScope` admission owns the child until it drains, including when the call is used as
a statement. Source-joined promise evidence states the standard scheduler assumption.
A CL6008 refusal identifies the raw scheduling site and the expression that captures
invocation authority beyond synchronous exit. Host callback completion and physical resource release have
their own obligations.

For a startup or invocation that selects the installed `processDriver`, ownership
evidence includes the source factory and the driver's direct-child-close contract.
The claim is conditional on successful admission and standard Node process
intrinsics. Actual child exit and stream closure remain runtime observations.
CL6024 leaves the driver contract Unknown when a managed acquisition of
`ProcessResource` selects an opaque or structurally compatible custom driver.
General resource ownership is checked independently.

The same check recognizes the installed `workerDriver` for `WorkerResource`
and for a startup acquisition. Its evidence records the successful-release
contract for the exact Worker exit. The Worker script, any work that escapes
its thread, and synchronous activation acquisitions require separate evidence.

CL6009 identifies a supported callback path that submits a genuine
`node:fs/promises.open` task and drops the corresponding completion. A
`native-file-work` obligation includes the exact open site, helper path,
and the source completion boundary. Verified says that completion is joined
on the covered path. An opaque handoff remains Unknown. These checks assume
the standard Node file builtin and, where reported, the standard Promise
intrinsics. Awaiting allocation establishes that allocation boundary.
Closing the file, handling failure, and releasing a managed driver still have
separate contracts.
[Native file ownership examples and measurements](../../benchmarks/corpora/native-file-work)

CL6010 concerns release of an exact acquired file. It can identify an
unjoined close, a close directed at a different acquisition, or a covered
exit that skips closure. A `native-file-release` result includes the
acquisition, the boundary, and any resolved close and competing acquisition.
Verified establishes a joined close on covered finite completion paths.
Physical closure requires the canonical close operation to fulfill. A
driver result is conditional on the runtime admitting the corresponding
lease. A wrong-target witness with two acquisition sites requires both
opens to reach the selected path.
[Native release and failure examples](../../benchmarks/corpora/native-file-release)

CL6027 identifies a managed release callback that discards the Promise from
an inspectable method on the exact acquired lease. The
`resource-release-completion` evidence includes the scope call, paired
callbacks, factory, method and source boundary when resolved. Verified
establishes that a covered release completion waits for that Promise to
settle. Refuted identifies the discard if the call is reached. The report
records runtime admission and method-stability assumptions. Physical
release requires the method’s external contract.
[Real grouped cleanup comparison](../../evaluation/shared-semantics/README.md#managed-release-completion)

A `native-file-handoff` obligation links a managed acquisition to an
inspectable native file factory and its exact lease inverse. Verified
covers a supported finite setup failure that awaits compensation and a
successful return that transfers the lease to the runtime. The evidence
identifies the native open, protected setup, compensation, returned lease
and release sites. It assumes standard Node file and JavaScript
intrinsics. Physical closure depends on native close fulfillment.
[Agent Harness source and accepted ownership history](../../verification/conformance/agent-file-lifetime.mjs)

The static checker follows genuine Cordis imports, immutable method and service aliases,
plain literal data, branches and acyclic helpers whose bodies it can inspect. The closed
callback fragment covers scope-owned registry calls, registry provisions, and spawns with
primitive configuration and a known component reference. Registered callbacks must use
plain data and their own scope. The checker counts a conservative upper bound across
branches and compares activation counts with the declared runtime limit. A synchronous
return convention can be verified independently of the other obligations.
Recognized startup scope callbacks get separate obligations. The checker can
report stale activation authority, an escaped startup scope or a release driver
capturing that scope. It leaves general startup termination, detached work and
driver contracts unknown.

The `startup-read-authority` obligation follows immutable aliases to the exact
declared service or projection and checks that it has published startup members.
`CL6004` identifies known authority violations. Opaque identities and uncertain
declarations remain Unknown. A verified read site establishes its declared grant.
Optional availability and termination of the whole job have separate obligations.
The analysis distinguishes the expiring startup facade from a copied immutable value.

The `derivation-authority` obligation checks the exact declared references and readable
priority members for all inputs in an inline tuple. It also checks the declared output protocol.
`CL6005` identifies a proven violation at the corresponding input when available. An opaque
tuple remains Unknown. The prepare callback gets separate effect and lifetime
obligations, including checks for returning or retaining its acquisition authority.
The bounded-effects obligation records the per-attempt lease limit as a runtime guard.
The guard caps admitted starts. Whether a builder stays within the limit, its drivers honor
their contracts and its work terminates can still be Unknown.

For genuine ordered protocol members, the checker counts one managed activation
effect when it can inspect a closed tuple key, admissible order descriptor, and
local handler declaration. The `ordered-continuation` obligation checks direct
uses of an authentic handler's `next` parameter, including immutable local
aliases. The checker evaluates closed primitive comparisons and follows
`&&` and `||` in JavaScript evaluation order. A runtime `typeof value === 'number'`
guard allows it to relate subsequent comparisons of the same immutable value
against the same numeric threshold. It accounts for `NaN` as unordered.
A TypeScript annotation alone leaves relational coercion open. Calls through
known closures read the defining invocation's bindings. A later initializer
can supply a binding from that same invocation. A read before initialization
leaves the result Unknown.

Closed activation callbacks use the same primitive comparisons for
conditionals and short-circuit operators, including nullish coalescing.
The effect bound includes effects of evaluating the condition and takes the
maximum across open branches. A fixed structural word requires agreement
between those branches.

For the supported callback fragment it reports `continuationUpperBound: 0`
or `1`. A repeated attempt with a feasible source
path emits CL6007 and records the call sites. The JSON field
`conditionalOn: "admitted-invocation"` scopes the obligation to an admitted
handler body. For example, a registration rolled back during activation
has no runtime invocation. An unresolved path, opaque forwarding, deferred
references and reflective evaluation can leave the obligation Unknown.
When the analysis follows the same continuation to two possible attempts,
`continuationCandidate` records their source ranges and the helper calls that
lead to each attempt. Helper paths run from the handler to the attempt, so two
calls through one helper have distinct paths. `openPremises` records unresolved
steps such as branch selection and settlement of an awaited result. The verdict
stays Unknown until there is sufficient evidence for the applicable property.
Middleware completion and external I/O have separate obligations.
Calls through a recognized activation configuration path can report
`host-contract` evidence. The `completion` field describes whether the
handler awaits or returns the call's result. The host still needs to account
for work it creates outside that result. A scoped capability passed to the
callback produces a separate no-retention obligation with its source range.
The report leaves these obligations Unknown and names the needed host contracts.
[Measured continuation cases](../research/lifecycle-analysis-design.md#first-measured-comparison)

Recognized literal capability projections retain separate activation, invocation and startup masks.
Source assembly ranks their single physical dependency and includes the distinct grants in
the row. At a genuine projected registration, the analysis can follow the handler and
report a definite scope escape.
A returned scope or facade also produces CL6002 when the analysis can follow
an immutable alias or ESM export to a synchronous function that returns its single
parameter unchanged. Mutable bindings, CommonJS forwarders, and opaque function
bodies remain outside this inference.

A recognized `withPublication` call adds separate `publication-scope` obligations. The
analyzer reports escapes of the callback's facade and methods through supported returns,
assignments and aliases. The runtime checks the binding, the current publication, and exact
facade access. Evidence of body termination and host operation behavior is still required.

The source assembly inspector accepts placements such as
`Object.freeze([Object.freeze({ component: Root, realm: Tenant })])`.
It resolves recognized `defineRealm` declarations to their physical lanes and records
the exact import authorities. Mutable placement records and opaque Realm identities
remain Unknown. Typed calls to `runtime.admit` and `runtime.lifecycleTraceIdentity`
on a recognized runtime are host operations. `CL6003` reports recognized lifecycle waits
inside activation, managed business, cancellation, and resource release callbacks. It traces
supported calls through immutable local and imported helpers, including passing the
invocation scope or its signal to a listener-registration helper and destructuring an
authentic scope's signal. The evidence records the call sites. A business callback can request retirement with `runtime.requestDispose(handle)`
and let the host wait for teardown.

A verified obligation reports the named property under runtime declaration admission and
ordinary JavaScript semantics. Startup success, graph admission, and arbitrary captured
configuration remain separate from these source facts. Unknown callees, property access on
arbitrary inputs, captured mutable objects, resource drivers, and recursive or unbounded
code can leave obligations unknown. Registered business callbacks can use ordinary async I/O
in the runtime. Their external effects require their own evidence. `--strict` accepts an effect
audit when every source obligation is verified, and rejects refusals or remaining unknowns.

The JSON effect report includes `structuralWords` for the ordered `provide`, `provideAsync`,
and `spawn` projection of normally returning activations. A word is exact when the analyzed paths
agree on order and immutable reference origins. Disagreeing paths and unresolved operations
report an unknown word with its source location.

## Audit native cancellation

`check --native` uses CL4005 when it finds a selected post-suspension path
toward an attempt without a guard on the same captured phase. The report
distinguishes the first attempt from a retry after an awaited attempt.
The typed ESLint native lifecycle rule uses the same source audit.

In `candidates --format json`, `nativeCancellation` records those source
slices and whether the ordinary Jelly graph matches the local helper.
The native lifecycle obligation remains Unknown even when the helper
matches or a local guard is recognized. Its source evidence identifies the
phase record, suspension, attempt, and assumptions about normal completion
and reentry. [Published updater comparison](../../evaluation/jelly-lifecycle/README.md#published-dsh-windows-mcp-baseline)

### Captured host callbacks

With a Jelly-backed `candidates --format json` run, `hostForwardings`
identifies supported adapters built from a successful `captureCallback`
result. Each entry records the adapter's execution-signal argument and
whether it returns or awaits the managed invocation. For supported
literal keys, `deliveries` names the matching managed registration and
handler for the same protocol member. A `modeled` delivery means Jelly
found the factory calls and propagated the handler's registration operand.
Native admission, physical selection, signal lineage, native settlement
and teardown remain `Unknown`.
[DSH example](../../examples/dsh-free-search-settings#native-tool-ingress)

## Inspect Jelly candidates

Use `candidates` to see possible framework calls in a TypeScript project. Supply
a checkout built at the pinned Jelly revision. The project configuration
supplies the TypeScript program. The entry path is relative to the analysis
base directory, which defaults to the directory containing the configuration.

```sh
cordis-lint candidates --jelly /path/to/jelly --project tsconfig.json \
  --entry src/main.ts --format json
```

The report gives the ordinary Jelly targets, framework-supplied candidates,
and source findings related by their authored location. Each finding keeps
its own phase and conditions. The framework entries distinguish registration from dispatch and identify
the slot that receives a synthetic scope during candidate analysis. The
selected provider generation and transfer of an acquired lease require
independent evidence. Missing or unmapped calls can leave coverage open.
Callback options may share a namespace across members. The report keeps
those lookups open until it can establish the namespace identity.
Scoped call candidates also use the exact service or projection reference in
the component's declared permissions. An alias of that reference works. Two
separate projections with the same members remain distinct. When the source
cannot establish authority, the report records `open-authority`.
The JSON report includes a `coverage` result for the source call requirements
the analyzer can identify. Those include private resource leases and calls
to the installed Node process driver. The analyzer API also accepts
explicitly selected Provider entry paths.
For an inline resource driver, Jelly can pass the supported fulfilled
record to its paired release callback. The private release requirement
matches the acquisition callback, release callback and authored lease
allocation. The scope's public result keeps its own value flow.
Missing exact targets, unknown source operations, incomplete solver results,
and additional targets without source evidence produce Unknown. A target at
the same source position cannot satisfy a different authored caller slot.

Add `--strict` to exit 1 when this coverage is Unknown, including when the
program supplies no supported requirements. A covered report accounts for
the selected call routes. The `handoffs` field pairs each local source judgment
with the coverage of its own four call slots.
[Build and compare the pinned engine](../../evaluation/jelly-lifecycle/README.md)

### Bound Jelly execution

Each run uses a separate Node process. It defaults to a 60 second deadline
and a 768 MiB V8 old-space limit. Set `--jelly-timeout` in seconds and
`--jelly-memory` in MiB to tune the solver. The memory setting applies to V8
old-space in that process. The TypeScript compiler and native allocations have
their own memory use.

A terminated solver yields an empty candidate result with
`engine.diagnostics.stopped`. `check` reports CL6023. A strict check exits 1
and still reports independently established source errors. An unavailable
or incompatible engine reports a setup error.

Use repeatable `--jelly-opaque-package <name>` flags to keep specific
dependencies opaque. This keeps the rest of the graph available for
candidate discovery. The report lists the selected package names and
keeps candidate certification Unknown. For example, to explore the
full Agent Harness entry while leaving its native Cordis dependency opaque,
run the following from the repository root.

```sh
cordis-lint candidates --jelly /path/to/jelly --project examples/agent-harness/tsconfig.json \
  --base-dir . --entry examples/agent-harness/main.ts --middleware --multicast \
  --jelly-opaque-package cordis
```

`createJellyEffectsConfig` accepts the corresponding `timeoutSeconds`,
`memoryLimitMiB`, and `opaquePackages` options. With strict lint enabled,
CL6023 appears on the checked source even when the project's entry file is
outside the ESLint file set.
[Build the pinned Jelly engine](../../evaluation/jelly-lifecycle/ENGINE.md)

### Check direct effects with Jelly coverage

```sh
cordis-lint check --effects --project tsconfig.json --jelly /path/to/jelly \
  --entry src/main.ts --strict --format json
```

The ESLint `createJellyEffectsConfig` factory uses this project analysis
for selected lint files and reports stale snapshots as CL6019.
[Configure Jelly in ESLint](../../packages/eslint-plugin-cordis/README.md#jelly-project-checks)

The check runs the regular direct-effects analysis on the project and requires
extra call coverage for each verified FileHandle handoff. It checks the managed
acquire entry, factory call, private release with its lease allocation, and
close method. If evidence is missing, CL6012 identifies the first uncovered
slot. JSON output records the result on the obligation as `jellyCoverage`.
Each successful handoff remains conditional on successful open and the stated
intrinsic contracts. Physical close still requires host evidence.

CL6011 identifies a different case. The source checker found an unconditional
literal throw immediately after opening the file, before the driver could pass
its lease to the runtime or close the handle. This source finding appears in
regular checks and the ESLint `direct-effects` rule. Opaque initialization still
needs separate evidence. The Jelly-backed check preserves other source
obligations, including Unknowns about effects unrelated to the handoff.

A direct SQLite startup driver can also receive a resource-handoff verdict.
The source check follows the connection into a fresh lease and verifies that
the exceptional path calls the same release function on that lease before
throwing. When Jelly is selected, the check requires the owning startup,
acquire, private release, and compensation routes, even without `--startups`.
CL6018 identifies missing candidate coverage. CL6017 reports a source
witness that throws after allocation without compensating or transferring.
Cases outside the supported source profile stay Unknown.

Both resource profiles are conditional on successful allocation and their
native contracts. A reported compensation route identifies the exact
resource and its close call. Actual release depends on the host call
succeeding. [Compare the SQLite and FileHandle experiments](../../evaluation/jelly-lifecycle/README.md#native-resource-handoff)

For the installed `processDriver` and `workerDriver`, Jelly tracks which factory
result reaches the acquire call and which private lease reaches the paired release method.
The report records this coverage as `jellyCoverage` alongside the
conditional source ownership verdict. When coverage is Unknown, CL6025
identifies the missing route at the acquire call. Strict CLI and ESLint
checks report this lack of evidence. Worker exit, process exit and pipe closure
are host observations. [Run the process comparison](../../evaluation/jelly-lifecycle/README.md#built-in-process-driver)

### Inspect Worker payloads

Add `--workers` to `candidates` or a Jelly-backed `check --effects`.
For a supported managed launch, the analyzer resolves the script from a
file URL tied to the author's module or from an absolute path. A relative
string uses the runtime working directory and keeps the entry open.
Jelly analyzes the bound script separately with its own parse and resolution
observations. It records candidate module loads and their source sites.

The `workerPayloads` report separates launch coverage, the Worker module
graph and the read-only source judgment. A covered read-only entry requires
the exact installed driver and private lease, matching Worker bytes, and
the closed source profile under the stated Node assumptions. A direct
write in a supported prefix is evidence against the read-only profile.
Applications that intentionally write durable data can establish their
own effect contract. CL6026 keeps strict Worker certification open when
the read-only profile or its module coverage is open.
[Published Prime Memory comparison](../../evaluation/jelly-lifecycle/README.md#published-prime-memory-worker-payload)

Add `--publications` to `candidates` or a Jelly-backed `check --effects` to
select publication leases. The audit checks the derivation builder, lease
callback, and authored member calls against the same freshly returned operation
record. Each member must be granted by the selected service reference.
`check` reports CL6013 when a previously verified work-ownership obligation
lacks the publication evidence required by this mode.

A covered lease is conditional on admission of the exact publication with the
authored own method descriptors. The fresh operation record must remain
non-thenable through its prototype chain, with standard promise and descriptor
semantics. The report records these premises in `jellyCoverage`. It leaves
broader body effects and application lifetime obligations to their existing
checks. [Reproduce the DSH publication comparison](../../evaluation/jelly-lifecycle/README.md)

Add `--reactions` to check host reaction attachments. For each supported
caller, the audit requires the owner and subject handle routes and the
declared child activation. It keeps the two endpoint routes distinct when
their handles came from the same source `install` call. A verified source
route is conditional on the selected Cordis API, reaching the site, and
runtime admission of the exact endpoints. CL6014 identifies uncovered
reaction sites or roles. [Reproduce the DSH reaction comparison](../../evaluation/jelly-lifecycle/README.md)

Add `--startups` to select startup ownership. For the supported source
profile, the audit checks the startup callback, the acquire and paired
release, and the exact service staged by the task. It follows the same
fresh lease into the awaited startup result and the private release
parameter. CL6015 reports a missing source or candidate role.

A verified route requires the exact Cordis API, runtime admission, and a
non-thenable fresh lease under standard Promise semantics. Runtime
receipts establish whether readiness was reached or cleanup occurred.
[Reproduce the Notebook startup comparison](../../evaluation/jelly-lifecycle/README.md)

Add `--timers` to audit managed `ctx.timeout` and `ctx.interval` callbacks.
The audit identifies the authored callback and supported provider calls through
its invocation scope. CL6016 identifies a missing source or candidate role.
A verified route is conditional on the exact Cordis API, a delay accepted by
the runtime, and runtime admission with the identified provider. An admitted
callback may continue using its pinned provider during retirement. Runtime
receipts determine whether a notification was admitted, which generation it
held, and when cleanup completed.
[Reproduce the Notebook timer comparison](../../evaluation/jelly-lifecycle/README.md)

Add `--middleware` to audit a supported ordered executable. The source
checker identifies the granted member, its literal selector and ordering
coordinates, the first delivery, and direct one-shot continuation sites.
Jelly checks the registration operands and the adjacent successor edges.
CL6021 reports incomplete coverage. The result is conditional on the
runtime admitting the dispatch with that exact ordered plan. Short
circuits and physical release require their own runtime evidence.
For the Agent Harness, select `examples/agent-harness/app.ts` with
`--base-dir .` and its own tsconfig.
[Reproduce the Agent middleware comparison](../../evaluation/jelly-lifecycle/README.md#agent-ordered-middleware)

Add `--multicast` to link an authored broadcast to its listener
registrations. The audit supports provider self-calls and selected invocation
projections inside managed scopes. For the Agent Harness, it follows the
published capability into the child scope and through an ordinary imported
helper call. Each subscriber is checked against its activation projection.
CL6022 reports incomplete coverage. A covered route is conditional on runtime
admission of its exact subscription. For actual audience selection, generation
holds, and retirement, the experiments check separate runtime receipts.
[Notebook and Agent Harness experiments](../../evaluation/jelly-lifecycle/README.md)

## Inspect a direct-effects assembly

`inspect --effects` takes a TypeScript project and an entry relative to its configuration file.
Export the root references with `export const roots = Object.freeze([Root, ...])`, or select a
different export with `--export`. The report gives each declaration a project-relative source
location and checks the structural bound, total provision, rank, and inherited dependency
requirements on the finite selected graph. The required-only check matches the current scoped
endpoint profile. A `candidate` exits 0. A refused or unknown candidate exits 1. The candidate
describes a consistent module instantiation and normally returning activation paths. Runtime
admission and the Rocq endpoint comparison require their own evidence.

Use `cordis-lint inspect --effects --lexical --project tsconfig.json --entry app.ts`
to inspect a contextual candidate for the fixed source catalog. Private names
are resolved to their nearest lexical providers. A component that appears under
different ancestors gets one row per relevant context. Exported lanes keep their
physical names. This profile checks required-only assemblies and returns exit 1
for a refused candidate or Unknown. JSON includes the contextual rows and ranks,
and records the original inspection status as `rawStatus`.

## Inspect staged rollback

The `--effects --format json` output can include a `staged-rollback`
obligation at a managed registration. Its range identifies the enclosing
activation, the registration, the later acquisition, and the driver body.
`conditionalOn: "activation-driver-failure"` means the result applies when
the registration is admitted, that driver actually throws, and cleanup of
the failed episode completes. The same report can leave the enclosing
callback's full managed-effects obligation Unknown.

## Audit native Cordis code

With `--native`, run a migration audit on a TypeScript project. The audit uses its
own scope and reports exact ranges for supported service and resource findings. Its
report has `mode: "native"`, and the coverage obligation remains unknown, even in
the absence of findings. Findings exit 1. An audit with no findings exits 0 unless
`--strict` is enabled.

CL4003 identifies a context identity guard followed by lifecycle setup.
The JSON `native-recovery` obligation names the private WeakSet, its insertion,
and the setup calls that the early return bypasses. This can happen when
dependency replacement reuses the same Context and retires setup owned by the
old episode. The deployment verdict stays Unknown. Literal JavaScript plugin
exports can supply a conditional source subject. A typed Cordis registration
can establish the entry from its compiler bindings.

CL4004 identifies a native setup path that adds a fresh entry, runs an
intervening effect, and only then enrolls the disposer that deletes that same
entry. The JSON `native-rollback` obligation records the insertion, the
intervening effect and its body, the enrollment, the deletion, and the
chosen guard when applicable. The source finding depends on the native
setup contract, reaching the chosen prefix, exact Set and entry identity,
an intervening synchronous failure, and the absence of another removal.
A runtime comparison can independently establish those conditions for one
execution. [Prompt rollback and repair](../../benchmarks/corpora/application-lifetime)

CL4003 also recognizes a finite Node loader expression. It follows the imported
`createRequire` and `pathToFileURL` functions from a literal package anchor to
the installed Cordis entry. It reads that entry and its same-package declarations.
The evidence records both paths, the package version, and the entry digest.
This profile requires private, stable resolver and Context bindings,
ordinary Node loading, and the installed Cordis API. The runtime must
resolve from the same physical anchor. Emitting or moving the source can
change that anchor. Other native checks use compiler-resolved Context
declarations.
[Measured recovery cases](../../benchmarks/recovery-accuracy.md) ·
[Node resolver](https://nodejs.org/api/modules.html#requireresolverequest-options) ·
[Node file imports](https://nodejs.org/api/esm.html#import-expressions)

## Exit codes and report formats

| Exit | Meaning                                              |
| ---- | ---------------------------------------------------- |
| 0    | Admitted, or unknown without `--strict`              |
| 1    | Refused, native findings, or unknown with `--strict` |
| 2    | Invalid invocation or an input I/O error             |

`--format json` writes a report to stdout with format version, verdict, whether strict mode was
requested, plan count, analyzer coverage, admission obligations with evidence, and diagnostics. The
diagnostic `code` is a stable `CL` identifier and `rule` names its underlying checker rule. The
`category` distinguishes a refusal, a native finding and unknown coverage. `--format sarif` writes SARIF 2.1.0 with
rule identifiers and source locations. A JSON plan diagnosis without a source coordinate links to
the document's first line and carries the semantic key path in its properties.
[SARIF 2.1.0 standard](https://docs.oasis-open.org/sarif/sarif/v2.1.0/os/sarif-v2.1.0-os.html)

## Compile an authored plan

`compile` interprets a named export from a TypeScript project and admits the recorded IR.
The default export name to look up is `plan`. Its JSON report contains the verdict,
diagnostics, and the IR and elaboration evidence on success. `--config` supplies UTF-8
JSON to `configurationInput<Settings>()`. Compilation checks the supported TypeScript
configuration shape, requires the selected graph to read the supplied file, and
includes its byte digest in the report. Scoped output supplies the permitted roots,
`liveness`, `controlConfluence` and `spawnConfluence` in the report. The raw IR contains roots and
components. `--output` writes just the IR
and replaces the destination only after successful compilation. The destination can
be a previous artifact and must be outside the compilation inputs. Unknown or refused
input exits 1 and leaves the destination untouched. JSON diagnostics use the same
stable `code` and underlying `rule` fields as `check`. The paths supplied to
`--project`, `--entry`, `--config` and `--output` resolve from the current directory.

## Explain a diagnostic or inspect a plan

`explain` prints a diagnostic's meaning and remedy. With no code it lists the catalog.
`inspect` reports startup bounds, component ranks and extension eligibility for an admitted
JSON plan. It also lists prepared read outcomes and required host drivers with their declaration
paths. Both accept `--format json`. Pass `--scoped` to inspect a scoped JSON declaration.

## Create a starter plan

`init` writes a starter JSON plan to `cordis.plan.json` or the supplied path. It creates the file
exclusively to preserve any existing contents.
