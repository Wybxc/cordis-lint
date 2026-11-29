# Run TypeScript lifecycle effects

Define services with `defineService` and components with `defineComponent`. A protocol has
one identity and one provider generation. Its members can have different execution semantics.

| Member                                | Provider              | Activation scope                    | Invocation scope                                    |
| ------------------------------------- | --------------------- | ----------------------------------- | --------------------------------------------------- |
| `operation<Signature>()`              | Implements the method |                                     | Calls the implementation                            |
| `callback<Keys, Request, Response>()` |                       | Registers an owned callback         | Calls the unique highest-priority eligible callback |
| `multicast<Payload>()`                |                       | Registers an owned listener         | Delivers to all eligible listeners                  |
| `executable(orderedContinuations())`  |                       | Registers an owned middleware layer | Runs an ordered chain with scoped continuations     |
| `priorityRegister<Keys, Value>()`     |                       | Adds an owned, ranked value         | Reads the highest-priority value or a conflict      |
| `multiset<Keys, Value>()`             |                       | Adds an owned value                 | Reads value counts in stable order                  |

`ProviderOf<S>`, `ActivationOf<S>`, `InvocationOf<S>`, and `OperationsOf<S>` expose the
inferred types. A provider supplies its operational implementations through `ctx.provide`.
The runtime supplies storage for the managed members in each provider generation.

Use an exact member object or `satisfies` to check reusable declarations while preserving their
keys. Index signatures, optional members and conditional member tables cannot describe a precise
facade. For protocols that vary by configuration, define each protocol statically and choose the
reference where the configuration is applied.

```ts
const Workspace = defineService('workspace', {
  save: operation<(document: string) => void>(),
  changed: multicast<string>(),
  render: callback<[format: string], string, string>(),
})

const provider = defineComponent({ name: 'provider', exports: [Workspace] }, (ctx) => {
  ctx.provide(Workspace, { save: persistDocument })
})

const markdown = defineComponent({ name: 'markdown', requires: [Workspace] }, (ctx) => {
  const workspace = ctx.use(Workspace)
  workspace.render('markdown', (document) => toMarkdown(document))
  workspace.changed((document) => updatePreview(document))
})

const runtime = createLifecycleRuntime({ roots: [provider, markdown] })
runtime.install(provider, undefined)
const plugin = runtime.install(markdown, undefined)
const workspace = runtime.bind(Workspace)
const result = await workspace.render('markdown', 'An example')
await runtime.dispose(plugin)
```

Within a business callback, `scope.use(Workspace).save(document)` calls the implementation in
its pinned generation. `scope.use(Workspace).changed(document)` and `scope.use(Workspace).render(format, document)`
also use that generation and participate in the enclosing call's drain. A host can create a
dispatch facade with `runtime.bind(Workspace, { signal })`. Every call on a bound host facade
selects the current export. Managed activation, startup and business work cannot dispatch through
a host facade, including one bound to another runtime. This check covers direct calls and normal
async continuations. Keep host adapters at application entry points and out of plugin dependencies
that can schedule work in an independent host context.

## Identity and keys

A service or component reference is an opaque object identity. Its diagnostic name has no role
in binding. Use `const WorkspaceId = Symbol()` and `withIdentity(WorkspaceId, Workspace)` when
TypeScript must distinguish otherwise identical declarations. The runtime always checks the
actual reference. Two same-shaped references with no explicit symbol can have the same TypeScript type.

Callback members each have their own namespace. The default key is the tuple of domain arguments.
A projector supplied as `callback({ key: (...args) => ... })` may normalize the domain arguments,
and can return a key or a `{ key, priority }` registration descriptor. Use one explicit
`callbackNamespace<Request, Response>(name)` on two members when they should compete in the same
key space. The namespace requires matching request and response types.

A third-party module can use `extendProtocol(Base, name, extraMembers)` to add typed operations
without editing the original declaration. The resulting protocol has its own service identity.
Its provider and consumers declare it explicitly. Inherited members keep their operation
definitions, and a duplicate member name is rejected. Library authors can also package reusable
descriptor constructors. For example, a URL library can return a `callback` descriptor with a
normalization projector, leaving registration and withdrawal with the framework's selection
algebra. Projectors need deterministic, side-effect-free inputs and behavior.

Structural keys support strings, finite numbers, booleans, bigints, null and dense, nested tuples.
`-0` and `0` identify the same number. `defineIdentityKey(name)` creates a reference key that
can also occur inside a tuple. Arrays compare structurally. Registration records the canonical
key at the time of insertion, so later array mutation leaves the contribution in its original
position. Cycles, sparse or accessor-bearing arrays, proxies and nonfinite numbers are refused.
Domain equivalence such as URL normalization belongs in the projector or the application's types.

A legacy homogeneous registry remains available with `defineRegistryService<Key, Request, Response>`.
For legacy named callbacks, two methods share a namespace only with `inCallbackNamespace`.
Raw registry calls have a separate namespace from named callback members.

## Member-level permissions

Use `select` to declare a view of an existing protocol. Activation and invocation
permissions are independent. The same component can hold several views of one
service, and every view uses that component's captured provider generation.

```ts
const Reader = select(Notes, { invoke: ['list'] })
const Observer = select(Notes, { activate: ['created'] })

const Audit = defineComponent({ name: 'audit', requires: [Reader, Observer] }, (ctx) => {
  ctx.use(Observer).created((note, scope) => {
    recordAudit(scope.use(Reader).list(note.tenant))
  })
})
```

Declare the exact projection object under `requires` or `optional`. Use
`local(Reader)` for a private provider. Several views collapse to one dependency
and one set of generation holds. Pass the original protocol to a provider's
`provide`, or when declaring a resource. For a host entry point, `runtime.bind`
can narrow the protocol's host-dispatch members using the same projection.

The runtime exposes only selected members and checks the exact declared reference.
With the declarations above, `created` is a subscription on the activation façade
and `list` is the only member of the read view. Emitting `created` uses a separate
invocation permission. Projections constrain named operations. Members that
explicitly share a callback namespace also share the registry behind those names.
[Agent Harness example](../../examples/agent-harness)

## Cataloged callbacks

Create a callback and a read-only catalog from one registration source. Use the callback name
for activation and dispatch. Give discovery its own name and invocation permission.

```ts
const commands = catalogedCallback<
  [name: string],
  string,
  string,
  { name: string; description: string }
>()
const Commands = defineService('commands', {
  run: commands.callback,
  directory: commands.entries,
})
const Discover = select(Commands, { invoke: ['directory'] })

const Echo = defineComponent({ name: 'echo', requires: [Commands] }, (ctx) => {
  ctx.use(Commands).run('echo', {
    value: { name: 'echo', description: 'Return the input' },
    handle: (input) => input,
  })
})
```

A registration snapshots the JSON metadata and owns the metadata and handler in one entry.
`scope.use(Discover).directory()` returns a multiset of metadata from currently admissible
registrations. Equal metadata contributes to the same count. Dispatch selects a unique
highest-priority entry at its key, so multiple directory entries can still produce a
dispatch conflict.

Both operations use the same generation and registration eligibility checks at the point
of the operation. During withdrawal a later discovery and a later dispatch both exclude
the retired entry. A call already accepted holds its owner and dependencies until it
finishes. A directory result and a subsequent dispatch can observe different states if a
lifecycle cut occurs between them.

## Owned data members

Use a priority register for an override and a multiset for contributions that should coexist.
The same protocol can also declare business methods and executable members.

```ts
const Notes = defineService('notes', {
  limit: priorityRegister<[tenant: string], number>(),
  tags: multiset<[tenant: string], string>(),
})

const features = defineComponent({ name: 'features', requires: [Notes] }, (ctx) => {
  const notes = ctx.use(Notes)
  notes.limit('alpha', { value: 120, priority: 2 })
  notes.tags('alpha', 'audit')
})
```

Activate a provider with `ctx.provide(Notes)`. A business handler reads
`await scope.use(Notes).limit('alpha')`, and a host reads `await runtime.bind(Notes).tags('alpha')`.
Each read observes the active owners at one point in the selected generation. An invocation keeps
its provider generation across awaits. It can read an older provider while that generation drains,
and it will see withdrawals from owners that have already retired. Retain a returned snapshot
when a business transaction needs the same value for several operations.

Contributions accept finite JSON data. Registration makes a detached, deeply frozen copy.
Two highest-priority contributions of the same value resolve to one value. Different values tied
at the highest priority report `conflict`. A priority register with no entries reports `absent`.
A multiset counts each equal contribution and orders groups by canonical JSON text. A multiset
with a selected provider and no entries returns an empty array. A missing or tied provider
returns `absent` or `conflict` before any member lookup.

Each contribution consumes one activation effect. Disposing its owner removes exactly that
contribution. A failed activation withdraws its prior writes. An activation contributes through its
write facade. Live observations can drive an owned derivation.
[HTTP and SQLite example](../../examples/lifecycle-effects)

## Deriving an owned service from live data

Use `ctx.derive(source, Output, build)` for a single priority-register coordinate.
Pass a nonempty tuple of coordinates when the artifact needs several inputs. The builder then
receives one revision and a typed `observations` tuple in declaration order. Declare each source
as a dependency and the output in `provides` or `exports`. A projected source needs invocation
rights to its named member. Each source provider must be present at enrollment. An empty
or tied register in an enrolled provider gives that slot an `absent` or `conflict` observation.

```ts
const Policy = defineService('policy', { version: priorityRegister<[string], string>() })
const Sections = defineService('prompt sections', { text: priorityRegister<[], string>() })
const Index = defineService('derived index', { get: operation<(id: string) => Promise<string>>() })
const PolicyReader = select(Policy, { invoke: ['version'] })

const BuildIndex = defineComponent(
  { name: 'index builder', requires: [PolicyReader, Sections], exports: [Index], maxEffects: 2 },
  (ctx) => {
    ctx.derive(
      [
        { service: PolicyReader, member: 'version', keys: ['global'] },
        { service: Sections, member: 'text', keys: [] },
      ],
      Index,
      async ({ observations: [policy, sections] }, attempt) => {
        if (policy.kind !== 'value' || sections.kind !== 'value') {
          throw new Error('An index needs a selected policy and sections')
        }
        const snapshot = await attempt.acquire({
          acquire: (signal) => openPolicySnapshot(policy.value, signal),
          release: (owned) => owned.close(),
        })
        const index = await attempt.acquire({
          acquire: (signal) => openIndex(snapshot, sections.value, signal),
          release: (owned) => owned.close(),
        })
        return {
          async get(id) {
            return index.get(id)
          },
        }
      },
    )
  },
)
```

A visibility cut that changes eligible contribution identities advances the revision once.
This includes replacement by an equal value and withdrawal back to an earlier value. For a tuple,
the runtime reads all slots from the same cut before advancing the revision. Repeated coordinates
retain their declared positions. Separate derivations can publish at different times, so keep
inputs needed by the same artifact in one derivation. The builder gets immutable input and can
acquire leases in sequence. Await each acquisition before starting
the next. Each attempt gets its own `maxEffects` acquisition budget from the component declaration.
A new revision can prepare while an obsolete driver is still returning. Only the current revision
can publish its whole operation table. The runtime requests cancellation for the old attempt and
compensates any late acquisition.

A fresh call uses the latest successful table. A current failure leaves that table available and
appears as `derivationFailures` on the owning instance in `runtime.inspect()`. Before the first
successful publication the output method rejects. An admitted operation holds the table it
selected until it settles. Retiring the owner stops new admission and waits for calls and
outstanding drafts before completing teardown. `runtime.settle()` waits for the current build
when the owner is active. `runtime.drainRetired()` gives the host a barrier for current lifecycle
work and outstanding obsolete drafts. Calls on the publication that is still serving can
continue. If that publication retires while the barrier is pending, it becomes part of the
work the barrier waits for. Eventual drain depends on the admitted calls and resource drivers
settling. Check `cleanupFailures` for failed external releases.

Use `runtime.requestDispose(handle)` from a business callback to start retirement synchronously.
An admitted callback can finish with its captured services after requesting teardown. The host
can wait for that handle with `runtime.dispose(handle)`. Lifecycle waits are rejected in managed
business bodies and awaited release drivers, where waiting for work held by the callback could
deadlock. Ordinary abort notifications can reenter the existing routing and disposal operations.

An output protocol contains asynchronous business operations. Returned operations can retain the
leases from their build. The acquisition scope closes when preparation returns and drains any
admitted acquisition. A late result is held for compensation. Retirement waits for the selected
table's calls and releases its leases in reverse order. A release failure is reported and the
remaining leases are still processed.

### Using one publication for several operations

Use `withPublication` inside a business callback when its methods must share one derived
operation table. Pass the same service reference or invocation projection declared by the
component.

```ts
const ReportReader = select(Report, { invoke: ['summary', 'details'] })

// In a handler with ReportReader declared as a dependency.
return scope.withPublication(ReportReader, async (report) => {
  const summary = await report.summary(id)
  const details = await report.details(id)
  return { summary, details }
})
```

Admission requires a current derived publication and a grant to at least one of its operations.
The callback receives a frozen facade with just those methods. It selects the table once.
Even if a replacement publishes between the two calls, both methods use the retained table.
Fresh leases select the new table. When the body finishes or is cancelled, its facade closes.
The runtime waits for every operation admitted by the body before releasing the table, even
if the body dropped a returned promise. A copied method is valid only in its owning
publication callback.

Ordinary `scope.use` retains the component generation and selects a publication for each
operation. The explicit lease adds consistency of the selected operation table. Other
contribution reads and application data transactions follow their own contracts.
[SQLite publication lease acceptance](../../tests/integration/publication-lease.test.mjs)

Hosts can enable `traceChronological` to audit a revision against the owned data at its actual
visibility cut. Read the ordered batches through `runtime.takeChronologicalTrace()` at the host
boundary. The trace includes canonical data values.
[Prompt publication integration](../../tests/integration/prompt-publication.test.mjs) ·
[Grouped HTTP and SQLite integration](../../tests/integration/grouped-observation.test.mjs) ·
[Readiness and retirement integration](../../tests/integration/grouped-settlement.test.mjs)

## Visibility and multicast

A service listed in `provides` is private. Descendants can declare `local(Service)` to resolve the
nearest private ancestor. `exports` publishes a service, optionally with a priority. Public selection
picks the unique highest active provider. A child inherits its parent's global service view, restricted
to its own declarations. Declare the child's possible global requirements on its parent and include its
reference in `children`.

Use `ctx.has(service)` or `ctx.optional(service)` to branch on the active view. A changed dependency
view closes the old activation and reruns its TypeScript function after cleanup. A failed or
over-budget activation withdraws its owned effects.

A registration is eligible when its owner, registry, captured providers and their ancestors
can all be pinned. A callback lookup ranks only eligible registrations. During teardown, a
retiring dependency can make a higher-priority registration ineligible before its owner has
retired. The lookup can still select an eligible fallback.

An emission reserves all eligible listener invocations before running their bodies. Closing an
activation excludes its subscriptions from later emissions. Accepted listeners hold the necessary
generations until their calls and cleanup complete. Registering the same function twice creates
two independently owned effects. Listener bodies start in subscription order and their async work
can overlap. Delivery waits for the whole batch and reports a fulfilled count and the rejected
invocations in subscription order. A listener failure leaves the other deliveries intact.
A nested emission takes a fresh snapshot subject to the caller's pinned generation.
`absent` means no eligible listener or provider. `conflict` means the public provider selection tied
at the highest priority.
Listeners share the application-supplied payload. Subscription membership has an order-independent
observation, and arbitrary listener side effects follow the business code's own semantics.

## Ordered middleware

Use `executable(orderedContinuations())` for an owned middleware chain within a
protocol. Like a callback member, it has its own structural key space. Components
can install and withdraw individual layers.

```ts
const Http = defineService('http', {
  request: executable<[path: string], HttpRequest, HttpResponse>(orderedContinuations()),
})

const CacheLayer = defineComponent({ name: 'cache', requires: [Http, Cache] }, (ctx) => {
  ctx.use(Http).request('/notes', { key: 'cache', priority: 100 }, async (request, next, scope) => {
    const cached = scope.use(Cache).read(request)
    if (cached) return { kind: 'value', value: cached }
    return next()
  })
})
```

The result is `value` with a response, `absent` when the chain or its tail is empty,
or `conflict` when two eligible layers claim the same priority and key. Higher
priorities run first. Equal priorities compare keys in UTF-16 order. You can reuse a
key at a different priority. A terminal layer returns a response directly as a
`value`. A layer can skip the rest of the chain by returning its own result.

The runtime admits all eligible layers and fixes each one's service view before
running the first body. `next()` forwards the current request. `next(request)`
replaces it. A layer can call its own continuation once, and only while its scope
remains open in that invocation. Accepted downstream work drains even when the
caller drops its promise. Short-circuiting releases the reservations for unentered
layers. A fresh request excludes retired layers; an admitted continuation can still
enter its reserved old layer and use its pinned services.

The ordering and exact withdrawal guarantees concern managed contributions.
Middleware bodies can perform ordered business effects, and the same set of
layers can return different results for different requests or external states.
[HTTP and SQLite regression](../../tests/integration/ordered-continuation-evidence.test.mjs)

## Managed startup resources

Activation remains synchronous. Use `ctx.start(async (startup) => { … })` to prepare a
sequence of dependent resources and stage services for one generation.

```ts
const database = defineComponent({ name: 'database', exports: [Database] }, (ctx) => {
  ctx.start(async (startup) => {
    const connection = await startup.acquire({
      acquire: openConnection,
      release: (lease) => lease.close(),
    })
    const cache = await startup.acquire({
      acquire: (signal) => buildCache(connection, signal),
      release: (lease) => lease.close(),
    })
    startup.provide(Database, { query: (sql) => cache.query(sql) })
  })
})
```

Await each acquisition before starting the next. Startup scopes have their own authority
while their callback runs. Use `startup.provide` for services the component declares and
`startup.implement` to define an asynchronous provider operation with a provider invocation
scope. A published provider can close over a prepared lease because the same generation owns
both. The startup scope itself expires when the body settles.

Use `ctx.start(driver)` for a single lease. Use `ctx.provideAsync(Service, driver)` when a
declared service's operational methods depend on a single private lease.

```ts
const database = defineComponent({ name: 'database', exports: [Database] }, (ctx) => {
  ctx.provideAsync(Database, {
    acquire(signal) {
      return openConnection(signal)
    },
    operations(connection) {
      return { query: (sql) => connection.query(sql) }
    },
    release(connection) {
      return connection.close()
    },
  })
})
```

Jobs start in the order registered by activation. Registration, scoped acquisition and
scoped provision share the component's effect budget. Pending work can overlap work in
other components. Callers can see `starting` in `runtime.inspect()` and await
`runtime.settle()`. All the generation's declared provisions become visible together
after preparation succeeds and the exact dependency view is still current.

Closing a pending generation revokes startup authority and signals its drivers. The runtime
waits for the body and any in-flight managed acquisition to settle. It releases any late
lease it receives and retains the captured dependencies until cleanup finishes. Cleanup
follows the reverse order of acquisition. A rejection in a current generation records a
failure for that view. A changed dependency view can make the component eligible again.
The caller can also request an explicit restart. Staged publication covers framework-managed
services. Host I/O follows the driver's own failure and release contract.

`operations` projects the callable interface synchronously from the private lease. The driver
owns any internal resources until its `acquire` fulfills with that lease. If it rejects after
opening a handle, it must clean up the handle itself. Drivers receive a cancellation signal and
have no activation or invocation scope. Runtime orchestration and host dispatch from the managed
startup continuation are refused. Settlement requires running drivers and their cleanup to finish.
[HTTP and SQLite example](../../examples/lifecycle-effects)

## Published startup inputs

Use `published<Value>()` for configuration or a materialized snapshot supplied as data
by a provider. The runtime copies and freezes plain JSON at provision time. Each provider
generation publishes its own value together with its ordinary operations and other members.

```ts
const Policy = defineService('policy source', {
  rules: published<{ revision: number; allowed: readonly string[] }>(),
})
const PolicyInput = select(Policy, { startup: ['rules'] })

const source = defineComponent({ name: 'policy source', exports: [Policy] }, (ctx) => {
  ctx.provide(Policy, { rules: { revision: 1, allowed: ['search'] } })
})

const Search = defineService('search', {
  allows: operation<(name: string) => boolean>(),
})
const index = defineComponent(
  { name: 'policy index', requires: [PolicyInput], exports: [Search] },
  (ctx) => {
    ctx.start(async (startup) => {
      const { rules } = startup.read(PolicyInput)
      const allowed = new Set(rules.allowed)
      startup.provide(Search, { allows: (name) => allowed.has(name) })
    })
  },
)
```

The startup facade exposes the published members of the exact declared service or
projection. Each property read checks the current startup job and the provider in
its captured dependency view. Use a required dependency when startup always needs
the value. An absent optional dependency causes an attempted read to fail. Reading
runs no provider callback or host I/O. Extracted values are ordinary immutable data
that can be retained after startup. The facade expires with the job.

Materialize a new value in a replacement provider generation to change this input.
A consumer on the obsolete view cannot publish its draft. Admitted invocations
retain their original generation and drain before its resources are closed.
Live queries retain their ordinary invocation and host contracts.
[SQLite policy handover](../../examples/agent-harness)

## Realms and incremental admission

Use an immutable Realm to isolate service selection while sharing selected dependencies
with another Realm. Capabilities retain their exact identity across an import.

```ts
const shared = defineRealm('shared')
const alpha = defineRealm('alpha', {
  imports: [{ service: Model, from: shared, allow: [ModelReader] }],
})

const runtime = createLifecycleRuntime({
  roots: [
    { component: ModelProvider, realm: shared },
    { component: ToolHost, realm: alpha },
  ],
})
runtime.install(ModelProvider, undefined, { realm: shared })
runtime.install(ToolHost, undefined, { realm: alpha })

runtime.admit({ realm: alpha, roots: [TenantTool] })
const tool = runtime.install(TenantTool, options, { realm: alpha })
const tools = runtime.bind(Tools, { realm: alpha })
```

One component definition can be placed in multiple Realms. Services with the same
identity and priority are selected independently in different Realms. An import
selects the source's physical lane, including through a chain of imports. Omit
`allow` to inherit the source grant, or pass an exact subset of its allowed
service and projection references. An equal-looking projection is a separate
authority. A Realm can have a private provision for an imported protocol. In a
provider operation, `scope.self(Protocol)` accesses that owned binding and
`scope.use(ImportedView)` follows the captured import. Both generations are
retained when the call is admitted.

The host validates every proposed root and its reachable declarations against
the prospective catalog, including possible providers of optional dependencies.
A failed batch leaves the catalog and live runtime effects intact. Accepted
definitions remain in the catalog while their instances can be installed and
disposed. Child components inherit their parent's Realm and captured global view.
Installing a provider may change later selection. Admitted calls keep their pins.
With lifecycle tracing enabled, `runtime.lifecycleTraceIdentity({ kind: 'lane', realm, service })`
reads the issued number of the owned lane for those references. Use the physical owning
Realm for an import. The host can also query a Realm or a component placement. These
probes return `undefined` when the runtime has yet to record that identity.
[Agent Harness Realm comparison](../../examples/agent-harness)

## Calls and resource ownership

A registry entry can hold an ordinary async function. `scope.use(Service)` finds the implementation
from the handler's pinned view. An accepted invocation can finish against the old generation after
that provider stops accepting new calls. The runtime checks the scope each time a method facade is
used. A facade can be captured in a closure and becomes unusable after the call finishes. A signal
revokes further method calls while already-started work retains ownership. Disposal waits until the
callback and tracked operations finish. Nested protocol calls use the committed view, propagate
cancellation and count their work toward the enclosing call's drain.

### Provider invocation scope

Use `ctx.implement` for an operation whose public signature returns a Promise and whose
implementation needs the provider's own service environment.

```ts
const Notes = defineService('notes', {
  insert: operation<(text: string) => Promise<Note>>(),
  count: operation<() => number>(),
  created: multicast<Note>(),
})

const Database = defineComponent({ name: 'database', requires: [Logger], exports: [Notes] }, (ctx) => {
  const db = ctx.acquire(databaseDriver)
  ctx.provide(Notes, {
    count: () => db.count(),
    insert: ctx.implement(async (scope, text: string) => {
      const note = db.insert(text)
      scope.use(Logger).info('Note created')
      await scope.self(Notes).created(note)
      return note
    }),
  })
})
```

The consumer still calls `await scope.use(Notes).insert(text)`, and `count()` still returns
a number synchronously. The provider's `use` resolves its declared committed dependencies.
`self` resolves its own provisions, including managed protocol members. If a provision shadows
a dependency of the same identity, that identity is accessed through `self`.

The dispatcher accepts a child scope while the provider and its dependency pins remain
active. An accepted scope holds those generations until its body, tracked work and resources
drain. The caller's signal propagates to the child. During retirement a held synchronous
operation remains available to its admitted scope. New scoped operations require fresh
admission. A new routed callback or broadcast still follows the captured generation's
normal routing checks. Reentering the same scoped member of a generation on its own
invocation path is refused. Independent calls may run in parallel.

`ctx.implement` descriptors belong to the generation preparing the implementation. The
same builder can be used in its `provideAsync` operations projection. Scoped bodies use the
explicit scope argument for managed calls. `ProviderImplementation<OperationsOf<S>>` can
annotate a table that mixes ordinary functions and scoped descriptors.
[HTTP and SQLite provider scope fixture](../../verification/conformance/provider-scope-evidence.mjs)

### Local child scopes

Use `withScope` to give a block of work its own temporary resources.

```ts
const exported = await scope.withScope(async (child) => {
  const rows = child.use(Notes).list()
  const file = await child.acquire(ExportFile, temporaryFileDriver)
  return await file.serialize(rows)
})
```

The child inherits the parent's captured bindings and declared resource permissions. It starts
with its own resource ledger. A provider's child can still use `self`. An open parent may create
a local child while a captured generation is draining. The parent already holds that generation,
and the child uses its inherited binding. New routed calls and new provider invocations still
follow their own admission checks.

The child closes its capabilities and releases its resources before `withScope` settles. The
parent joins all started local children before releasing resources from its own journal, including
when its body returns early or throws. The parent signal revokes the child and its descendants.
If acquisition returns after cancellation, the child's driver compensates before the parent can
finish. Cleanup failures reach the enclosing call even when the child promise was left unawaited.
Body failures are available on the returned promise. Use `await` when the parent needs the
child's result or body failure.
[HTTP export tests](../../verification/conformance/local-scope-evidence.mjs)

`ctx.acquire` owns a synchronous startup resource with a driver-supplied release. Drivers should
return a resource or task handle and account for read, use and cleanup of that handle. An async
business handler can declare a service identity under `resources` and call `scope.acquire` to obtain
its checked temporary facade. The driver is responsible for the external cleanup contract. The
runtime records cleanup failure and attempts the remaining releases.

Operational descriptors determine the methods that providers and resource drivers must implement.
Operations should return ordinary business results and retain private external handles behind their interfaces. A database write can persist after unload, while the connection and
callback follow their lifetime. The same highest priority for multiple executable entries produces a
conflict regardless of function reference equality.

Pass `traceInvocations: true` to `createLifecycleRuntime` to record ownership events. Pull a
batch with `runtime.takeInvocationTrace()`. Recordings contain numeric generations, service
identities, tickets and transitions. Pulling a batch clears its buffer and preserves IDs across
subsequent batches. The example verifier consumes a complete concatenated trace from startup.
[Invocation verification](../../verification/README.md)

Use `traceStartup: true` and `runtime.takeStartupTrace()` for numeric startup ownership events,
including reservation, acquisition, publication and cleanup. [Startup verification](../../verification/README.md)

Use `traceLifecycle: true` and `runtime.takeLifecycleTrace()` for the ordered scheduler,
invocation and startup trace. Startup actions include the FIFO ticket index, which the checker
links to the activation's owned undo records. The trace also includes declared resource authority,
captured bindings, dispatch requests, canonical positions, admission batches, and local work.
A nested request
carries its enclosing call and work ticket. The `scope-closed` action records local drain and
cleanup. The scheduler's subsequent `ack` records when generation holds actually end. The
same numeric identities continue across pulled batches. Position identities are local to a
registry generation, and keys, configurations and driver values stay inside the runtime.
[Lifecycle verification](../../verification/README.md)

The direct runtime enforces ownership and authority at its API boundary. Arbitrary activation
termination, external effects, capability escape away from guarded facades, driver behavior and
semantic equivalence of functions each need their own evidence. The direct API executes the callback
on activation. [Architecture and refinement obligations](../architecture/lifecycle-effects.md)

[HTTP and SQLite application](../../examples/lifecycle-effects) · [Concurrent integration tests](../../tests/integration/lifecycle-effects.test.mjs)
