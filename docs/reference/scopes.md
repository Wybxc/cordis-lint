# Scopes

The runtime supplies a scope to code admitted for a particular lifetime.
A scope and any facade it creates must be used within that lifetime.
Resource drivers receive an `AbortSignal` and operate under their own
external acquisition and release contract.

| Scope             | Supplied to                                       | Owns or retains                                                                    |
| ----------------- | ------------------------------------------------- | ---------------------------------------------------------------------------------- |
| `ActivationScope` | The synchronous component activation function     | Staged provisions, registrations, contributions, children and generation resources |
| `StartupScope`    | A body passed to `ctx.start`                      | Sequential preparation for the same unpublished generation                         |
| `CallScope`       | A selected callback, listener or middleware layer | A captured view, admitted work and temporary call resources                        |
| `ProviderScope`   | An async operation made with `implement`          | The provider's committed bindings, admitted work and temporary resources           |
| `DerivationScope` | A builder passed to `ctx.derive`                  | A candidate revision and its preparation leases                                    |

## Activation scope

| Method                                  | Contract                                                                                                                   |
| --------------------------------------- | -------------------------------------------------------------------------------------------------------------------------- |
| `ctx.use(ref)`                          | Gets an activation facade for a present, declared dependency or an available own provision.                                |
| `ctx.has(ref)`, `ctx.optional(ref)`     | Check presence or read the activation facade when one is available.                                                        |
| `ctx.provide(service, implementation?)` | Stages a declared private or public service. Include the operation and published fields required by its protocol.          |
| `ctx.spawn(component, config)`          | Stages a child named in `children`. The child inherits the parent's Realm and captured globals.                            |
| `ctx.acquire(driver)`                   | Acquires synchronously, returns the lease and registers its release with the generation.                                   |
| `ctx.start(body)`                       | Queues a structured startup job.                                                                                           |
| `ctx.start(driver)`                     | Queues a single generation-owned lease.                                                                                    |
| `ctx.provideAsync(service, driver)`     | Queues a lease whose synchronous `operations(lease)` function supplies a declared service's provider implementation.       |
| `ctx.implement(body)`                   | Creates a generation-owned implementation descriptor for an async provider operation.                                      |
| `ctx.derive(input, output, build)`      | Stages a service backed by revisioned operation tables. See [derived operations](service-protocols.md#derived-operations). |

The runtime also provides `ctx.signal`. Activation authority expires when the
synchronous activation finishes. Successful acquisitions stay owned until
the generation's cleanup.

Before a startup child begins, its inherited public captures must still
be active and uniquely selected. A captured provider that retires,
loses to a higher priority, or ties prevents that start. The child uses
an absent optional view when its parent committed absence. Replacement
bindings come from the next parent's committed view. Private dependencies
resolve along lexical ancestry. A reaction's explicit subject stays
pinned through descendants that inherit that exact capture.

### Managed timers

`ctx.timeout(delay, body, options?)` registers one firing. `ctx.interval(delay,
body, options?)` schedules the next firing after the previous invocation and
its owned work acknowledge completion, with a fresh delay each time. Each
registration consumes one activation effect. Delays are integer milliseconds
up to 2,147,483,647. A timeout accepts zero and an interval starts at one.

The generation arms the timer after publication. `body(scope)` receives a
`CallScope` with the owner's declared dependencies and temporary resource
authority. Retirement aborts the scope and fences queued notifications before
they can enter. A callback already admitted keeps the generations it captured
until the body, tracked work and cleanup finish. This requires the body and
its external work to settle.

Pass `{ ref: false }` to let the Node process exit with just this timer
pending. Runtime inspection records the first unexpected failure for each
timer. [Notebook observer](../../examples/lifecycle-effects/app.ts)

## Startup scope

`ctx.start((startup) => …)` schedules a job that returns `void` or a promise
resolving to `void`. Its methods are available only in that job. Jobs run in the
order the activation registers them. Jobs from different generations can overlap.

- `startup.acquire(driver)` returns `Promise<Lease>`. Await an acquisition
  before starting another in the same job.
- `startup.provide(service, implementation?)` stages a declared provision.
  `startup.implement(body)` creates an async provider operation descriptor
  owned by the same generation.
- `startup.read(ref)` exposes only the published members of the exact
  declared dependency or projection. Each property read checks the
  startup job and captured provider. Reading an absent optional binding
  fails. The returned immutable JSON values can outlive the facade.
- `startup.signal` aborts when the generation is retired.

A startup driver implements `acquire(signal)` and `release(lease)`. Either
may return a promise. The `operations(lease)` function of a
`StartupProviderDriver` must be synchronous. The driver owns any internal
handles it creates before successfully handing off its lease.

A failure or stale captured view prevents publication. Retirement closes
startup authority, signals the job and waits for admitted work. If an
acquisition succeeds late, the runtime accounts for the lease and releases
it. Generation cleanup proceeds in reverse acquisition order. External
release failures are reported through [runtime inspection](runtime.md#inspection-and-tracing).

## Invocation scope

`scope.use(ref)` gets a present, declared service from the call's captured
view. Its facade supports the invocation members of that reference.
`scope.dispatch(service, key, input)` and `scope.emit(service, topic, input)`
support the legacy registry and event APIs. Nested calls count toward the
call's drain and use its captured generation and cancellation signal.

`scope.acquire(service, driver)` awaits a temporary resource and returns
a checked operations facade. The service must be declared in `resources`.
The driver implements the operational interface and receives the scope's
signal. The release parameter has the type returned by the acquisition,
including any private state it needs to clean up. The caller receives the
declared operations. The resource facade expires with its owning scope.

Activation, startup and invocation capture the driver's callable data
methods before the acquisition begins. Prototype methods are supported and
keep the driver as their receiver. An accessor for a required method or a
proxy encountered during method lookup is rejected before its code can run.
If inspecting a returned synchronous lease throws, activation rollback
releases the captured lease.

For a Node file resource, the driver can retain the handle on its own lease
and expose a borrowing operation through the service protocol.

```ts
const reader = await scope.acquire(Reader, {
  async acquire() {
    const handle = await open(path, 'r')
    return { handle, read: () => handle.readFile('utf8') }
  },
  release: (lease) => lease.handle.close(),
})
const text = await reader.read()
```

The runtime waits for the release callback's returned completion. If setup
fails before acquisition returns its lease, setup itself owns compensation.

`scope.withScope(body)` starts a local child with the same captured authority
and a separate resource journal. It returns a promise for the result after
local cleanup. An existing call may open a local child using its existing
holds while a captured generation drains, provided the parent scope is
still open. Parent cancellation propagates to descendants, and the parent
joins admitted child work even if the body drops the returned promise.

Cancellation prevents new work through the revoked scope. A listener on
`scope.signal` runs under the managed callback guard even when the host
initiates cancellation. Wait for teardown at the host boundary. Already-admitted
work holds its generations until it and its cleanup settle. A plain
operation in a held generation can still be called while that generation
drains if the caller's scope remains open. Fresh routed work and new provider
invocations have their own admission checks.

## Provider invocation scope

Use `ctx.implement(async (provider, ...args) => …)` or
`startup.implement` for a Promise-returning operation. Its public signature
stays unchanged. The `ProviderScope` sees the provider generation's own
committed dependencies through `provider.use(ref)` and its own provisions
through `provider.self(service)`. A local child started with
`provider.withScope` retains that same authority.

Admission checks the provider and its dependency holds before starting the
scoped operation. Reentering the same scoped member on its own invocation
path is refused. Independent calls may run concurrently.
`ProviderImplementation<OperationsOf<Service>>` can annotate a table
containing ordinary functions and scoped descriptors.

## Publication scopes

`scope.withPublication(ref, body)` chooses the current operation table of
a derived service once and passes its callable fields to `body`. Use the
exact declared service or a projection with invocation access to at least
one operation. The call requires a current serving publication.

Calls through that facade retain the selected table across awaits and
replacement publications. The facade and copied methods expire with the
body. Admitted calls still drain if the body drops their promises. Ordinary
`scope.use(ref)` pins the provider generation and selects a publication per
operation.

## Derivation scope

The builder receives an immutable observation and a `DerivationScope`.
Each `attempt.acquire(driver)` owns one lease for that draft. Await each
acquisition before requesting another. `attempt.signal` is aborted when the
draft becomes obsolete. If a driver hands off a lease after cancellation,
the runtime releases it during compensation.

A published table can close over its preparation leases. Retirement waits
for calls holding that table and attempts release in reverse acquisition
order. The scope expires at the end of preparation.
