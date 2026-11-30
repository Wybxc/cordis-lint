# Manage resources

Give each resource to the scope that determines when it can close.

| Lifetime             | API                                          | Example                                                              |
| -------------------- | -------------------------------------------- | -------------------------------------------------------------------- |
| Component activation | `ctx.acquire(driver)`                        | A process listener or background worker                              |
| Asynchronous startup | `startup.acquire(driver)` inside `ctx.start` | A database connection that must be ready before publishing a service |
| One invocation       | `scope.acquire(Resource, driver)`            | A file opened for one tool call                                      |

In the notes application, the observer attaches a process listener and returns
the exact function it registered. The runtime calls the driver's `release`
when that observer retires. [Notes observer](../../examples/lifecycle-effects/app.ts)

```ts
ctx.acquire({
  acquire: () => {
    process.on('beforeExit', config.beforeExit)
    return config.beforeExit
  },
  release: (listener) => {
    process.off('beforeExit', listener)
  },
})
```

Use a startup scope when readiness depends on asynchronous work. The notes
database opens SQLite, creates its table, prepares statements, and then stages
`startup.provide(Notes, …)`. Consumers can use `Notes` after startup commits.
A driver that fails before returning a handle must clean up anything it already
opened. The runtime compensates a resource that arrives after the startup has
been retired. [Database startup and release](../../examples/lifecycle-effects/app.ts)

For a request-specific file, declare its service in the component's
`resources` list. Acquire it from the handler's invocation scope and keep reads
inside that scope. The Agent Harness closes the file after its tool call settles.
[File tool and driver](../../examples/agent-harness/app.ts)

Use `ctx.timeout` or `ctx.interval` for work driven by a timer. In the notes app,
the observer flushes a batch through an ordinary async callback. The runtime
owns the schedule and waits for its admitted callback before releasing the
observer and its captured resources. `{ ref: false }` lets a standalone worker
exit when an idle timer is the only pending host work. [Notebook observer](../../examples/lifecycle-effects/app.ts)

If a worker has pending asynchronous work, its release should signal it and
await its completion. Durable notes and transcripts stay in the database after their handles close. Run the notes lifecycle tests to see startup failure, late leases,
and worker drain exercised against real local resources.

```sh
node --test tests/integration/lifecycle-effects.test.mjs
```

[Scope reference](../reference/scopes.md)

## Run a child process within a scope

Declare `ProcessResource` in a component's `resources` list when an
invocation needs its own child. The command and each argument are passed
directly to Node's spawn API. The returned capability offers stdin writes,
stdout and stderr reads, and exit status.

```ts
import { ProcessResource, processDriver } from 'cordis-safe/process'

// Inside a handler of the component that declares ProcessResource.
const child = await scope.acquire(
  ProcessResource,
  processDriver(process.execPath, ['-e', 'console.log("ready")']),
)
const chunk = await child.read('stdout', scope.signal)
const exit = await child.wait(scope.signal)
```

For a shared daemon, acquire the same driver inside a startup scope and expose
the business operations through a service. Admitted consumers keep that
generation alive while they drain. Pass each consumer's signal to its I/O
calls so cancellation stops its own wait. A write already submitted to stdin
can still reach the child. Output uses normal pipe backpressure. Drain large
outputs as the child runs before waiting for its exit.

On release, the driver terminates the direct child if it is still running
and waits for Node to confirm exit and pipe closure. The same cleanup runs
when startup fails before a successful handoff. The contract relies on Node
and the OS delivering the corresponding lifecycle events. Commands that
create subprocess trees require their own tree ownership and termination
contract. The integration test covers a retiring daemon, an interrupted
invocation, and a refused spawn.

Try the full example with a child that converts text to uppercase. The
second command checks the same TypeScript that the first command runs.

```sh
pnpm build
node --experimental-strip-types examples/managed-process/app.ts 'héllo, cordis!'
node packages/eslint-plugin-cordis/bin/cordis-lint.mjs check --effects --strict \
  --project examples/managed-process/tsconfig.json --format json
```

The strict report includes conditional ownership evidence for the installed
driver. Other application obligations can remain Unknown. To inspect coverage
of the driver factory and private lease, run the same check with Jelly.

[Example](../../examples/managed-process/app.ts) ·
[Checking direct effects with Jelly](../reference/cli.md#check-direct-effects-with-jelly-coverage) ·
[Managed process integration test](../../tests/integration/managed-process.test.mjs)

## Own a Node Worker

Declare `WorkerResource` in the component's `resources` and acquire it from
the call scope. The script can be a Node module path or a file URL. The
driver snapshots JSON worker data and outbound messages.

```ts
import { WorkerResource, workerDriver } from 'cordis-safe/worker'

const driver = workerDriver(new URL('./search-worker.mjs', import.meta.url), {
  data: { index: 'main' },
})

// Inside a callback whose component declares resources: [WorkerResource]
const worker = await scope.acquire(WorkerResource, driver)
worker.postMessage({ type: 'lookup', term: 'lifecycle' })
const reply = await worker.receive(scope.signal)
```

Supply the calling scope's signal to each receive or exit wait. A lease has
one pending receiver. Shared request protocols can use a dispatcher that
routes replies by request ID, or serialize calls that share a receiver.
Check incoming values before using them. `receive` returns a message or the
thread's exit status.

For a shared Worker, acquire the driver during activation or in a startup
scope. When publishing depends on the script being ready, await an explicit
ready message during startup. Node can create a thread before the script
raises an initialization error. A Worker can also exit naturally, in which
case `wait` reports its exit code and any uncaught error.

Release fences sends and receives, discards pending messages, and waits for
the exact thread's Node exit event. Already admitted calls may keep using a
shared Worker while the owning generation drains. Work launched outside the
thread, such as a child process, has its own lifetime and needs its own
ownership contract.
[Node Worker exit and termination](https://nodejs.org/docs/latest-v24.x/api/worker_threads.html#workerterminate) ·
[Prime Memory migration](../../examples/dsh-prime-memory-worker)

## Share an overwrite-style setting

When several plugins need to override one host setting, give them layers on a
shared target. Each plugin owns its own layer. Saving and restoring the
previous setting separately in each plugin can overwrite a still-active
plugin's value during unload.

```ts
import { getDefaultResultOrder, setDefaultResultOrder } from 'node:dns'
import { createLayeredValue, defineComponent, defineIdentityKey } from 'cordis-safe'

const dnsOrder = createLayeredValue({
  key: defineIdentityKey('DNS result order'),
  read: getDefaultResultOrder,
  write: setDefaultResultOrder,
})

const PreferIPv4 = defineComponent({ name: 'prefer IPv4' }, (ctx) => {
  ctx.acquire(dnsOrder.layer({ value: 'ipv4first', priority: 10 }))
})
```

The first acquisition reads the base value. The highest priority wins. Equal
values at that priority agree and can be withdrawn independently. If distinct
values tie for highest priority, the setting uses the base until the tie clears.
The last release restores the base.

Define the target in host code. Share its controller or its identity across all
adapters for that setting within the same JavaScript runtime. The reader and
writer must be synchronous, and managed writes must round-trip through the
reader. While layers are live, route all writes through that controller.
A detected outside write or adapter failure blocks further writes from the
controller. Cleanup still retires each lease, and the runtime records the failure.
After every lease has retired, a fresh controller may capture the host setting
again. An activation can materialize a layer before the component publishes its
services, so keep the setting out of startup decisions that require stable input.

Use `dnsOrder.inspect()` for the last managed observation. Run the DNS
integration test to compare against native save-and-restore and see how a
conflict, a withdrawal, or an outside write affects the real host setting.

```sh
node --test tests/integration/report-dns.test.mjs
```
