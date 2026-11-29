# Prepare a service asynchronously

In the previous lesson, opening a database was synchronous. Real initialization
may first create a directory, fetch configuration, or wait for another operation.
A consumer should not see a half-initialized service.

We will distinguish synchronous activation from asynchronous startup, then
observe what happens to commands while storage is being prepared.

## A third stage

Activation describes the work a component needs to set up. Its function is
synchronous. Making it `async` and continuing to use `ctx` after an `await`
would retain activation authority after its lifetime.

Instead, use `ctx.start` to schedule a structured startup job. Cordis supplies a
new scope, conventionally called `startup`, for that job. The job can await
asynchronous operations, acquire resources, and stage a service provision.
The generation does not publish until preparation succeeds.

```mermaid
flowchart LR
    A[Activation with ctx] --> B[Startup with startup scope]
    B -->|success| C[Publication]
    C --> D[Consumers can activate]
    B -->|failure or retirement| E[Cleanup without publication]
```

**Publication** means making the prepared generation's services and effects
available for selection. A call can only use an eligible published service.
An installed component may therefore wait for a provider that is still starting.

## Make storage prepare its directory

The synchronous SQLite provider can be adapted without changing the `Notes`
service. In this excerpt, `StoreOptions` and `openNotes` are the same teaching
helpers from [sqlite.ts](../../examples/notebook-tutorial/sqlite.ts).

```ts
export const PreparedNotes = defineComponent(
  { name: 'prepared notes', exports: [Notes] },
  (ctx, options: StoreOptions) => {
    ctx.start(async (startup) => {
      const store = await startup.acquire({
        async acquire(signal) {
          await mkdir(dirname(options.filename), { recursive: true })
          signal.throwIfAborted()
          return openNotes(options)
        },
        release: (store) => store.close(),
      })
      startup.provide(Notes, store.operations)
    })
  },
)
```

Read this from the outside in. Activation schedules a job and ends. The job
awaits a lease, stages the implementation, and finishes. The runtime can then
publish the generation if its preparation and dependencies are still valid.
`mkdir` is a Node.js operation, not a Cordis operation. It creates the parent
directory before SQLite opens the file.

`signal` is an `AbortSignal`. When retirement is requested during preparation,
the driver should cooperate with cancellation. The check after `mkdir` avoids
opening the database after a cancellation that the driver can already observe.
Cancellation does not forcibly stop arbitrary code. If a lease is successfully
returned late, the runtime still accounts for its release rather than
publishing obsolete work. Side effects performed before returning the lease,
such as creating the directory, are not automatically reversed.

## Observe a command before and after publication

The [asynchronous preparation checkpoint](../../examples/notebook-tutorial/06-prepare-a-database.ts)
uses the real `PreparedNotes` component with an optional test gate. Two promises
let the host wait until preparation enters the gate, then release the gate
explicitly. This is a controlled experiment: the result does not depend on
whether a filesystem operation happens to be fast.

The important part of the host is:

```ts
await entered.promise
show('While opening storage', await commands.run('list', ''))
resume.resolve()
await runtime.settle()
await commands.run('add', 'Ready after startup')
show('After startup', await commands.run('list', ''))
```

Predict the first call. The storage instance has been installed, but its
startup job is waiting. Has `Notes` been published? Has `Notebook` been able
to activate and contribute `list`?

```sh
node examples/notebook-tutorial/06-prepare-a-database.ts
```

```text
While opening storage {"kind":"absent"}
After startup {"kind":"value","value":"Ready after startup"}
Connections ["open 1","close 1"]
```

The first call is absent because its dependency is not yet available. The
second succeeds after publication. There is no need for a null check for the
connection inside `Notebook`; that component starts only when its declared
provider can be selected.

## Keep the three scopes separate

| Phase      | Handle    | What you do here                                       |
| ---------- | --------- | ------------------------------------------------------ |
| Activation | `ctx`     | Declare managed effects and schedule preparation       |
| Startup    | `startup` | Await preparation and stage ready provisions           |
| Invocation | `scope`   | Answer an admitted request using its captured services |

Each scope's authority expires with its phase. The lease acquired during
startup is owned by the generation, not merely by the temporary startup job.

**Exercise.** In a copy of the checkpoint, reason about disposing storage
while the gate is closed. The driver is waiting for a promise, so disposal
cannot finish until the job makes progress. Request disposal without immediately
awaiting it, release the gate, then wait for cleanup. Predict whether the
cancellation check prevents opening the connection. Do not wait for `settle`
or disposal while you still hold the gate closed.

[Scope reference](../reference/scopes.md)

[Next: Restart a live service](keeping-notes-across-restarts.md)
