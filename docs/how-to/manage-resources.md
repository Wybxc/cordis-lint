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
