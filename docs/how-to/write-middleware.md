# Write middleware

Use `executable(orderedContinuations())` when several plugins need to handle
the same request in order. Declare the chain on a service, then let each
component own a layer. The Agent Harness registers permission, audit, and
terminal layers for one tool call. [Tool pipeline](../../examples/agent-harness/app.ts)

The audit layer awaits its continuation so its final action runs when the
admitted downstream work completes. This is the registration inside its
activation callback.

```ts
ctx.use(PipelineRegister).pipeline('tool', { key: 'audit', priority: 10 }, async (job, next) => {
  actions.push('audit-start:' + job.session + ':' + job.name)
  try {
    return await next()
  } finally {
    actions.push('audit-end:' + job.session + ':' + job.name)
  }
})
```

1. Give each layer a stable key and priority. Higher priorities run first.
   At equal priority, keys sort by UTF-16 code units. A duplicate eligible
   priority and key produces `conflict`.
2. Use `next()` to pass the request unchanged, or `next(updatedRequest)` to
   substitute it. Call the continuation once in its owning handler.
3. Return a `value` result to finish the chain. For example, the authorization
   layer returns a denial without calling its continuation.

An admitted chain retains its layers and their dependency generations.
Removing a layer affects fresh chains while allowing admitted work to finish.
Run the real HTTP and SQLite continuation acceptance case.

```sh
node --test tests/integration/ordered-continuation-evidence.test.mjs
```

[Service protocol reference](../reference/service-protocols.md)
