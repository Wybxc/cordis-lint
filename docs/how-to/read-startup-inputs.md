# Read a stable input during startup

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

[Manage startup resources](manage-resources.md) · [Scope reference](../reference/scopes.md)
