# Restrict a component's capabilities

A plugin that lists tools needs the directory member of the tool service. Give
it a projection for that member, then declare the same projection as its
dependency. The Agent Harness uses these projections for discovery, tool
registration, and completion events. [Projection definitions](../../examples/agent-harness/app.ts)

```ts
const CatalogRead = select(Tools, { invoke: ['directory'] })
const ToolRegister = select(Tools, { activate: ['tool'] })
const SessionSubscribe = select(Tools, { activate: ['completed'] })
```

1. Choose members for each phase. `activate` grants registration methods.
   `invoke` grants business methods and observations. For an event member,
   activation lets a component subscribe and invocation lets it emit.
   Use `startup` for allowed reads of published startup members.
2. Add the projection to `requires` or `optional`. In a request handler,
   call `scope.use(CatalogRead).directory()`. During activation, call
   `ctx.use(ToolRegister).tool(…)` with the separate registration grant.
3. Pass the original projection across a Realm boundary in its import
   `allow` list. Preserve its identity when you re-export it. Creating
   another projection with the same member names creates a different grant.

The runtime and TypeScript facade both enforce the member list. The managed
Agent acceptance case checks that a completion subscriber can inspect the
directory and that attempts to write or emit are rejected.

```sh
node --test tests/integration/agent-harness.test.mjs
```

[Realm setup recipe](isolate-tenants.md)
