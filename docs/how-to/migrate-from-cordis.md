# Migrate a native Cordis plugin

Pick a feature with observable install and unload behavior, such as a route
or a command. Record its normal response, the response after it is removed,
and what happens when its provider is replaced. Use that baseline to check
the port.

1. Audit the native TypeScript project with `cordis-lint check --native --project tsconfig.json`.
   Declare literal startup dependencies in native `inject` when appropriate.
   Give a process listener a fiber-scoped cleanup that removes the same
   function it added. `cordis-lint explain CL4001` and
   `cordis-lint explain CL4002` describe these findings.
   [Native analyzer and runtime regression](../../tests/integration/native-migration.test.mjs)
2. Move the feature's registration into a direct `defineComponent`. Select
   the service member that matches the behavior, such as `callback` for one
   selected handler. Register from `ctx.use` during activation. Get each
   dependency from the invocation scope inside the business handler.
3. Keep the native host at the outer boundary. Have it own the managed
   runtime and await its teardown. Map native requests to the managed service
   and handle unavailable or conflicting selections at that boundary.
   Existing host authentication and durable writes belong to the application.

Run the boundary example from the workspace root after building. It uses
the plan runtime to demonstrate fiber ownership and leaves its native sibling
service serving after managed teardown.

```sh
pnpm --filter @cordis-lint/example-existing-cordis start
```

The first result reports the managed `/docs` route and native `/legacy`
service. The second reports zero managed services and the same native sibling.
For a direct-execution comparison, run the Agent Harness tutorial with
`--native`, or follow the published DSH settings migration and its
authenticated HTTP tests. [Agent tutorial](../tutorials/building-an-agent.md)
· [DSH settings port](../../examples/dsh-free-search-settings/README.md)
