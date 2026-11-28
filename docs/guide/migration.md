# Migrate an existing Cordis application

Run the migration audit against the TypeScript configuration of the native application.

```sh
cordis-lint check --project tsconfig.json --native
cordis-lint explain CL4001
cordis-lint explain CL4002
```

For a startup service read, declare the service in the native injection set or move
the lookup into a managed dependency. For a process listener, pair the exact callback
with a fiber-scoped cleanup or use an owned [resource driver](lifecycle.md#own-external-resources).
The [native migration regression](../../tests/integration/native-migration.test.mjs)
exercises both patterns in typed, runnable Cordis code.

Choose a service with observable configuration, such as a route table, command catalog or
plugin entry. Move the registrations that currently update shared state into a Cordis Lint
plan. Declare the provider and every key each component resolves, and express ownership with
one contribution per effect. The runtime can then undo contributions independently during
disposal or reload.

Keep the existing Cordis context as the outer host. Register one native plugin that owns the
managed runtime and exposes its observations. Its cleanup should request disposal and drain
the runtime. [A working adapter](../../examples/existing-cordis) demonstrates this setup.

For ordinary TypeScript modules, an analyzer result of `unknown` means the current frontend
could not establish a closed declaration. Move managed effects into component functions and
use `cordis-lint compile` to generate the admitted plan. The checker also supports explicit
`definePlan` declarations and JSON plans. Continue to test host callbacks, timers and external
resources under their own lifecycle contracts.

For an existing scoped plan, declare every global dependency of a startup or reaction child
on its parent. The child inherits that parent's committed provider selection. `CL1033` identifies
the parent edge where a declaration is missing. Update consumers of
`spawnConfluence.globalChildBlockers` to read `CL1033` from admission diagnostics.
[Scoped service inheritance](scoped-services.md)
