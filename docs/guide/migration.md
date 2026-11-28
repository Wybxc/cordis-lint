# Migrate an existing Cordis application

Choose a service with observable configuration, such as a route table, command catalog or
plugin entry. Move the registrations that currently update shared state into a Cordis Lint
plan. Declare the provider and every key each component resolves, and express ownership with
one contribution per effect. The runtime can then undo contributions independently during
disposal or reload.

Keep the existing Cordis context as the outer host. Register one native plugin that owns the
managed runtime and exposes its observations. Its cleanup should request disposal and drain
the runtime. [A working adapter](../../examples/existing-cordis) demonstrates this setup.

For ordinary TypeScript modules, an analyzer result of `unknown` means the current frontend
could not establish a closed declaration. Use JSON plans or direct `definePlan` declarations
for effects moving under this runtime. Continue to test host callbacks, timers and external
resources under their own lifecycle contracts.
