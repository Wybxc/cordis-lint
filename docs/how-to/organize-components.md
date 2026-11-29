# Organize related components

Group components around the lifetime of their effects. Use a child when a
feature should disappear with its parent and consume that parent's private
state. Install a component as a root when the host needs to control it
independently.

In the notes application, one `Notebook` is installed per configuration.
Each publishes a private `Tenant` service and spawns its own
`TenantBadge`. The badge contributes a route that reads the tenant name.
[Notebook and badge source](../../examples/lifecycle-effects/app.ts)

1. Declare the child in the parent's `children` list. The parent also
   declares `provides: [Tenant]` and calls `ctx.provide(Tenant, …)`.
2. Give the badge `requires: [HttpRoutes, local(Tenant)]`. Its request handler
   calls `scope.use(Tenant).name()`. The notebook declares the shared
   `HttpRoutes` dependency for its own routes and the child's inherited
   binding.
3. Start the badge with `ctx.spawn(TenantBadge, { path: config.path })`.
   Configure different notebooks with different paths and tenant names.

Dispose a notebook to withdraw both its route contributions and its badge.
The other notebook keeps serving. Use `exports` when a provider should be
visible in the Realm, and `provides` for a binding owned by an ancestry.
[Component reference](../reference/components.md)

Try the badge endpoints in the [HTTP application tutorial](../tutorials/building-an-http-app.md).
