# Add a managed plugin to an existing Cordis host

```sh
pnpm --filter @cordis-lint/example-existing-cordis start
```

The example uses a native Cordis v4.0.0-rc.13 `Context`. It installs the
adapter with `ctx.use`, exposes a read-only route service through
`ctx.provide`, and ties managed teardown to a `ctx.effect` disposer. The
managed runtime owns the route registrations. The native plugin owns the
public service that exposes them.

Disposing the native fiber withdraws its route service and removes the
managed registrations. A separate native plugin remains active. The
admission and lifecycle claims concern the managed plan and runtime. The
other native Cordis plugin runs under the host's own lifecycle semantics.
