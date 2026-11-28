# Managed HTTP routes

Two extensions contribute public routes to a shared web service. Each contribution follows its
owning fiber. The host resolves the current declarations on each request. Routes at the same
priority with different responses give HTTP 409, so installation order cannot hand a disputed
endpoint to one extension. Removing an extension retracts its routes and makes the surviving
declaration available. The HTTP adapter serves data-only JSON responses.

The example takes its collision and restart cases from the dsh plugin audit. The audited host
could retain routes after a partial failure, silently hand a route to a conflicting plugin, or lose
routes after a provider restart. The contribution-key design was also tested on the dsh host.
[Plugin audit](https://github.com/Wybxc/cordis-rocq/blob/dd021defaa23d6320e5d7af2507484c12b3276f9/checker/REPORT.md)
[Contribution keys and dsh experiment](https://github.com/Wybxc/cordis-rocq/blob/dd021defaa23d6320e5d7af2507484c12b3276f9/docs/CONTRIB.md)

Run these commands from the repository root after installing the workspace dependencies.

```sh
pnpm build
node packages/eslint-plugin-cordis/bin/cordis-lint.mjs check examples/http-server/routes.json --strict
pnpm test:integration
pnpm --filter @cordis-lint/example-http-server start
```

The server binds to `127.0.0.1:4173` by default. With the two sample extensions installed,
`GET /api/panel` returns 409, `GET /api/help` returns the support response, and `GET /health`
returns the provider's initial response.

The integration suite probes actual HTTP responses across reversed installation orders, collision
removal, an explicit priority, provider restart, rollback after a partially applied activation, and
disposal of overlapping runtime reactions. It checks CLI refusal for undeclared access, verifies
that a duplicate provider is refused before activation, and observes intermediate lifecycle steps
in the parent–child teardown case. After a `spawn`, unwinding first removes the parent's newest
route, then finishes the child, and only then removes the parent's earlier route.

The extension cases exercise a late optional search provider, two independently scoped agent
reactions, and queued provider replacement. During replacement the new provider receives an
admission ticket immediately, then waits for the old fiber to leave the table. Existing route
extensions load against the new provider automatically.

The failure-view case follows the audit's P2 scenario, where a failed plugin can retain an obsolete
startup error after `webServer` returns. The HTTP test replaces the old route provider with a new
generation in two schedules. The importer attempts to load against the old generation in one
schedule and first loads against the new generation in the other. The importer rolls back its
preview route after each failed attempt. Both schedules settle with the healthy support routes
restored and the importer's explicit failure recorded against the new provider generation.
[Failure confluence under interleaved orchestration](https://github.com/alpha-beta-eta/cordis-rocq/blob/003066a393b666154855f7b101f4223e067fc6d3/errors/theories/DynamicF.v)
