# Direct lifecycle effects with HTTP and SQLite

Run with Node 24 and the built workspace packages.

```sh
pnpm build
pnpm --filter @cordis-lint/example-lifecycle-effects start
```

```sh
curl -s -X POST http://127.0.0.1:4174/alpha/notes -H 'Content-Type: application/json' -d '{"text":"check the release"}'
curl -s http://127.0.0.1:4174/alpha/notes
curl -s http://127.0.0.1:4174/beta/notes
```

The example declares its services with `defineProtocol`. The HTTP protocol defines
`get` and `post` with `callback` descriptors. During activation, notebooks register
ordinary async handlers with `ctx.use(HttpRoutes).get(key, handler)` and
`ctx.use(HttpRoutes).post(key, handler)`. The adapter binds the same protocol with
`runtime.bind(HttpRoutes, { signal })` and calls `get(key, request)` or
`post(key, request)` on the bound service.

GET and POST have separate registration namespaces and can use the same key.
Tenant routes use tuple keys such as `['alpha', '/notes']`. The adapter builds a
fresh tuple for each request. A scalar string and a tuple are separate keys.

The two notebooks instantiate one component with distinct tenant and route settings.
SQLite declares `generation`, `list`, and `insert` with `operation<Signature>()`.
The provider uses `ctx.provideAsync` to create the database directory and acquire a
SQLite connection. Its driver builds the operation table from the acquired lease
and closes that connection on retirement. The dependent routes become available
once the provider is ready. Cancelling a pending generation signals its driver,
and the runtime closes any lease that subsequently arrives.

The handlers call these methods through `scope.use(Notes)`. Try `/alpha/notes/tenant` or
`/beta/notes/tenant` to see a child route use the private service of its own notebook.
The runtime owns each database connection, route, process listener and background
worker. When requests create notes, the worker batches the corresponding events and
prints the indexed note IDs. The observer can receive events when the HTTP registry
is absent.

## Tenant policies and tags

The SQLite protocol also includes two immutable contribution members. A
`priorityRegister` selects the tenant's note length limit, and a `multiset` counts
its tags. `GET /alpha/notes/features` reports the limit and tag counts. By default,
the limit is `null` and the tag list is empty.

Install a tenant-specific contribution with the `TenantProfile` component.

```ts
const profile = app.runtime.install(TenantProfile, {
  tenant: 'alpha',
  maxLength: 120,
  priority: 10,
  tags: ['indexed'],
})
await app.runtime.settle()
// Later, withdraw this profile's contributions.
await app.runtime.dispose(profile)
```

Two profiles can contribute the same tag. Each contributes one copy, and disposing
one profile removes only its copy. Distinct limits at the highest priority produce
HTTP 409 and the feature response still includes the tag counts. A note that exceeds
the selected limit receives HTTP 422 before any insert.
Profiles follow the SQLite provider across restart. Committed notes remain in the
database when a policy or tag changes.

## Typed note events

The note event protocol declares `created: multicast<Note>()`. Listeners subscribe
with `ctx.use(NoteEvents).created(handler)`. A POST writes the note to SQLite and
then awaits `scope.use(NoteEvents).created(note)`. An external host can emit with
`runtime.bind(NoteEvents).created(note)`. The delivery result reports successful and
failed listeners. A committed SQLite write survives listener failures.

An application created by `createNotesApplication` can install `NoteAudit` alongside its
background observer. They own separate listeners, so disposing the audit leaves the
observer subscribed.

```ts
const audit = app.runtime.install(NoteAudit, (note) => {
  console.log('Audit note', note.id, note.tenant)
})
await app.runtime.settle()
// Later, remove only the audit subscription.
await app.runtime.dispose(audit)
```

SQLite data is stored in a temporary file by default. Set `NOTES_DB` to keep rows across
process restarts. Successful database writes are durable. Disposing a component closes
its owned handles and withdraws its registrations.
