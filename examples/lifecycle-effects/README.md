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

The HTTP adapter dispatches through the same typed projectors with `dispatchCallback`.

The two notebooks instantiate one TypeScript component with different tenant and route
configurations. The HTTP service declares typed callback methods with
`defineCallbackService<HttpRequest, HttpResponse>()`. The `get` and `post` methods
map a path to the registry key for that HTTP method. Notebooks register ordinary
async callbacks with `routes.get(path, handler)` and `routes.post(path, handler)`.
The handlers call the SQLite service through the invocation scope. Try `/alpha/notes/tenant` or
`/beta/notes/tenant` to see a child route use the private service of its own notebook.
The runtime owns each database connection, route, process listener and background
worker. When requests create notes, the worker batches the corresponding events and
prints the indexed note IDs. The observer can receive events when the HTTP registry
is absent.

## Typed note events

`defineEventService<{ 'note.created': Note }>()` declares the event name and payload.
The POST handler writes the note to SQLite, then awaits
`scope.emit(NoteEvents, 'note.created', note)`. Each active `on('note.created', handler)`
listener gets the note. A delivery failure is reported alongside successful deliveries.
It does not undo the SQLite write.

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
