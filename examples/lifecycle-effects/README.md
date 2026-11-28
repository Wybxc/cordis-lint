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

The two notebooks instantiate one TypeScript component with different tenant and route
configurations. The route handlers are ordinary asynchronous callbacks. They call the
SQLite service through the invocation scope. Try `/alpha/notes/tenant` or
`/beta/notes/tenant` to see a child route use the private service of its own notebook.
The runtime owns each database connection, route, process listener and background
worker. When requests create notes, the worker batches the corresponding events and
prints the indexed note IDs. The observer can receive events when the HTTP registry
is absent.

SQLite data is stored in a temporary file by default. Set `NOTES_DB` to keep rows across
process restarts. Successful database writes are durable. Disposing a component closes
its owned handles and withdraws its registrations.
