# Build an HTTP notebook

The notes application serves two notebooks on one HTTP listener. You will
create a note, find the code that owns its route, and add a per-tenant
write policy. Use Node 24 and the built workspace packages.
[Application source](../../examples/lifecycle-effects/app.ts)

## Create a note

Start the server from the repository root.

```sh
pnpm build
pnpm --filter @cordis-lint/example-lifecycle-effects start
```

In another terminal, send a note to Alpha and read both notebooks.

```sh
curl -sS -X POST http://127.0.0.1:4174/alpha/notes \
  -H 'Content-Type: application/json' -d '{"text":"review the release"}'
curl -sS http://127.0.0.1:4174/alpha/notes
curl -sS http://127.0.0.1:4174/beta/notes
```

The POST returns HTTP 201 with `{"id":1,"tenant":"alpha","text":"review the release"}`
on a fresh database. Alpha's `notes` array contains the row. Beta's is empty.
The application uses a temporary SQLite file when `NOTES_DB` is unset.

## Find the code that owns the route

The host installs two instances of `Notebook` with different path and tenant
settings. Each activation registers GET and POST handlers on `HttpRoutes`.
The HTTP adapter decodes the request, binds the protocol, and dispatches on
a key such as `['alpha', '/notes']`. The handler gets `Notes` from its own
invocation scope, then reads or writes the database generation selected for
that call. [Notebook and HTTP adapter](../../examples/lifecycle-effects/app.ts)

Now request `/alpha/notes/tenant` and `/beta/notes/tenant` on the same server.

```sh
curl -sS http://127.0.0.1:4174/alpha/notes/tenant
curl -sS http://127.0.0.1:4174/beta/notes/tenant
```

The responses are `{"tenant":"alpha"}` and `{"tenant":"beta"}`. Each route
belongs to a child that reads its parent's private `Tenant` service.
[Organize related components](../how-to/organize-components.md)

## Install a write policy

Stop the server with Ctrl+C. From the repository root, run a fresh in-memory
application and add a five-character note limit. This script uses the host
facade to exercise the same POST handler directly.

```sh
node --input-type=module <<'JS'
import {
  HttpRoutes,
  TenantProfile,
  createNotesApplication,
} from './examples/lifecycle-effects/app.ts'

const app = createNotesApplication({
  filename: ':memory:',
  notebooks: [{ path: '/alpha/notes', tenant: 'alpha' }],
})
let limits
try {
  limits = app.runtime.install(TenantProfile, {
    tenant: 'alpha',
    maxLength: 5,
  })
  await app.runtime.settle()

  const routes = app.runtime.bind(HttpRoutes)
  const url = new URL('http://127.0.0.1/alpha/notes')
  const submit = () => routes.post(['alpha', '/notes'], {
    url,
    payload: { text: 'too long' },
  })

  console.log((await submit()).value.status)
  await app.runtime.dispose(limits)
  limits = undefined
  console.log((await submit()).value.status)
} finally {
  if (limits) await app.runtime.dispose(limits)
  for (const handle of [...app.notebooks, app.database, app.http]) {
    await app.runtime.dispose(handle)
  }
}
JS
```

The script prints `422` and then `201`. `TenantProfile` owns the policy
contribution. Disposing it withdraws that contribution, so the same handler
can now save the note. The notebook's handlers and database stay available.

## Watch a database replacement

Run the restart test to see an admitted request keep the old SQLite
connection while fresh requests wait for the replacement.

```sh
node --test --test-name-pattern 'keeps SQLite open across restart' \
  tests/integration/lifecycle-effects.test.mjs
```

[Manage resources](../how-to/manage-resources.md)
· [Handle hot reload](../how-to/handle-hot-reload.md)
