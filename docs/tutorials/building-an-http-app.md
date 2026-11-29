# Build an HTTP notebook

Put the notebook from the first tutorial behind a web server. You will add a route, use that route to read notes, and then try a full SQLite application with the same request pattern. Use a built repository checkout and Node.js 24. [Build an extensible notebook](./getting-started.md)

## Return a response from a plugin

The command notebook used `help` to choose a handler. An HTTP server can use a path such as `/hello` in the same way. Node receives the request. A Cordis component contributes the handler that answers it.

Create `http-tutorial.ts` in the repository root and paste this complete program.

```ts
import { once } from 'node:events'
import { createServer } from 'node:http'
import { callback, createLifecycleRuntime, defineComponent, defineService } from 'cordis-safe'

const Routes = defineService('http routes', {
  get: callback<[path: string], null, string>(),
})

const RouteHost = defineComponent({ name: 'route host', exports: [Routes] }, (ctx) => {
  ctx.provide(Routes)
})

const Greeting = defineComponent({ name: 'greeting page', requires: [Routes] }, (ctx) => {
  ctx.use(Routes).get('/hello', () => 'Hello from a plugin!\n')
})

const runtime = createLifecycleRuntime({ roots: [RouteHost, Greeting] })
const handles = [runtime.install(RouteHost, undefined), runtime.install(Greeting, undefined)]
await runtime.settle()
const routes = runtime.bind(Routes)

const server = createServer(async (request, response) => {
  response.setHeader('Content-Type', 'text/plain; charset=utf-8')
  if (request.method !== 'GET') {
    response.statusCode = 405
    response.end('Use GET\n')
    return
  }

  const { pathname } = new URL(request.url ?? '/', 'http://localhost')
  try {
    const result = await routes.get(pathname, null)
    if (result.kind === 'value') {
      response.end(result.value)
    } else if (result.kind === 'absent') {
      response.statusCode = 404
      response.end('No route\n')
    } else {
      response.statusCode = 409
      response.end('Conflicting routes\n')
    }
  } catch {
    response.statusCode = 500
    response.end('Handler failed\n')
  }
})

server.listen(4175, '127.0.0.1')
await once(server, 'listening')
console.log('Listening on http://127.0.0.1:4175')

async function stop() {
  const closed = once(server, 'close')
  server.close()
  await closed
  for (const handle of handles.reverse()) await runtime.dispose(handle)
}

process.once('SIGINT', () => {
  void stop().catch((error) => {
    console.error(error)
    process.exitCode = 1
  })
})
```

Start it in one terminal.

```sh
node http-tutorial.ts
```

When it prints the listening address, use another terminal to request the registered path and a missing path. The `-w` argument prints the HTTP status after each body.

```sh
curl -sS -w 'HTTP %{http_code}\n' http://127.0.0.1:4175/hello
curl -sS -w 'HTTP %{http_code}\n' http://127.0.0.1:4175/missing
```

```text
Hello from a plugin!
HTTP 200
No route
HTTP 404
```

The route plugin calls `get` during activation to register a handler. The server calls `get` from the host to dispatch a request. Change `'/hello'` in `Greeting` to `'/welcome'` and restart. The old path now returns 404 and the new path returns the greeting.

## Read the notes through HTTP

A greeting needs no storage. To list notes, make the route plugin depend on `Notes`, the same service the command notebook uses. You can seed data through the existing `add` command and read it through the new HTTP route. [Notebook service and commands](../../examples/notebook-tutorial/notebook.ts)

Stop the server with Ctrl+C. Add this import at the top of `http-tutorial.ts`.

```ts
import {
  CommandHost,
  Commands,
  MemoryNotes,
  Notebook,
  Notes,
} from './examples/notebook-tutorial/notebook.ts'
```

Replace the code from `const Greeting` through `const routes = runtime.bind(Routes)` with the block below. Keep the HTTP server and shutdown code.

```ts
const NotebookPage = defineComponent({ name: 'notebook page', requires: [Routes, Notes] }, (ctx) => {
  ctx.use(Routes).get('/notes', (_, scope) => scope.use(Notes).list().join('\n') + '\n')
})

const runtime = createLifecycleRuntime({
  roots: [RouteHost, CommandHost, MemoryNotes, Notebook, NotebookPage],
})
const handles = [
  runtime.install(RouteHost, undefined),
  runtime.install(CommandHost, undefined),
  runtime.install(MemoryNotes, undefined),
  runtime.install(Notebook, undefined),
  runtime.install(NotebookPage, undefined),
]
await runtime.settle()
await runtime.bind(Commands).run('add', 'review the release')
const routes = runtime.bind(Routes)
```

Start `node http-tutorial.ts` again and request the new route from the second terminal.

```sh
curl -sS -w 'HTTP %{http_code}\n' http://127.0.0.1:4175/notes
```

```text
review the release
HTTP 200
```

Add a second `run('add', ...)` call before the server starts. After restart, both notes appear in the response. The route declares what it needs during activation and reads the selected store when a request arrives.

## Save a note over HTTP

The complete example adds a POST handler and uses SQLite for storage. Stop the tutorial server with Ctrl+C. Start the example from the repository root.

```sh
pnpm --filter @cordis-lint/example-lifecycle-effects start
```

It listens on port 4174 and starts with a fresh temporary database when `NOTES_DB` is unset. Submit a note to the first notebook from another terminal.

```sh
curl -sS -w '\nHTTP %{http_code}\n' http://127.0.0.1:4174/alpha/notes \
  -H 'Content-Type: application/json' -d '{"text":"review the release"}'
```

```text
{"id":1,"tenant":"alpha","text":"review the release"}
HTTP 201
```

Read both notebooks on the same listener. Alpha's `notes` array contains the saved row. Beta's is empty on a fresh database.

```sh
curl -sS -w '\n' http://127.0.0.1:4174/alpha/notes
curl -sS -w '\n' http://127.0.0.1:4174/beta/notes
```

The server uses the notebook label and the remaining path as its route key, such as `['alpha', '/notes']`. It submits the decoded JSON to the selected handler. The handler gets the database from its invocation scope and writes under the tenant configured for that notebook. The startup task has already opened the database. [HTTP application source](../../examples/lifecycle-effects/app.ts)

## Change a rule while the handler stays installed

A write can now succeed. Make the same write fail while a five-character limit plugin is installed, then dispose that plugin and retry. Stop the live example with Ctrl+C. Run this separate program from the repository root. It calls the same POST handler in a fresh in-memory application through the host service facade.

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
const limit = app.runtime.install(TenantProfile, { tenant: 'alpha', maxLength: 5 })

try {
  await app.runtime.settle()
  const routes = app.runtime.bind(HttpRoutes)
  const url = new URL('http://127.0.0.1/alpha/notes')
  const submit = () => routes.post(['alpha', '/notes'], {
    url,
    payload: { text: 'too long' },
  })

  console.log((await submit()).value.status)
  await app.runtime.dispose(limit)
  console.log((await submit()).value.status)
} finally {
  await app.runtime.dispose(limit)
  for (const handle of [...app.notebooks, app.database, app.http]) {
    await app.runtime.dispose(handle)
  }
}
JS
```

```text
422
201
```

The limit instance owns its policy contribution. After disposal the handler can save the same text. Change `maxLength` to 8 and check that the first request succeeds too.

## Observe a request during restart

Run the existing HTTP test to pause an admitted request while the host restarts SQLite. The test checks that the held request reads its original connection and that a later request uses the replacement.

```sh
node --test --test-name-pattern 'keeps SQLite open across restart' \
  tests/integration/lifecycle-effects.test.mjs
```

For your next change, add middleware to the HTTP path or reorganize a notebook into a parent and private children. [Write middleware](../how-to/write-middleware.md), [Organize components](../how-to/organize-components.md), [Handle hot reload](../how-to/handle-hot-reload.md)
