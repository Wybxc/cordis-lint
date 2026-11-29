# Project A: Build an HTTP notebook

You have learned to register commands, share storage, compose contributions,
and retain resources for admitted calls. Now use those ideas in a different
application. We will put the notebook behind an HTTP server.

This is a transfer exercise, not a new tour of Cordis APIs. You should be able
to decide which components and service members you need before looking at the
solution. You can complete the first part after [Separate setup from execution](setup-and-execution.md);
the extension exercises use later lessons.

## Design the route service

An HTTP server receives a path and chooses a handler. In our terminal notebook,
the command name was the key, and the text was the input. The same abstraction
can be used for a GET route.

| Terminal notebook   | This HTTP notebook                                 |
| ------------------- | -------------------------------------------------- |
| Command name        | URL pathname                                       |
| Command input       | `null` for this deliberately body-free GET request |
| Command result      | A text response                                    |
| `absent`            | HTTP 404                                           |
| `conflict`          | HTTP 409                                           |
| Plugin registration | Route registration                                 |

The status-code mapping is a policy we choose in the HTTP adapter, not a rule
of Cordis. Real applications may map errors differently.

Before writing any code, answer these questions: Who provides the route
service? Who contributes the `/notes` route? Which service holds the notes?
When does a route read those notes?

One design is a route host that provides a managed callback, a memory storage
provider from the notebook, and a page component that depends on both. The
HTTP server remains outside the managed components: it accepts external
requests and uses the host facade to dispatch them. For simplicity, the host
also owns the server's shutdown.

## Implement the route plugin

Create `tutorial-work/http-notebook.ts`. Begin with these imports and the route
protocol:

```ts
import { once } from 'node:events'
import { createServer } from 'node:http'
import { callback, createLifecycleRuntime, defineComponent, defineService } from 'cordis-safe'
import {
  CommandHost,
  Commands,
  MemoryNotes,
  Notebook,
  Notes,
} from '../examples/notebook-tutorial/notebook.ts'

const Routes = defineService('http routes', {
  get: callback<[path: string], null, string>(),
})
```

Write two definitions underneath it: `RouteHost`, which exports and provides
`Routes`, and `NotebookPage`, which contributes `/notes`. The page should read
the notes using the invocation scope and join them with newlines.

Here is a reference solution. Try writing yours first.

```ts
const RouteHost = defineComponent({ name: 'route host', exports: [Routes] }, (ctx) => {
  ctx.provide(Routes)
})
const NotebookPage = defineComponent({ name: 'notebook page', requires: [Routes, Notes] }, (ctx) => {
  ctx.use(Routes).get('/notes', (_, scope) => scope.use(Notes).list().join('\n') + '\n')
})
```

There is no Node HTTP API in either component. Registration and invocation use
exactly the same pattern as the command notebook. The route receives `null`
as its request input because this small GET application needs only the path.

## Connect the runtime to an HTTP server

Append the host below. The first block installs the providers and plugins,
seeds the notes through the existing `add` command, and binds the route
service. You have seen these lifecycle operations before.

```ts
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

Append the HTTP adapter. It is ordinary Node code. The only Cordis operation
here is `routes.get(path, null)`. You do not need to memorize this adapter to
understand the plugin model.

```ts
const server = createServer(async (request, response) => {
  response.setHeader('Content-Type', 'text/plain; charset=utf-8')
  if (request.method !== 'GET') {
    response.statusCode = 405
    response.end('Use GET\n')
    return
  }
  try {
    const path = new URL(request.url ?? '/', 'http://localhost').pathname
    const result = await routes.get(path, null)
    if (result.kind === 'value') {
      response.end(result.value)
    } else {
      response.statusCode = result.kind === 'absent' ? 404 : 409
      response.end(result.kind === 'absent' ? 'No route\n' : 'Conflicting routes\n')
    }
  } catch {
    response.statusCode = 500
    response.end('Handler failed\n')
  }
})

server.listen(4175, '127.0.0.1')
await once(server, 'listening')
console.log('Listening on http://127.0.0.1:4175')

process.once('SIGINT', () => {
  void (async () => {
    const closed = once(server, 'close')
    server.close()
    await closed
    for (const handle of handles.reverse()) await runtime.dispose(handle)
  })().catch((error) => {
    console.error(error)
    process.exitCode = 1
  })
})
```

The host closes the HTTP listener before disposing the application. This is
a small local teaching server, not a production-ready HTTP adapter: it does
not cover all startup failures, shutdown signals, authentication, request
limits, or other operational requirements.

Run it in one terminal:

```sh
node tutorial-work/http-notebook.ts
```

In a second terminal, request a known and an unknown route:

```sh
curl -sS -w 'HTTP %{http_code}\n' http://127.0.0.1:4175/notes
curl -sS -w 'HTTP %{http_code}\n' http://127.0.0.1:4175/missing
```

```text
review the release
HTTP 200
No route
HTTP 404
```

Press Ctrl+C in the first terminal when finished. If port 4175 is occupied,
choose another local port and use it in both commands.

## Make two independent changes

First, implement another component that contributes `/hello`. You should not
need to change `RouteHost` or the HTTP adapter. Add it to `roots` and install
it. Second, create a deliberate conflict by installing that component twice.
Predict the response from `/hello`; verify that the unrelated `/notes` route
still works. Then remove the extra installation in the host and check the
response again. You may do these experiments with `runtime.bind(Routes)` before
starting the server, rather than invent a new administrative HTTP endpoint.

These exercises test whether you can transfer ownership and contribution rules
from commands to routes. They are more important than adding more HTTP
features by copying a large example.

## Extend the design to a real application

The repository has a complete [lifecycle-effects HTTP example](../../examples/lifecycle-effects/app.ts).
Before you read it, work out how its additional requirements fit the concepts
from the main tutorial:

| New requirement                                | Concept to reuse                                                                 |
| ---------------------------------------------- | -------------------------------------------------------------------------------- |
| POST a JSON note                               | A callback whose input describes the request                                     |
| Distinguish notebooks                          | A route key containing a tenant and a path, plus appropriate provider boundaries |
| Keep notes across replacement                  | A SQLite provider with a managed lease                                           |
| Limit note length                              | Independently owned policy contributions                                         |
| Protect an admitted request during replacement | Generation pinning and draining                                                  |

Run the full example as a separate application (not an extension you need to
paste into the tutorial file):

```sh
pnpm --filter @cordis-lint/example-lifecycle-effects start
```

It listens on port 4174. With a fresh temporary database (`NOTES_DB` unset),
submit a note and read both notebooks from another terminal:

```sh
curl -sS -w '\nHTTP %{http_code}\n' http://127.0.0.1:4174/alpha/notes \
  -H 'Content-Type: application/json' -d '{"text":"review the release"}'
curl -sS -w '\n' http://127.0.0.1:4174/alpha/notes
curl -sS -w '\n' http://127.0.0.1:4174/beta/notes
```

The write returns HTTP 201 and the saved note. Alpha contains the note; beta
is empty on a fresh database. In the source, find the route key, the handler's
invocation scope, the SQLite provider, and the tenant policy. Predict which
component would need to change to replace storage with a different database,
and which route code could remain unchanged. A tenant label in a route key
alone is not an isolation proof; actual isolation also depends on managed
provider placement, authority and the application's storage logic.

Finally, stop the example and run the held-request test:

```sh
node --test --test-name-pattern 'keeps SQLite open across restart' \
  tests/integration/lifecycle-effects.test.mjs
```

This is the HTTP form of the restart experiment you already know. For further
work, choose a concrete task: [Write middleware](../how-to/write-middleware.md),
[Organize components](../how-to/organize-components.md), or
[Handle hot reload](../how-to/handle-hot-reload.md).
