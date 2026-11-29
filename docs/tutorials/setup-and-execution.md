# Separate setup from execution

The notebook now has a storage provider and a plugin that uses it. In the
[previous lesson](connecting-components.md), two different variables appeared:
`ctx`, supplied to a component, and `scope`, supplied to a command handler. They
are not interchangeable.

This lesson teaches you to decide when code should run and which scope it should
use. That decision is more important than memorizing individual methods.

## Think in two stages

Consider a web server, even without Cordis. Registering a route happens when the
server is configured. Reading the body and sending a response happen when a
request arrives. If ten requests arrive, you should not register the same route
ten more times.

The command notebook has the same structure:

```ts
const Preview = defineComponent({ name: 'preview', requires: [Commands, Notes] }, (ctx) => {
  ctx.use(Commands).run('preview', (heading, scope) => {
    return heading + '\n' + scope.use(Notes).list().join('\n')
  })
})
```

The outer function runs during **activation**, once for this activation of the
component. It contributes a `preview` handler to the command service. The inner
function runs during **invocation**, once per admitted `preview` call. It receives
the current command input and accesses the services bound to that call.

```mermaid
sequenceDiagram
    participant R as Runtime
    participant P as Plugin
    participant H as Host
    R->>P: Activate with ctx
    P->>R: Register preview handler
    Note over P,R: Activation authority ends
    H->>R: Dispatch preview
    R->>P: Invoke handler with scope 1
    P-->>H: First result
    H->>R: Dispatch preview again
    R->>P: Invoke handler with scope 2
    P-->>H: Second result
```

| Place      | Typical work                                                                  | Scope   |
| ---------- | ----------------------------------------------------------------------------- | ------- |
| Activation | Provide services, register callbacks, acquire component-owned resources       | `ctx`   |
| Invocation | Read input, access services, perform business logic, use call-owned resources | `scope` |

An activation can happen again when an installed component's dependencies change.
It is not necessarily once per process or even once per installation.

## Observe two calls

Create `tutorial-work/preview.ts`. The shared notebook module provides the
commands and storage from the earlier lesson, so you can concentrate on the
new plugin. `nextTurn` is a tiny asynchronous pause, not a Cordis API.

<!-- notebook: program -->

```ts
import { setImmediate as nextTurn } from 'node:timers/promises'
import { createLifecycleRuntime, defineComponent } from 'cordis-safe'
import {
  CommandHost,
  Commands,
  MemoryNotes,
  Notebook,
  Notes,
  show,
} from '../examples/notebook-tutorial/notebook.ts'

const Preview = defineComponent({ name: 'preview', requires: [Commands, Notes] }, (ctx) => {
  ctx.use(Commands).run('preview', async (heading, scope) => {
    await nextTurn()
    const notes = scope.use(Notes).list()
    return heading + '\n' + notes.map((note) => '- ' + note).join('\n')
  })
})

const runtime = createLifecycleRuntime({ roots: [CommandHost, MemoryNotes, Notebook, Preview] })
const handles = [
  runtime.install(CommandHost, undefined),
  runtime.install(MemoryNotes, undefined),
  runtime.install(Notebook, undefined),
  runtime.install(Preview, undefined),
]
try {
  await runtime.settle()
  const commands = runtime.bind(Commands)
  await commands.run('add', 'Learn Cordis')
  show('First preview', await commands.run('preview', 'Notebook'))
  await commands.run('add', 'Write a plugin')
  show('Second preview', await commands.run('preview', 'Notebook'))
} finally {
  for (const handle of handles.reverse()) await runtime.dispose(handle)
}
```

Predict whether the second result contains the second note. The handler is
registered only once, but the read occurs inside each call.

```sh
node tutorial-work/preview.ts
```

<!-- notebook: expect -->

```text
First preview {"kind":"value","value":"Notebook\n- Learn Cordis"}
Second preview {"kind":"value","value":"Notebook\n- Learn Cordis\n- Write a plugin"}
```

The `show` helper just prints a label and JSON. The important detail is that the
handler reads the notes after the asynchronous pause using its own call scope.

## Recognize a scope mistake

Do not replace the working handler with the following incorrect example:

```ts
ctx.use(Commands).run('preview', () => {
  return ctx.use(Notes).list().join('\n') // wrong scope and phase
})
```

There are two problems. `ctx` supplies activation members, whereas `list` is an
invocation operation. Also, activation authority ends when activation finishes.
A JavaScript closure can retain the `ctx` variable, but it cannot extend the
lifetime of the authority represented by that variable. The TypeScript facade
restricts member access, and Cordis checks scope validity at runtime.

The analogous mistake is saving an invocation facade and using it after its
call has completed. Retain ordinary data if its contract permits it, not the
scope or its checked facade.

## A decision rule for your own plugins

Ask whether a statement declares a feature that should remain installed or
answers one particular request. Register the feature in activation. Answer the
request in its handler. For any asynchronous initialization needed before a
service is ready, use a structured startup job; we will introduce that third
phase later.

**Exercise.** Add a `summary` command that accepts a heading and returns the
heading plus the number of notes. First say which statements should run once
per activation and which should run per command. Then implement it. Verify that
adding a note changes a subsequent summary without restarting the plugin.

[Read-in-a-handler checkpoint](../../examples/notebook-tutorial/04-read-in-a-handler.ts)
· [Scope reference](../reference/scopes.md)

[Next: Compose contributions](composing-notebook-plugins.md)
