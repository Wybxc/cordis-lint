# Connect components through services

Our help plugin depended on a command table that someone else provided. We now
want `add` and `list` commands. Put their storage in a separate component so that
we can replace the storage without rewriting the commands.

After this lesson, you should be able to define a service, provide its
implementation, and declare a dependency. You should also be able to explain
why installing a component is not the same thing as activating it.

## Understand the command service you already used

Here is the relevant code from the notebook's shared module:

```ts
const Commands = defineService('commands', {
  run: callback<[name: string], string, string>(),
})
const CommandHost = defineComponent({ name: 'command host', exports: [Commands] }, (ctx) => {
  ctx.provide(Commands)
})
```

`defineService` creates an opaque service reference. Components must share the
same reference, not merely create two services with the same name. The second
argument describes the service's members.

The `callback` descriptor says that the runtime manages a collection of handlers.
`[name: string]` describes the positional key used to identify a command; the next
`string` is its input type, and the final `string` is its output type.

The member has two faces. During activation a plugin uses `run(name, handler)`
to contribute a handler. From the host, `run(name, input)` dispatches a call to
one eligible handler. `CommandHost` does not implement `run` itself: it makes
managed storage available with `ctx.provide(Commands)`.

## Design a different kind of service

For storage, we do not need plugins to compete to implement `add` and `list`.
We want a single provider to implement ordinary methods. This is the role of
`operation`:

```ts
const Notes = defineService('notes', {
  add: operation<(text: string) => void>(),
  list: operation<() => string[]>(),
})
```

A provider advertises `Notes` in `exports` and supplies the two methods with
`ctx.provide(Notes, implementation)`. A consumer advertises `Notes` in `requires`.
The provider's implementation and the consumer's access are linked by that same
reference.

```mermaid
flowchart LR
    CH[CommandHost] -->|provides| CS[Commands]
    MS[MemoryNotes] -->|provides| NS[Notes]
    N[Notebook] -->|registers commands| CS
    N -->|reads / writes during calls| NS
```

## Build the storage and commands

Create `tutorial-work/shared-notes.ts`. We reuse `CommandHost` and `Commands`
from the repository, but define our own `Notes`, storage provider, and consumer.
The handler's second argument, `scope`, provides access during a particular call.
We will examine its lifetime in the next lesson.

<!-- notebook: program -->

```ts
import { createLifecycleRuntime, defineComponent, defineService, operation } from 'cordis-safe'
import { CommandHost, Commands } from '../examples/notebook-tutorial/notebook.ts'

const Notes = defineService('notes', {
  add: operation<(text: string) => void>(),
  list: operation<() => string[]>(),
})

const MemoryNotes = defineComponent({ name: 'memory notes', exports: [Notes] }, (ctx) => {
  const notes: string[] = []
  ctx.provide(Notes, {
    add(text) {
      notes.push(text)
    },
    list() {
      return [...notes]
    },
  })
})

const Notebook = defineComponent({ name: 'notebook', requires: [Commands, Notes] }, (ctx) => {
  const commands = ctx.use(Commands)
  commands.run('add', (text, scope) => {
    scope.use(Notes).add(text)
    return 'Note added.'
  })
  commands.run('list', (_, scope) => scope.use(Notes).list().join('\n'))
})

const runtime = createLifecycleRuntime({ roots: [CommandHost, Notebook, MemoryNotes] })
const host = runtime.install(CommandHost, undefined)
const notebook = runtime.install(Notebook, undefined)
const commands = runtime.bind(Commands)

try {
  await runtime.settle()
  console.log('Before storage', JSON.stringify(await commands.run('list', '')))
  const storage = runtime.install(MemoryNotes, undefined)
  try {
    await runtime.settle()
    await commands.run('add', 'Learn Cordis')
    await commands.run('add', 'Write a plugin')
    console.log('List', JSON.stringify(await commands.run('list', '')))
    await runtime.dispose(storage)
    console.log('After storage', JSON.stringify(await commands.run('list', '')))
  } finally {
    await runtime.dispose(storage)
  }
} finally {
  await runtime.dispose(notebook)
  await runtime.dispose(host)
}
```

Find the declaration of `Notebook`. It requires both services. The host installs
that component before it installs storage. Predict the result of calling `list`
while storage is missing. Does the activation function run with a missing
`Notes` dependency? What should change when the provider arrives?

```sh
node tutorial-work/shared-notes.ts
```

<!-- notebook: expect -->

```text
Before storage {"kind":"absent"}
List {"kind":"value","value":"Learn Cordis\nWrite a plugin"}
After storage {"kind":"absent"}
```

The installed notebook is initially waiting for its required services. Once
storage is available, it activates and registers the commands. The runtime
withdraws those registrations when its dependency is retired. The host never
needed to reinstall the notebook merely because storage became available.

The storage array belongs to an activation of the memory provider. A new
activation would create a new array. Persisting data across that boundary is a
separate design decision.

## Compare the two kinds of member

| Question                   | `callback`                                | `operation`                         |
| -------------------------- | ----------------------------------------- | ----------------------------------- |
| Who supplies the function? | A contributing component                  | The service provider                |
| What does `provide` need?  | No implementation for this managed member | The method implementation           |
| How is it used here?       | Register and dispatch `help` or `list`    | Read and write notes from a handler |

When designing a service, decide who should supply its behavior before choosing
a descriptor. `operation` is not a synonym for `callback`.

## Try it yourself

Add a `count: operation<() => number>()` member to `Notes`. Implement it in
`MemoryNotes`, then add a `count` command to `Notebook` that reads it through
`scope.use(Notes)`. Try the command before and after installing storage. Do not
add direct imports of the storage implementation to `Notebook`.

From now on, the shared teaching module supplies the equivalent `Notes`,
`MemoryNotes`, and `Notebook` definitions. The [dependency checkpoint](../../examples/notebook-tutorial/03-share-notes.ts)
uses those exports. The individual files you create in `tutorial-work` are
independent experiments, not the module imported by later lessons.

[Next: Separate setup from execution](setup-and-execution.md)
