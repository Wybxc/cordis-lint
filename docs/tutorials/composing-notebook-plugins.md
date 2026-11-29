# Let plugins extend the same application

Your notebook already has independently installed command and storage components. Keep
the `tutorial.ts` from the previous lesson. This time two plugins will try to add the
same command. Then you'll give plugins two other ways to cooperate.
[SQLite and restart lesson](keeping-notes-across-restarts.md)

## Find out what happens when two plugins register help

Each call to `install(Help, undefined)` creates a separate instance. Both instances
will register the same command name, at the same default priority. Predict what calling
`help` will do, then try it.

Replace everything from `const runtime` through the end of the file.

<!-- notebook: host -->

```ts
const runtime = createLifecycleRuntime({ roots: [CommandHost, Help] })
runtime.install(CommandHost, undefined)
runtime.install(Help, undefined)
const secondHelp = runtime.install(Help, undefined)
await runtime.settle()

const commands = runtime.bind(Commands)
console.log('Two help plugins', JSON.stringify(await commands.run('help', '')))

await runtime.dispose(secondHelp)
console.log('One help plugin', JSON.stringify(await commands.run('help', '')))
```

```sh
node tutorial.ts
```

<!-- notebook: check two help registrations -->

```text
Two help plugins {"kind":"conflict"}
One help plugin {"kind":"value","value":"Available commands: help"}
```

The runtime had two eligible handlers at the highest priority and reported the tie.
Each instance owned its own registration. Disposing the second withdrew one and left
the first available.

## Override a policy and get the default back on removal

Suppose a reader wants to limit note length. Another plugin needs a different limit
while it is installed. A method such as `setMaxLength(5)` would leave the two plugins
to agree on what to restore when either one leaves.

Instead, let each plugin supply a limit it owns. Add `priorityRegister` to the
`cordis-safe` import block. Its full contents are below. Keep the Node module imports.

<!-- notebook: imports -->

```ts
import {
  callback,
  createLifecycleRuntime,
  defineComponent,
  defineService,
  operation,
  priorityRegister,
} from 'cordis-safe'
```

Replace the `Notes` definition. An empty key tuple `[]` gives us one shared limit.
The provider still implements just `add` and `list`. The runtime stores and selects
the values contributed to the new member.

<!-- notebook: notes -->

```ts
const Notes = defineService('notes', {
  add: operation<(text: string) => void>(),
  list: operation<() => string[]>(),
  maxLength: priorityRegister<[], number>(),
})
```

Add `LengthPolicy` immediately before `Notebook`. Its instance configuration chooses
a limit and the priority at which it competes.

<!-- notebook: policy -->

```ts
const LengthPolicy = defineComponent(
  { name: 'length policy', requires: [Notes] },
  (ctx, config: { limit: number; priority: number }) => {
    ctx.use(Notes).maxLength({ value: config.limit, priority: config.priority })
  },
)
```

Replace the `Notebook` definition below the policy. The `add` handler reads the
current limit while answering the command. An absent policy leaves the length
unrestricted. A conflict leaves this application unable to decide, so it declines
the write.

<!-- notebook: notebook -->

```ts
const Notebook = defineComponent({ name: 'notebook commands', requires: [Commands, Notes] }, (ctx) => {
  const commands = ctx.use(Commands)

  commands.run('add', async (text, scope) => {
    const notes = scope.use(Notes)
    const limit = await notes.maxLength()
    if (limit.kind === 'conflict') return 'Conflicting length policies.'
    if (limit.kind === 'value' && text.length > limit.value) {
      return 'Maximum note length is ' + limit.value + '.'
    }

    notes.add(text)
    return 'Note added.'
  })

  commands.run('list', (_, scope) => scope.use(Notes).list().join('\n'))
})
```

Replace the bottom block to apply the default and the override. Use the same text
for both requests.

<!-- notebook: host -->

```ts
const runtime = createLifecycleRuntime({
  roots: [CommandHost, Notebook, NotesProvider, LengthPolicy],
})
runtime.install(CommandHost, undefined)
runtime.install(Notebook, undefined)
const storage = runtime.install(NotesProvider, 'tutorial-data/policy.sqlite')
runtime.install(LengthPolicy, { limit: 20, priority: 0 })
const override = runtime.install(LengthPolicy, { limit: 5, priority: 1 })
await runtime.settle()

const commands = runtime.bind(Commands)
console.log('With the override', JSON.stringify(await commands.run('add', 'Learn Cordis')))

await runtime.dispose(override)
console.log('After removing it', JSON.stringify(await commands.run('add', 'Learn Cordis')))
await runtime.dispose(storage)
```

```sh
node tutorial.ts
```

<!-- notebook: check remove a policy override -->

```text
With the override {"kind":"value","value":"Maximum note length is 5."}
After removing it {"kind":"value","value":"Note added."}
```

Each policy **contributes** a separate value. The priority register selects the highest
priority. Removing the override makes the default visible because it was still there.
Try giving both policies priority zero to see the conflict branch. Restore the priority
to one before you continue.
[Collision and policy checkpoint](../../examples/notebook-tutorial/08-combine-plugins.ts)

## Tell independent plugins when a note is saved

Now you want a message after a note is saved. A second plugin might write its own
audit message for the same note. A command chooses one handler. This event should
reach every registered listener. Use a service member declared with `multicast`.

Add `multicast` and `select` to the `cordis-safe` imports.

<!-- notebook: imports -->

```ts
import {
  callback,
  createLifecycleRuntime,
  defineComponent,
  defineService,
  multicast,
  operation,
  priorityRegister,
  select,
} from 'cordis-safe'
```

Add these definitions just before `Notebook`.

<!-- notebook: events -->

```ts
const NoteEvents = defineService('note events', {
  created: multicast<string>(),
})
const Listen = select(NoteEvents, { activate: ['created'] })
const Publish = select(NoteEvents, { invoke: ['created'] })

const EventHost = defineComponent({ name: 'note events host', exports: [NoteEvents] }, (ctx) => {
  ctx.provide(NoteEvents)
})

const Observer = defineComponent(
  { name: 'note observer', requires: [Listen] },
  (ctx, label: string) => {
    ctx.use(Listen).created((text) => {
      console.log(label, text)
    })
  },
)
```

`Listen` gives an observer permission to subscribe during activation. `Publish`
lets a caller send the event from inside a handler. Both refer to the same event
service. An observer with only `Listen` cannot send events using that permission.

Replace `Notebook` again. Keep the length check and add two things. Declare `Publish`
alongside its other dependencies. After the successful write, send `created` with the
text of the new note.

<!-- notebook: notebook -->

```ts
const Notebook = defineComponent(
  { name: 'notebook commands', requires: [Commands, Notes, Publish] },
  (ctx) => {
    const commands = ctx.use(Commands)

    commands.run('add', async (text, scope) => {
      const notes = scope.use(Notes)
      const limit = await notes.maxLength()
      if (limit.kind === 'conflict') return 'Conflicting length policies.'
      if (limit.kind === 'value' && text.length > limit.value) {
        return 'Maximum note length is ' + limit.value + '.'
      }

      notes.add(text)
      await scope.use(Publish).created(text)
      return 'Note added.'
    })

    commands.run('list', (_, scope) => scope.use(Notes).list().join('\n'))
  },
)
```

Install two observers, save a note, remove the first observer, and save another note.
Replace the bottom block one last time.

<!-- notebook: host -->

```ts
const runtime = createLifecycleRuntime({
  roots: [CommandHost, Notebook, NotesProvider, EventHost, Observer],
})
runtime.install(CommandHost, undefined)
runtime.install(EventHost, undefined)
runtime.install(Notebook, undefined)
const storage = runtime.install(NotesProvider, 'tutorial-data/events.sqlite')
const first = runtime.install(Observer, 'First observer heard')
runtime.install(Observer, 'Second observer heard')
await runtime.settle()

const commands = runtime.bind(Commands)
await commands.run('add', 'Learn Cordis')
await runtime.dispose(first)
await commands.run('add', 'Write a plugin')
console.log('Stored notes', JSON.stringify(await commands.run('list', '')))
await runtime.dispose(storage)
```

```sh
node tutorial.ts
```

<!-- notebook: check notify the remaining listener -->

```text
First observer heard Learn Cordis
Second observer heard Learn Cordis
Second observer heard Write a plugin
Stored notes {"kind":"value","value":"Learn Cordis\nWrite a plugin"}
```

The first listener stops hearing about new notes. The rows saved before and after its
removal are both still present. All three features used the same ownership rule.
A command registers a handler, a policy supplies a candidate value, and an observer
adds a listener. The service member determines how it combines registrations.
[Events and permissions checkpoint](../../examples/notebook-tutorial/09-publish-a-note-event.ts)

The command's database connection belongs to the storage component. The register
entries and subscriptions belong to the plugins that contribute them. The rows
belong to the notebook itself. Try explaining which of those you would expect to
survive removal of the storage component, a policy plugin, or an observer.

Next, use Cordis Lint to find a lifecycle effect that Cordis Safe cannot track from
its runtime interfaces. [Check a plugin before running it](checking-notebook-plugins.md)
