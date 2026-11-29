# Compose contributions

A plugin that registers a command adds something to the application. A plugin
that adds a policy or subscribes to an event does much the same thing. The
runtime records each addition separately and associates it with an owner.

We call these additions **contributions**. Each managed service member has a
rule for combining its contributions. In this lesson, you will compare three
rules: selecting a handler, selecting a value, and notifying listeners. No
SQLite or asynchronous startup is needed.

## Two plugins, one command

In the first lesson, one `Help` installation registered `help`. What if two
installations both register it? A conventional map might silently overwrite one
registration. Cordis's callback member instead selects the unique eligible
handler at the highest priority. The default priority is zero; a tie at the
highest priority is a conflict.

Create `tutorial-work/two-plugins.ts`:

<!-- notebook: program -->

```ts
import { createLifecycleRuntime } from 'cordis-safe'
import { CommandHost, Commands, Help, show } from '../examples/notebook-tutorial/notebook.ts'

const runtime = createLifecycleRuntime({ roots: [CommandHost, Help] })
const host = runtime.install(CommandHost, undefined)
const first = runtime.install(Help, undefined)
const second = runtime.install(Help, undefined)
try {
  await runtime.settle()
  const commands = runtime.bind(Commands)
  show('Two help plugins', await commands.run('help', ''))
  await runtime.dispose(second)
  show('One help plugin', await commands.run('help', ''))
} finally {
  await runtime.dispose(second)
  await runtime.dispose(first)
  await runtime.dispose(host)
}
```

Predict both outputs. Remember that a component definition is not its instance:
`first` and `second` own separate registrations.

```sh
node tutorial-work/two-plugins.ts
```

<!-- notebook: expect -->

```text
Two help plugins {"kind":"conflict"}
One help plugin {"kind":"value","value":"Available commands: help"}
```

Removing one contribution does not restore a saved value or re-register the
other handler. The first contribution was present all along. The selection
rule now has a unique winner.

## A policy that can be overridden and withdrawn

Suppose the notebook has a maximum note length of 20 characters, but a plugin
temporarily reduces it to 5. If we model the policy as a mutable variable,
every plugin that changes it must agree on what to restore when it leaves.

Instead, model it as a collection of independently owned candidate values.
`priorityRegister` manages that collection and selects the value with the unique
highest-priority eligible contribution. Its first type parameter is the tuple
of keys, just like `callback`. Here `[]` means one shared, unkeyed policy.

Create `tutorial-work/length-policy.ts`:

<!-- notebook: program -->

```ts
import { createLifecycleRuntime, defineComponent, defineService, priorityRegister } from 'cordis-safe'
import {
  CommandHost,
  Commands,
  MemoryNotes,
  Notes,
  show,
} from '../examples/notebook-tutorial/notebook.ts'

const Limits = defineService('notebook policy', {
  maxLength: priorityRegister<[], number>(),
})
const PolicyHost = defineComponent({ name: 'policy host', exports: [Limits] }, (ctx) => {
  ctx.provide(Limits)
})
const Limit = defineComponent(
  { name: 'length policy', requires: [Limits] },
  (ctx, config: { value: number; priority: number }) => {
    ctx.use(Limits).maxLength(config)
  },
)
const LimitedAdd = defineComponent(
  { name: 'limited add', requires: [Commands, Notes, Limits] },
  (ctx) => {
    ctx.use(Commands).run('add', async (text, scope) => {
      const maximum = await scope.use(Limits).maxLength()
      if (maximum.kind !== 'value') return 'No unique length policy.'
      if (text.length > maximum.value) return 'Maximum note length is ' + maximum.value + '.'
      scope.use(Notes).add(text)
      return 'Note added.'
    })
  },
)

const runtime = createLifecycleRuntime({
  roots: [CommandHost, MemoryNotes, PolicyHost, Limit, LimitedAdd],
})
const handles = [
  runtime.install(CommandHost, undefined),
  runtime.install(MemoryNotes, undefined),
  runtime.install(PolicyHost, undefined),
  runtime.install(Limit, { value: 20, priority: 0 }),
  runtime.install(LimitedAdd, undefined),
]
const override = runtime.install(Limit, { value: 5, priority: 1 })
handles.push(override)
try {
  await runtime.settle()
  const commands = runtime.bind(Commands)
  const policy = runtime.bind(Limits)
  show('Limit with override', await policy.maxLength())
  show('Add with override', await commands.run('add', 'Learn Cordis'))
  await runtime.dispose(override)
  show('Limit after unloading override', await policy.maxLength())
  show('Add after unloading override', await commands.run('add', 'Learn Cordis'))
} finally {
  for (const handle of handles.reverse()) await runtime.dispose(handle)
}
```

`Limit` takes per-instance configuration so that the same definition can provide
different values and priorities. `LimitedAdd` reads the selected value inside
its command handler; it does not own that value. Notice that we install
`LimitedAdd` rather than the ordinary `Notebook` plugin, to avoid competing
`add` handlers.

```sh
node tutorial-work/length-policy.ts
```

<!-- notebook: expect -->

```text
Limit with override {"kind":"value","value":5}
Add with override {"kind":"value","value":"Maximum note length is 5."}
Limit after unloading override {"kind":"value","value":20}
Add after unloading override {"kind":"value","value":"Note added."}
```

The policy contribution of value 20 was not overwritten. The selection simply
changed after the owner of value 5 was removed. Change the override's priority
to 0 and predict the new result: there is no unique maximum-priority candidate.
The handler deliberately declines a write when no unique policy is available.
That decision belongs to the application, not to the register itself.

## An event that reaches several plugins

Sometimes choosing one winner is wrong. Suppose each time a note is saved, both
an audit plugin and a notification plugin should hear about it. We want all
eligible listeners, not a conflict between them. Use `multicast`.

The service member describes a payload type. Subscribers call the member during
activation with a listener function; a publisher calls the same member during
invocation with a payload.

Create `tutorial-work/note-events.ts`. This experiment uses the full event
service reference on both sides; we will restrict their permissions later.

<!-- notebook: program -->

```ts
import { createLifecycleRuntime, defineComponent, defineService, multicast } from 'cordis-safe'
import {
  CommandHost,
  Commands,
  MemoryNotes,
  Notes,
  show,
} from '../examples/notebook-tutorial/notebook.ts'

const NoteEvents = defineService('note events', { created: multicast<string>() })
const EventHost = defineComponent({ name: 'event host', exports: [NoteEvents] }, (ctx) => {
  ctx.provide(NoteEvents)
})
const Save = defineComponent({ name: 'save', requires: [Commands, Notes, NoteEvents] }, (ctx) => {
  ctx.use(Commands).run('add', async (text, scope) => {
    scope.use(Notes).add(text)
    await scope.use(NoteEvents).created(text)
    return 'Note added.'
  })
})
const Observer = defineComponent({ name: 'observer', requires: [NoteEvents] }, (ctx, label: string) => {
  ctx.use(NoteEvents).created((note) => {
    console.log(label + ': ' + note)
  })
})

const runtime = createLifecycleRuntime({ roots: [CommandHost, MemoryNotes, EventHost, Save, Observer] })
const handles = [
  runtime.install(CommandHost, undefined),
  runtime.install(MemoryNotes, undefined),
  runtime.install(EventHost, undefined),
  runtime.install(Save, undefined),
]
const first = runtime.install(Observer, 'audit')
handles.push(first, runtime.install(Observer, 'notification'))
try {
  await runtime.settle()
  const commands = runtime.bind(Commands)
  show('First add', await commands.run('add', 'Learn Cordis'))
  await runtime.dispose(first)
  show('Second add', await commands.run('add', 'Write a plugin'))
} finally {
  for (const handle of handles.reverse()) await runtime.dispose(handle)
}
```

```sh
node tutorial-work/note-events.ts
```

<!-- notebook: expect -->

```text
audit: Learn Cordis
notification: Learn Cordis
First add {"kind":"value","value":"Note added."}
notification: Write a plugin
Second add {"kind":"value","value":"Note added."}
```

An observer owns a subscription, not the notes it observes. Removing it
withdraws that subscription. It does not undo earlier writes or log messages.
Multicast admits the eligible listeners as a batch and reports their delivery
results. This deliberately small publisher ignores the report; production code
should decide how to handle absent listeners, conflicts, and listener failures.

## Choose a combination rule, not just an API name

| I want ...                                                | Choose ...         |
| --------------------------------------------------------- | ------------------ |
| one provider to implement a normal method                 | `operation`        |
| plugins to compete to answer a named request              | `callback`         |
| plugins to supply values with an explicit precedence rule | `priorityRegister` |
| plugins to receive the same notification independently    | `multicast`        |

All three managed members attribute contributions to owners. Their selection
or combination rules differ. In particular, multicast is not a way of resolving
a tied callback, and a priority register is not a mutable field with an undo
stack.

**Exercise.** You want plugins to add notebook export formats, define a preferred
export format, and report that an export has completed. Choose a service member
for each role and explain what should remain if you unload one plugin. Then
implement just the preferred-format policy by adapting the length example.

For more complete examples, see the [collision and policy checkpoint](../../examples/notebook-tutorial/08-combine-plugins.ts)
and [event checkpoint](../../examples/notebook-tutorial/09-publish-a-note-event.ts).
The event checkpoint also uses projections, introduced in a later lesson.

[Next: Own a resource](owning-resources.md)
