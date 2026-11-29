# Restrict what a plugin can do

In [Compose contributions](composing-notebook-plugins.md), an observer received
note-created events and a command handler published them. Both components used
the full `NoteEvents` reference. But these two roles have different needs:
the observer should subscribe, while the command handler should publish.

A dependency says which service a component needs. A **capability projection**
can say more precisely which members it may use and in which phases. This
lesson teaches you to give each component the authority needed for its role.

## Start from the intended permissions

The event service is the same as before:

```ts
const NoteEvents = defineService('note events', {
  created: multicast<string>(),
})
```

A full reference includes both the subscription and emission faces of the
member. The two components do not need both. Before introducing syntax, write
down the desired authority:

| Role      | During activation      | During invocation              |
| --------- | ---------------------- | ------------------------------ |
| Observer  | Subscribe to `created` | No authority to emit `created` |
| Publisher | No need to subscribe   | Emit `created`                 |

This is an example of the principle of least privilege: give a component the
interface necessary for its job, rather than everything it could possibly use.

## Describe the two grants

```ts
const Listen = select(NoteEvents, { activate: ['created'] })
const Publish = select(NoteEvents, { invoke: ['created'] })
```

`select` creates a projection of an existing service. The keys `activate` and
`invoke` describe phase-specific member lists. The projections refer to the
same event provider, but express different authority.

Declare the projection itself as a dependency. For instance, an observer can
subscribe through `Listen`:

```ts
const Observer = defineComponent(
  { name: 'note observer', requires: [Listen] },
  (ctx, { label, notices }: { label: string; notices: string[] }) => {
    ctx.use(Listen).created((note) => {
      notices.push(label + ': ' + note)
    })
  },
)
```

The publisher declares `Publish`, not `Listen` or the complete `NoteEvents`
reference. It emits after it saves a note:

```ts
const AnnouncingNotebook = defineComponent(
  { name: 'announcing add command', requires: [Commands, Notes, Publish] },
  (ctx) => {
    ctx.use(Commands).run('add', async (text, scope) => {
      scope.use(Notes).add(text)
      const emission = await scope.use(Publish).created(text)
      return emission.kind === 'delivered'
        ? 'Notified ' + emission.fulfilled + ' listeners.'
        : 'No listeners.'
    })
  },
)
```

The provider still exports and provides `NoteEvents`. The consumer uses a
narrower view of it. No second event table is created. Reuse the same
projection object in the dependency declaration and in `use`; recreating a
projection with identical member names creates another grant identity.

## Observe behavior with restricted authority

The existing [event checkpoint](../../examples/notebook-tutorial/09-publish-a-note-event.ts)
contains these definitions, a provider, two observers, and a host that removes
one observer between writes. Run it:

```sh
node examples/notebook-tutorial/09-publish-a-note-event.ts
```

```text
First add {"kind":"value","value":"Notified 2 listeners."}
Second add {"kind":"value","value":"Notified 1 listeners."}
Delivered notes ["first: Learn Cordis","second: Learn Cordis","second: Write a plugin"]
```

The event works just as before. Narrowing the interface did not change the
intended behavior; it removed authority the component did not need. The
checkpoint's simple response summarizes fulfilled listeners, not the complete
delivery result. A real publisher should account for rejected listeners and
provider conflicts according to its application policy.

## Test the boundary, not just the happy path

Imagine adding the following line inside the observer's listener, using the
listener's second argument `scope`:

```ts
await scope.use(Listen).created('fabricated note')
```

This should not be permitted: `Listen` supplies no invocation member named
`created`. To see the type boundary, copy the event checkpoint to your own
workspace:

```sh
cp examples/notebook-tutorial/09-publish-a-note-event.ts tutorial-work/capability-test.ts
```

In the copy, change the import of `./notebook.ts` to
`../examples/notebook-tutorial/notebook.ts`. Change the listener to
`async (note, scope) =>` and insert the line above. Create
`tutorial-work/tsconfig.capability-test.json`:

```json
{
  "extends": "../tsconfig.base.json",
  "compilerOptions": { "lib": ["ES2024"], "noEmit": true },
  "include": ["capability-test.ts"]
}
```

```sh
node node_modules/typescript/bin/tsc -p tutorial-work/tsconfig.capability-test.json
```

Expect the invalid invocation to fail type checking. Remove the invalid line
and check again; the rest of the program should type-check. These temporary
files live outside the repository's checked example directory.
Do not bypass the type checker to make the incorrect example run. The runtime
also checks declared authority and scope validity. The project's
[Agent Harness integration test](../../tests/integration/agent-harness.test.mjs)
includes actual rejected capability uses.

A projection is an interface restriction, not an operating-system sandbox.
A TypeScript plugin may still call arbitrary libraries unless other measures
constrain it. Cordis Lint helps identify unmanaged behavior, and the Realm
mechanism restricts how managed providers are shared across application
boundaries. Those mechanisms do not turn arbitrary third-party JavaScript into
untrusted-code isolation.

**Exercise.** Design three grants for a service containing a command callback,
a policy register, and an event. Give a policy editor permission to contribute
a policy but not invoke a command; give a caller permission to dispatch a
command and read a policy; give an observer only the subscription member.
Write the projections before writing any components.

[Restrict capabilities](../how-to/restrict-capabilities.md) · [Isolate tenants](../how-to/isolate-tenants.md)

[Next: Check a plugin before running it](checking-notebook-plugins.md)
