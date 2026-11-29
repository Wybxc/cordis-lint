# Build an extensible notebook

Build a terminal notebook whose plugins add commands, select policies, and own a SQLite connection. Each stage is a complete TypeScript program. Run it first, then make the suggested change and compare the result.

Use Node.js 24 and the pnpm version in the root package manifest. Run the commands from the repository root.

```sh
pnpm install --frozen-lockfile
pnpm build
```

## 1. Add the first command

The notebook needs a `help` command. Define a service protocol whose `run` member takes a command name as its key, a string as its input, and returns a string. The command host provides the service. The help plugin requires it and contributes a handler during activation.

```ts
const Commands = defineService('commands', {
  run: callback<[name: string], string, string>(),
})

const CommandHost = defineComponent({ name: 'command host', exports: [Commands] }, (ctx) => {
  ctx.provide(Commands)
})

const Help = defineComponent({ name: 'help', requires: [Commands] }, (ctx) => {
  ctx.use(Commands).run('help', () => 'Available commands: help')
})
```

The host admits both definitions in `createLifecycleRuntime({ roots: [CommandHost, Help] })` and installs each definition. After `await runtime.settle()`, the host uses `runtime.bind(Commands).run('help', '')`. The result describes which handler selection occurred. [Complete first plugin](../../examples/notebook-tutorial/01-first-plugin.ts)

```sh
node examples/notebook-tutorial/01-first-plugin.ts
```

```text
{"kind":"value","value":"Available commands: help"}
```

Edit a copy of the script in the same directory. Add a `version` registration to `Help`, then call `commands.run('version', '')` and print its result.

## 2. Remove a plugin

Run `help`, dispose the help plugin's install handle, then run the same command again. Keep the command host installed. The registration belongs to that help instance, so disposal withdraws its entry from the service. [Removal stage](../../examples/notebook-tutorial/02-remove-plugin.ts)

```ts
await runtime.dispose(help)
console.log(JSON.stringify(await commands.run('help', '')))
```

```sh
node examples/notebook-tutorial/02-remove-plugin.ts
```

```text
{"kind":"value","value":"Available commands: help"}
{"kind":"absent"}
```

Add a second command to the help plugin and call it on both sides of `dispose`. Its registration follows the same handle.

## 3. Let two plugins share notes

The command plugin needs somewhere to store notes. Give the store its own protocol, declare it as a dependency of `Notebook`, and put the array inside the `MemoryNotes` provider. The provider's `list` returns a copy, so callers can sort their own result without changing the store. [Shared definitions](../../examples/notebook-tutorial/notebook.ts)

```ts
const Notes = defineService('notes', {
  add: operation<(text: string) => void>(),
  list: operation<() => string[]>(),
})
```

The stage installs `Notebook` first and calls `list`. Its command appears after the host installs `MemoryNotes`, which satisfies the waiting dependency. The script then adds two notes. [Dependent collaboration stage](../../examples/notebook-tutorial/03-share-notes.ts)

```sh
node examples/notebook-tutorial/03-share-notes.ts
```

```text
Before storage {"kind":"absent"}
List {"kind":"value","value":"Learn Cordis\nWrite a plugin"}
```

Replace either input passed to `commands.run('add', ...)` and check the list. The command component uses the store through `scope.use(Notes)` inside its handlers.

## 4. Read inside an invocation

Add a preview that waits for a turn of the event loop before making a fresh read. The activation callback runs synchronously and registers the command once for that generation. The registered handler runs for each request and can await business work. Its Call Scope supplies the service binding for that invocation. [Preview stage](../../examples/notebook-tutorial/04-read-in-a-handler.ts)

```ts
ctx.use(Commands).run('preview', async (heading, scope) => {
  await nextTurn()
  const notes = scope.use(Notes).list()
  return heading + '\n' + notes.map((note) => '- ' + note).join('\n')
})
```

```sh
node examples/notebook-tutorial/04-read-in-a-handler.ts
```

```text
First preview {"kind":"value","value":"Notebook\n- Learn Cordis"}
Second preview {"kind":"value","value":"Notebook\n- Learn Cordis\n- Write a plugin"}
```

Change the heading of the second request. Each request renders its own heading and observes the store when its handler executes.

## 5. Own a SQLite connection

Keep notes across a store reload by changing the installed `Notes` provider to `SQLiteNotes`. The provider opens a real SQLite file, creates the notes table, and publishes the same methods used by the command plugin. Register the connection and its release together. The runtime calls the release during teardown, after the users of that generation have drained. [SQLite provider](../../examples/notebook-tutorial/sqlite.ts)

```ts
const store = ctx.acquire({
  acquire: () => openNotes(options),
  release: (store) => store.close(),
})
ctx.provide(Notes, store.operations)
```

Run the script. It writes to a temporary database, disposes the provider, and installs it again with the same file. The connection log records actual opens and closes. [SQLite ownership stage](../../examples/notebook-tutorial/05-own-a-database.ts)

```sh
node examples/notebook-tutorial/05-own-a-database.ts
```

```text
With storage removed {"kind":"absent"}
After reopening the file {"kind":"value","value":"Saved to SQLite"}
Connections ["open 1","close 1","open 2","close 2"]
```

Add a second insert before disposing the first provider and verify that both rows survive reopening. The script deletes the temporary directory after closing the components.

## 6. Prepare the store asynchronously

The database directory may need creating before the connection opens. Use `ctx.start` to register asynchronous preparation from the synchronous activation callback. Inside the Startup Scope, acquire the connection and stage the provision with `startup.provide`. The dependent command becomes available when the startup generation publishes. [Async SQLite provider](../../examples/notebook-tutorial/sqlite.ts)

```ts
ctx.start(async (startup) => {
  const store = await startup.acquire({
    async acquire(signal) {
      await mkdir(dirname(options.filename), { recursive: true })
      signal.throwIfAborted()
      return openNotes(options)
    },
    release: (store) => store.close(),
  })
  startup.provide(Notes, store.operations)
})
```

The executable stage adds a gate inside `acquire` to pause the connection before it opens. It calls the command once while preparation is pending, then releases the gate and waits for settlement. [Async preparation stage](../../examples/notebook-tutorial/06-prepare-a-database.ts)

```sh
node examples/notebook-tutorial/06-prepare-a-database.ts
```

```text
While opening storage {"kind":"absent"}
After startup {"kind":"value","value":"Ready after startup"}
Connections ["open 1","close 1"]
```

Put another command call before releasing the gate. Both calls see the same pending startup.

## 7. Restart while a read is in flight

Read the old SQLite connection, pause the handler, and issue `runtime.restart(storage)` from the host. The host can attempt another request during retirement. This example has one store provider, so the new request sees a temporary gap.

```ts
const restarting = runtime.restart(storage)
const drain = runtime.drainRetired()
```

The admitted preview keeps the binding it captured. Its second SQL read still succeeds after the restart request. The old connection closes after the preview completes, and the replacement opens the same file. The host uses `drainRetired()` to wait for retiring managed work to finish. A handler that stays paused can keep the drain pending. The script releases its gate before awaiting those promises, which lets the held call finish. [Held read and drain stage](../../examples/notebook-tutorial/07-restart-with-a-held-read.ts)

```sh
node examples/notebook-tutorial/07-restart-with-a-held-read.ts
```

```text
New request during restart {"kind":"absent"}
While the old preview waits {"drained":false,"connections":["open 1"]}
Admitted preview {"kind":"value","value":"Before restart -> Before restart"}
After restart {"kind":"value","value":"Before restart"}
Connections ["open 1","close 1","open 2"]
```

Move the second `notes.list()` above the gate and compare what this changes about the experiment. Keep it below the gate to test whether the retired connection remains usable by the admitted call.

## 8. Resolve collisions through the protocol

Two help plugins contribute the same key and default priority. Asking for `help` reports `conflict`. Removing one plugin restores a unique handler.

For maximum note length, use a `priorityRegister`. Install the default length of 20 at priority 0 and a temporary length of 5 at priority 1. The add handler reads the winning value using its invocation scope. Removing the override exposes the default again. [Collision and policy stage](../../examples/notebook-tutorial/08-combine-plugins.ts)

```sh
node examples/notebook-tutorial/08-combine-plugins.ts
```

```text
Two help plugins {"kind":"conflict"}
One help plugin {"kind":"value","value":"Available commands: help"}
Limit with override {"kind":"value","value":5}
Add with override {"kind":"value","value":"Maximum note length is 5."}
Limit after unloading override {"kind":"value","value":20}
Add after unloading override {"kind":"value","value":"Note added."}
```

Change the override priority to 0. Inspect both the policy result and the add handler's response when there is no unique policy.

## 9. Give listeners and publishers different permissions

Add a multicast `created` member. Let the command emit during invocation and let observer plugins subscribe during activation. Declare each plugin's exact projection in its dependencies. Both projections reach the same event service.

```ts
const Listen = select(NoteEvents, { activate: ['created'] })
const Publish = select(NoteEvents, { invoke: ['created'] })
```

Run the command twice with two observers installed, disposing the first observer between calls. The emission results and delivered messages show which owned registrations remain. [Event and projection stage](../../examples/notebook-tutorial/09-publish-a-note-event.ts)

```sh
node examples/notebook-tutorial/09-publish-a-note-event.ts
```

```text
First add {"kind":"value","value":"Notified 2 listeners."}
Second add {"kind":"value","value":"Notified 1 listeners."}
Delivered notes ["first: Learn Cordis","second: Learn Cordis","second: Write a plugin"]
```

Dispose the second observer before the second call too. The note still saves and the emission has no listeners.

## 10. Check the code you wrote

Use the checker on three small TypeScript projects. JSON reports include the overall verdict, coverage counts under `coverage`, and individual obligations. Start with the first plugin, then check activation code that installs an ambient process listener, and finally check a working command that reads a text file. [First project](../../examples/notebook-tutorial/tsconfig.first.json), [Process-listener example](../../examples/notebook-tutorial/lint/refused.ts), [File-import example](../../examples/notebook-tutorial/lint/unknown.ts)

```sh
node packages/eslint-plugin-cordis/bin/cordis-lint.mjs check --effects --project examples/notebook-tutorial/tsconfig.first.json --format json
node packages/eslint-plugin-cordis/bin/cordis-lint.mjs check --effects --project examples/notebook-tutorial/tsconfig.refused.json --format json
node packages/eslint-plugin-cordis/bin/cordis-lint.mjs check --effects --project examples/notebook-tutorial/tsconfig.unknown.json --format json
```

| Project          | JSON verdict | What to inspect                                               | Exit |
| ---------------- | ------------ | ------------------------------------------------------------- | ---- |
| First plugin     | `admitted`   | The bounded source obligations are verified.                  | 0    |
| Process listener | `refused`    | `CL6003` points to `process.on` in activation.                | 1    |
| File import      | `unknown`    | `CL6000` identifies code that needs separate effect evidence. | 0    |

Run the file import to see that a program with open source obligations can still execute through the runtime. Select `--strict` when you need the check to fail for open obligations. The strict command below exits with status 1. [CLI reference](../reference/cli.md)

```sh
node examples/notebook-tutorial/lint/unknown.ts
node packages/eslint-plugin-cordis/bin/cordis-lint.mjs check --effects --strict --project examples/notebook-tutorial/tsconfig.unknown.json
```

The first command prints the contents of the bundled note.

```text
Imported {"kind":"value","value":"Notes from a real file"}
```

## Keep building

For a practical next step, move the same command and resource pattern into an HTTP endpoint, or use it to add a tool to an agent. [HTTP and SQLite tutorial](./building-an-http-app.md), [Agent tutorial](./building-an-agent.md)

Review the scope reference when you need to decide where to register a capability, prepare a resource, or run business work. [Scopes reference](../reference/scopes.md)
