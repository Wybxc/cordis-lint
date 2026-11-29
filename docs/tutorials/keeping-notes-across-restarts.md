# Keep notes across a restart

In the first lesson, the `list` command reads from an array owned by the storage component.
If you exit Node, that array is gone. Keep editing the same `tutorial.ts`. You'll put the
rows in a file, then find out when it is safe to close a connection to that file.
[First plugin lesson](getting-started.md)

## Save notes with SQLite

Only the storage provider knows how notes are stored. Leave the `Notes` service and the
`Notebook` command plugin as they are.

Add this import at the top of `tutorial.ts`. Node 24 provides this module.

<!-- notebook: sqlite-import -->

```ts
import { DatabaseSync } from 'node:sqlite'
```

Add this helper immediately above `NotesProvider`. It creates the table if necessary and
implements the same two store methods using SQL.

<!-- notebook: provider-helper -->

```ts
function noteOperations(db: DatabaseSync) {
  db.exec('CREATE TABLE IF NOT EXISTS notes (id INTEGER PRIMARY KEY, text TEXT NOT NULL)')
  const insert = db.prepare('INSERT INTO notes (text) VALUES (?)')
  const select = db.prepare('SELECT text FROM notes ORDER BY id')

  return {
    add(text: string) {
      insert.run(text)
    },
    list() {
      return select.all().map((row) => String(row.text))
    },
  }
}
```

You could open the database with `new DatabaseSync(filename)` during activation.
When the component stopped, however, Cordis would have no record of the connection
or how to close it. Give Cordis both operations together with `ctx.acquire`.

Replace the whole `NotesProvider` definition with this one.

<!-- notebook: provider -->

```ts
const NotesProvider = defineComponent(
  { name: 'notes storage', exports: [Notes] },
  (ctx, filename: string) => {
    const db = ctx.acquire({
      acquire: () => new DatabaseSync(filename),
      release(db) {
        db.close()
        console.log('Closed SQLite connection')
      },
    })

    ctx.provide(Notes, noteOperations(db))
  },
)
```

Here the second parameter of the activation function is the configuration for this
particular installation. It tells the provider which file to open. Once the constructor
returns the connection to `acquire`, Cordis owns its release. If preparing the statements
throws, Cordis can still call `close` during rollback.

Replace the bottom block starting at `const runtime`. This time the host saves a note,
removes storage, and reopens the same file.

<!-- notebook: host -->

```ts
const runtime = createLifecycleRuntime({ roots: [CommandHost, Help, Notebook, NotesProvider] })
runtime.install(CommandHost, undefined)
runtime.install(Notebook, undefined)
const filename = 'tutorial-notes.sqlite'
const first = runtime.install(NotesProvider, filename)

await runtime.settle()
const commands = runtime.bind(Commands)
await commands.run('add', 'Saved to SQLite')

await runtime.dispose(first)
console.log('Without storage', JSON.stringify(await commands.run('list', '')))

const second = runtime.install(NotesProvider, filename)
await runtime.settle()
console.log('After reopening', JSON.stringify(await commands.run('list', '')))
await runtime.dispose(second)
```

```sh
node tutorial.ts
```

<!-- notebook: check own a database -->

```text
Closed SQLite connection
Without storage {"kind":"absent"}
After reopening {"kind":"value","value":"Saved to SQLite"}
Closed SQLite connection
```

With storage gone, the dependent plugin loses its `list` registration. When storage
returns, the plugin registers it again. Closing the connection and withdrawing commands
change what the program can do right now. The saved row belongs to the application data
and remains in the file. Running the exercise again with the same file adds another row.
[SQLite ownership checkpoint](../../examples/notebook-tutorial/05-own-a-database.ts)

## Open the database after creating its directory

Suppose the file belongs under `tutorial-data/`. Node's `mkdir` returns a promise.
A component's activation function runs synchronously, so it registers that asynchronous
work with `ctx.start`. Cordis can then wait for preparation before making the service
available.

Add these imports at the top, and keep the `DatabaseSync` import.

<!-- notebook: startup-imports -->

```ts
import { mkdir } from 'node:fs/promises'
import { dirname } from 'node:path'
```

Replace `NotesProvider` again. Keep `noteOperations` unchanged.

<!-- notebook: provider -->

```ts
const NotesProvider = defineComponent(
  { name: 'notes storage', exports: [Notes] },
  (ctx, filename: string) => {
    ctx.start(async (startup) => {
      const db = await startup.acquire({
        async acquire(signal) {
          await mkdir(dirname(filename), { recursive: true })
          signal.throwIfAborted()
          return new DatabaseSync(filename)
        },
        release: (db) => db.close(),
      })

      startup.provide(Notes, noteOperations(db))
    })
  },
)
```

`startup` is the handle for asynchronous preparation. When removal is requested during
preparation, the signal tells the work it can stop. Checking it before opening a
connection avoids opening one after a cancellation you can already see. A connection
delivered to a startup that has closed still has its registered release.

Replace the bottom block. This time send the first command immediately after
installing storage, then wait and send it again.

<!-- notebook: host -->

```ts
const runtime = createLifecycleRuntime({ roots: [CommandHost, Help, Notebook, NotesProvider] })
runtime.install(CommandHost, undefined)
runtime.install(Notebook, undefined)
const storage = runtime.install(NotesProvider, 'tutorial-data/notes.sqlite')

const commands = runtime.bind(Commands)
console.log('While preparing', JSON.stringify(await commands.run('list', '')))

await runtime.settle()
await commands.run('add', 'Ready after startup')
console.log('After publication', JSON.stringify(await commands.run('list', '')))
await runtime.dispose(storage)
```

```sh
node tutorial.ts
```

<!-- notebook: check prepare a database -->

```text
While preparing {"kind":"absent"}
After publication {"kind":"value","value":"Ready after startup"}
```

`Notebook` still declares the same dependency. It can start when the prepared
provider makes `Notes` available. Making a prepared service available is called
**publication**. [Async preparation checkpoint](../../examples/notebook-tutorial/06-prepare-a-database.ts)

## Restart storage while a command is still reading

A restart opens a new connection. What should happen if a command has already used
the old connection and still needs it?

Add a preview plugin just above `const runtime`. Its handler reads the list before
and after a pause. Two promises let you put the restart exactly between those reads.
In a real command the pause could be a separate asynchronous business operation.

<!-- notebook: preview -->

```ts
const previewStarted = Promise.withResolvers<void>()
const resumePreview = Promise.withResolvers<void>()

const Preview = defineComponent({ name: 'preview', requires: [Commands, Notes] }, (ctx) => {
  ctx.use(Commands).run('preview', async (_, scope) => {
    const notes = scope.use(Notes)
    const before = notes.list().join(', ')
    previewStarted.resolve()

    await resumePreview.promise

    const after = notes.list().join(', ')
    return before + ' -> ' + after
  })
})
```

Replace the bottom block. Wait for the first read, start the restart, then try a
fresh command before allowing the preview to finish. Do not await the restart
before releasing the preview. The restart has work that depends on the preview
finishing.

<!-- notebook: host -->

```ts
const runtime = createLifecycleRuntime({
  roots: [CommandHost, Help, Notebook, NotesProvider, Preview],
})
runtime.install(CommandHost, undefined)
runtime.install(Notebook, undefined)
runtime.install(Preview, undefined)
const storage = runtime.install(NotesProvider, 'tutorial-data/restart.sqlite')

await runtime.settle()
const commands = runtime.bind(Commands)
await commands.run('add', 'Before restart')

const preview = commands.run('preview', '')
await previewStarted.promise

const restarting = runtime.restart(storage)
console.log('New request during restart', JSON.stringify(await commands.run('list', '')))

resumePreview.resolve()
console.log('In-flight preview', JSON.stringify(await preview))

await restarting
await runtime.settle()
console.log('After restart', JSON.stringify(await commands.run('list', '')))
await runtime.dispose(storage)
```

```sh
node tutorial.ts
```

<!-- notebook: check restart with a held read -->

```text
New request during restart {"kind":"absent"}
In-flight preview {"kind":"value","value":"Before restart -> Before restart"}
After restart {"kind":"value","value":"Before restart"}
```

The preview read twice through the connection it received on entry. Cordis calls
the services published by one activation a **generation**. An admitted command
keeps its bound generation while it runs. Waiting for accepted work to finish
before releasing what it uses is called **draining**.

| When                        | Preview that already started                   | New requests                            |
| --------------------------- | ---------------------------------------------- | --------------------------------------- |
| Before the restart          | Reads from the first connection                | Use the first connection                |
| While the preview is paused | Keeps the first connection open                | See that `list` is temporarily absent   |
| After the restart settles   | Has finished so the first connection can close | Use the new connection to the same file |

New callers during this restart see a gap. The replacement can serve after the
old work is drained and the new connection is ready. A long-running handler can
hold up that process. A cancellation signal asks it to stop, and cleanup still
waits for the accepted work to acknowledge completion.
[Held-read checkpoint](../../examples/notebook-tutorial/07-restart-with-a-held-read.ts)

Your application can now swap a storage implementation and preserve both stored
data and the bindings of an admitted command. In the next lesson, two plugins
try to change the same part of the application.
[Let plugins extend the same application](composing-notebook-plugins.md)
