# Own a resource

The notebook can already own registrations and policy contributions. A database
connection is different: it is created by an external library, and that library
expects someone to close it. We need a way to tell Cordis about that obligation.

This lesson introduces `acquire` and `release`. You will first work with a
resource whose only behavior is printing its lifetime, then use the same idea
with a real SQLite connection.

## A resource has two operations

Every resource we want Cordis to manage has an acquisition and a corresponding
release. Here is a resource that logs when it is opened and closed. It has no
files, network connections, or business logic.

Create `tutorial-work/resource.ts`:

<!-- notebook: program -->

```ts
import { createLifecycleRuntime, defineComponent } from 'cordis-safe'

const Owner = defineComponent({ name: 'resource owner' }, (ctx) => {
  ctx.acquire({
    acquire() {
      console.log('open')
      return { close: () => console.log('close') }
    },
    release(resource) {
      resource.close()
    },
  })
})

const runtime = createLifecycleRuntime({ roots: [Owner] })
const owner = runtime.install(Owner, undefined)
try {
  await runtime.settle()
  console.log('installed')
} finally {
  await runtime.dispose(owner)
}
console.log('disposed')
```

```sh
node tutorial-work/resource.ts
```

<!-- notebook: expect -->

```text
open
installed
close
disposed
```

`ctx.acquire` calls the synchronous acquisition function and associates the
successfully returned resource (a **lease**) with the current activation's
lifetime. The release function tells Cordis what cleanup to perform. A driver
is the object containing these two functions. The component does not manually
call `close` during disposal.

Now predict what happens if activation throws after a successful acquisition.
The runtime owns the handed-off lease and can release it during rollback. But
if `acquire` itself throws before it hands off a resource, the driver must clean
up any resource it created internally. Cordis cannot release a handle that it
never received. The driver also remains responsible for correct release behavior.

## Use the same pattern for SQLite

Our `Notes` service defines `add` and `list`; the command plugin has no reason to
know whether those methods use an array or a database. That gives us a natural
resource-owning component: the storage provider.

The repository's [SQLite teaching module](../../examples/notebook-tutorial/sqlite.ts)
contains `openNotes(options)`. It opens a database, prepares SQL statements, and
returns an object with `operations` and `close`. It closes the connection itself
if preparation fails before the object is returned.

The following is the actual provider from that module:

```ts
export const SQLiteNotes = defineComponent(
  { name: 'SQLite notes', exports: [Notes] },
  (ctx, options: StoreOptions) => {
    const store = ctx.acquire({
      acquire: () => openNotes(options),
      release: (store) => store.close(),
    })
    ctx.provide(Notes, store.operations)
  },
)
```

Compare it to `Owner`. The acquisition now returns a real object whose methods
access the database. The managed `release` closes it. The service provider
publishes only the note operations to consumers; the connection is an
implementation detail.

There are two lifetimes here: the connection and the stored data. Closing a
SQLite connection is not deleting the database file. A different storage
provider can open that file and read the same notes.

## Run the storage experiment

Rather than copy SQL setup and temporary-directory cleanup, run the complete
[SQLite checkpoint](../../examples/notebook-tutorial/05-own-a-database.ts).
It installs the command notebook and a storage provider, writes a note, removes
storage, opens the same temporary file through a new installation, and cleans
up at the end. The temporary database keeps the experiment repeatable.

```sh
node examples/notebook-tutorial/05-own-a-database.ts
```

```text
With storage removed {"kind":"absent"}
After reopening the file {"kind":"value","value":"Saved to SQLite"}
Connections ["open 1","close 1","open 2","close 2"]
```

The `list` command is unavailable while its required storage service is absent.
Once storage returns, the notebook can activate again. The note survives because
it was stored in the file, not because Cordis retained the original connection.
The connection log shows two independent acquisitions and releases.

## Decide who should own a resource

An application may need a connection for its entire component lifetime, or it
may need a short-lived file handle while answering one request. These are not
the same lifetime. We have learned the first case here. For request-local
resources, Cordis has a separate `scope.acquire` interface whose service must
be declared in `resources`; see [Manage resources](../how-to/manage-resources.md)
when you need it.

**Exercise.** In the small `Owner` example, acquire a second resource that prints
`open B` and `close B`. Predict the release order when the component is disposed.
It should be reverse acquisition order. Then, in a copy, throw an exception
immediately after both acquisitions. Observe which cleanup messages appear.
Check the failed activation through `runtime.inspect()`; `settle()` alone need
not report activation success.

[Next: Prepare a service asynchronously](async-startup.md)
