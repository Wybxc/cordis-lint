# Cordis Safe from your first plugin

You're writing a terminal notebook. You want it to answer a `help` command today. Later,
someone should be able to add a command without editing the part of your program that runs
commands. In this lesson you'll write the first plugin, remove it while the application is
running, and add a second plugin that can save and list notes.

You'll use TypeScript and Node.js. This is the first Cordis lesson.

## Set up the project

Use Node.js 24 and the pnpm version pinned in the repository's `package.json`.
Run these commands from the directory where you keep projects.

```sh
git clone https://github.com/Wybxc/cordis-lint.git
cd cordis-lint
pnpm install --frozen-lockfile
pnpm build
```

If you already have a checkout, enter its root directory and run the last two commands.
Create an empty `tutorial.ts` next to `package.json`. Keep editing this one file as you go.

## Give plugins a way to add commands

A switch statement would be enough to answer `help`. Every additional command would
then require editing that switch. Give the application a place where plugins can register
their own command handlers instead.

Start `tutorial.ts` with the imports and the description of that shared command service.

<!-- notebook: imports -->

```ts
import { callback, createLifecycleRuntime, defineComponent, defineService } from 'cordis-safe'
```

<!-- notebook: commands -->

```ts
const Commands = defineService('commands', {
  run: callback<[name: string], string, string>(),
})
```

`Commands` is the reference both sides will use to find the same service. Its `run`
member describes a table of functions. The type `[name: string]` says each function is
registered under a command name. The next `string` describes what the function receives
and the last one describes what it returns. We will send an empty input string to `help`.

### Open the command table

The service definition describes the table. Add a small part of the application that
opens it when it starts. In Cordis, a part of the application that can start and stop
independently is a **component**.

<!-- notebook: command-host -->

```ts
const CommandHost = defineComponent({ name: 'command host', exports: [Commands] }, (ctx) => {
  ctx.provide(Commands)
})
```

The first argument declares what the component offers. The second is its startup
function. `exports: [Commands]` makes that service available to other components.
`ctx.provide(Commands)` opens its managed command table. Cordis supplies the table
because `run` was declared with `callback`.

### Add the help plugin

Below `CommandHost`, append a second component. It needs the command table, so declare
`Commands` in `requires`. When the component starts, it uses the table to register a
function called `help`.

<!-- notebook: help -->

```ts
const Help = defineComponent({ name: 'help', requires: [Commands] }, (ctx) => {
  ctx.use(Commands).run('help', () => 'Available commands: help')
})
```

`CommandHost` and `Help` can be written separately. Both know the `Commands` reference
and what its members mean.

### Run the command

Append this block at the bottom of the file.

<!-- notebook: host -->

```ts
const runtime = createLifecycleRuntime({ roots: [CommandHost, Help] })
runtime.install(CommandHost, undefined)
const help = runtime.install(Help, undefined)

await runtime.settle()

const commands = runtime.bind(Commands)
console.log(JSON.stringify(await commands.run('help', '')))
```

`roots` lists which definitions the application may install directly.
`install` creates an instance of a definition. Both definitions here need no
per-instance configuration, so the second argument is `undefined`. `settle` waits
for the current startup work. The application entry point uses `bind` to send a
command to the registered handler.

```sh
node tutorial.ts
```

<!-- notebook: check first plugin -->

```text
{"kind":"value","value":"Available commands: help"}
```

The `value` tag means the command was found and called. Keep the `help` variable.
It identifies this particular installation. [First plugin checkpoint](../../examples/notebook-tutorial/01-first-plugin.ts)

## Remove the plugin

Leave the command table running and remove only the Help instance.
Add the last two lines below after your current `console.log`. The complete
bottom block should now look like this.

<!-- notebook: host -->

```ts
const runtime = createLifecycleRuntime({ roots: [CommandHost, Help] })
runtime.install(CommandHost, undefined)
const help = runtime.install(Help, undefined)

await runtime.settle()

const commands = runtime.bind(Commands)
console.log(JSON.stringify(await commands.run('help', '')))
await runtime.dispose(help)
console.log(JSON.stringify(await commands.run('help', '')))
```

```sh
node tutorial.ts
```

<!-- notebook: check remove the plugin -->

```text
{"kind":"value","value":"Available commands: help"}
{"kind":"absent"}
```

Your code never removes the `help` entry from the table directly. When `Help`
registered it during startup, Cordis recorded that the registration belonged to
that installation. Disposing the installation withdraws its registration, while the
table remains available. This is **ownership**. The work a component adds to the
running application, such as this registration, is a **lifecycle effect**.

Read the registration as a description of what the running application should
contain while this instance of `Help` is active. You used an ordinary TypeScript
function to set it up. Cordis can remove the effect because that function used
the managed command table.

Try adding a `version` command inside `Help` and calling it before and after
`dispose`. It follows the same installation. Undo that experiment before continuing
if you want your output to match the next checkpoints exactly.
[Removal checkpoint](../../examples/notebook-tutorial/02-remove-plugin.ts)

## Share notes between parts of the application

The next commands are `add` and `list`. You could keep an array inside the command
plugin, but then another part of the application would have to go through the command
plugin to read the notes. Give storage its own service. Later you'll be able to replace
how storage works while keeping the command handlers.

Add `operation` to your imports. The import block now reads as follows.

<!-- notebook: imports -->

```ts
import {
  callback,
  createLifecycleRuntime,
  defineComponent,
  defineService,
  operation,
} from 'cordis-safe'
```

### Write storage that has no dependency on commands

Add the next two blocks just above `const runtime`.

<!-- notebook: notes -->

```ts
const Notes = defineService('notes', {
  add: operation<(text: string) => void>(),
  list: operation<() => string[]>(),
})
```

An `operation` describes a method that the provider implements.
No other plugin needs to register `add` or `list`. This time `provide` takes
an implementation with both methods.

<!-- notebook: provider -->

```ts
const NotesProvider = defineComponent({ name: 'notes storage', exports: [Notes] }, (ctx) => {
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
```

The array lives inside the storage instance. `list` returns a copy so callers
can work with the result without modifying the stored notes.

### Connect the command table to storage

Add this plugin below `NotesProvider`, still above `const runtime`. It needs both
services. Its handlers receive the command's input and an object called `scope`,
which lets that particular call use its declared services.

<!-- notebook: notebook -->

```ts
const Notebook = defineComponent({ name: 'notebook commands', requires: [Commands, Notes] }, (ctx) => {
  const commands = ctx.use(Commands)

  commands.run('add', (text, scope) => {
    scope.use(Notes).add(text)
    return 'Note added.'
  })

  commands.run('list', (_, scope) => {
    return scope.use(Notes).list().join('\n')
  })
})
```

### See what happens when storage is missing

Replace everything from `const runtime` to the end of the file with this block.
Install the command plugin first, try `list`, and then install its storage.

<!-- notebook: host -->

```ts
const runtime = createLifecycleRuntime({ roots: [CommandHost, Help, Notebook, NotesProvider] })
runtime.install(CommandHost, undefined)
runtime.install(Notebook, undefined)

await runtime.settle()
const commands = runtime.bind(Commands)
console.log('Before storage', JSON.stringify(await commands.run('list', '')))

runtime.install(NotesProvider, undefined)
await runtime.settle()
await commands.run('add', 'Learn Cordis')
await commands.run('add', 'Write a plugin')
console.log('List', JSON.stringify(await commands.run('list', '')))
```

```sh
node tutorial.ts
```

<!-- notebook: check wait for storage -->

```text
Before storage {"kind":"absent"}
List {"kind":"value","value":"Learn Cordis\nWrite a plugin"}
```

Installing `Notebook` expressed that the application wanted it to run. Its
startup function waited until both declared dependencies were available. Once
storage appeared, the same installed instance started and registered its commands.
The application did not have to retry the installation.
[Dependency checkpoint](../../examples/notebook-tutorial/03-share-notes.ts)

## Decide which work runs once and which runs per command

Look again at the `list` registration. The outer function uses `ctx`.
It runs when the plugin starts and adds a handler to the table. The inner
function uses `scope`. It runs whenever somebody enters `list` and reads the
notes at that moment. Cordis calls these stages **activation** and **invocation**.

| When               | Handle  | What this plugin does                                        |
| ------------------ | ------- | ------------------------------------------------------------ |
| At activation      | `ctx`   | Registers `add` and `list` once for this start of the plugin |
| At each invocation | `scope` | Reads or writes the notebook for the current command         |

Place work that sets up a feature in activation. Place work that answers one
request in its handler. Each handle expires with its stage. Keep `ctx` inside
activation and use the `scope` passed to each new handler call.

Try making the difference visible. Replace only the bottom block again.
Read the list, add another note, then ask the very same handler to read it again.

<!-- notebook: host -->

```ts
const runtime = createLifecycleRuntime({ roots: [CommandHost, Help, Notebook, NotesProvider] })
runtime.install(CommandHost, undefined)
runtime.install(NotesProvider, undefined)
runtime.install(Notebook, undefined)
await runtime.settle()

const commands = runtime.bind(Commands)
await commands.run('add', 'Learn Cordis')
console.log('First list', JSON.stringify(await commands.run('list', '')))
await commands.run('add', 'Write a plugin')
console.log('Second list', JSON.stringify(await commands.run('list', '')))
```

```sh
node tutorial.ts
```

<!-- notebook: check read in a handler -->

```text
First list {"kind":"value","value":"Learn Cordis"}
Second list {"kind":"value","value":"Learn Cordis\nWrite a plugin"}
```

You now have a command system, a storage provider, and a plugin that joins the two.
The notes disappear when the process exits. Keep this file for the next lesson,
where you'll save them to SQLite and replace the connection while a command is using it.
[Keep notes across a restart](keeping-notes-across-restarts.md)
