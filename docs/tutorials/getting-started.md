# Build your first plugin

In [Why Cordis?](why-cordis.md), an ordinary command map could not tell which
plugin owned an entry. Let's give the terminal notebook a real managed command
and observe what happens when its owner is removed.

You will learn to define and install a component, register a command through a
service, and withdraw that command by disposing of its owner. We will build the
command service ourselves in the next lesson; for now, use the provided one.

## Set up a workspace

Use Node.js 24 and the pnpm version pinned in the repository's `package.json`.
From a directory where you keep projects, run:

```sh
git clone https://github.com/Wybxc/cordis-lint.git
cd cordis-lint
pnpm install --frozen-lockfile
pnpm build
mkdir -p tutorial-work
```

If you already have a checkout, start at its root and build it there. All shell
commands in the tutorials are run from the repository root unless stated
otherwise. Each lesson that asks you to write code uses a new file under
`tutorial-work/`. You do not have to maintain one evolving file across lessons.

The repository contains a small, reusable notebook implementation at
[examples/notebook-tutorial/notebook.ts](../../examples/notebook-tutorial/notebook.ts).
It exports `Commands`, the service reference, and `CommandHost`, a component that
makes the command table available. You can think of them as prepared teaching
materials, not as additional exports of the `cordis-safe` package.

## Define a plugin

The only new business code you need is the help plugin:

```ts
const Help = defineComponent({ name: 'help', requires: [Commands] }, (ctx) => {
  ctx.use(Commands).run('help', () => 'Available commands: help')
})
```

`defineComponent` takes a declaration and a function. The declaration says that
this component requires the command service. The function describes what an
installation should add when it becomes active. Cordis calls it the
**activation function**.

`ctx` is the activation scope, supplied by Cordis. `ctx.use(Commands)` gives
access to the command service in that scope. Here, `run` registers a handler
under the name `help`; it does not run that handler yet. The handler itself is
the function returning the greeting.

## Install and call it

Create `tutorial-work/first-plugin.ts` with the following complete program. Read
the `Help` definition first, then follow the host code underneath it.

<!-- notebook: program -->

```ts
import { createLifecycleRuntime, defineComponent } from 'cordis-safe'
import { CommandHost, Commands } from '../examples/notebook-tutorial/notebook.ts'

const Help = defineComponent({ name: 'help', requires: [Commands] }, (ctx) => {
  ctx.use(Commands).run('help', () => 'Available commands: help')
})

const runtime = createLifecycleRuntime({ roots: [CommandHost, Help] })
const host = runtime.install(CommandHost, undefined)
const help = runtime.install(Help, undefined)

try {
  await runtime.settle()
  const commands = runtime.bind(Commands)
  console.log(JSON.stringify(await commands.run('help', '')))
  await runtime.dispose(help)
  console.log(JSON.stringify(await commands.run('help', '')))
} finally {
  await runtime.dispose(help)
  await runtime.dispose(host)
}
```

There are three things happening in the host. `roots` admits the component
definitions that the host can install directly. `install` requests an instance
of a definition; the second argument is its configuration (`undefined` here).
`settle` waits for current lifecycle work. In this program, both components can
become active. In general, settling does not prove every instance is active.

Finally, `runtime.bind(Commands)` supplies the host's dispatch interface. The
same member name `run` now means _call_ the registered handler, not _register_
one. The second argument is an empty command input. The result is tagged so the
host can distinguish an answer from an unavailable command or a conflict.

Before running, predict both lines: what should the command return before and
after `dispose(help)`? The command host stays installed until the `finally` block.

```sh
node tutorial-work/first-plugin.ts
```

<!-- notebook: expect -->

```text
{"kind":"value","value":"Available commands: help"}
{"kind":"absent"}
```

Notice the absence of a `commands.delete('help')` call. Cordis recorded the
registration as a managed effect of the help installation. Disposing that
installation withdraws the registration. The command host is still available,
but no eligible `help` handler remains.

The `finally` block also disposes the host and is safe if `help` was already
disposed. This makes the small experiment a good citizen of a larger test suite.

## Keep these entities distinct

| Name in the program | What it is                                               |
| ------------------- | -------------------------------------------------------- |
| `Commands`          | The service reference shared by the provider and plugins |
| `Help`              | A reusable component definition                          |
| `help`              | The handle identifying one installed instance of `Help`  |
| `ctx`               | Authority available while the component activates        |
| `commands`          | The host's facade for managed calls to `Commands`        |

The handle does not contain the command implementation. It identifies the
instance whose lifecycle the host controls.

## Get feedback from Cordis Lint

The checker can examine the equivalent self-contained first-plugin checkpoint
without starting the notebook. From the repository root, run:

```sh
node packages/eslint-plugin-cordis/bin/cordis-lint.mjs check \
  --effects --project examples/notebook-tutorial/tsconfig.first.json
```

You should see an admitted direct-effect audit for two components. This checks
lifecycle-related obligations for that example; it is not a proof of all its
business behavior. We will learn to read refusals and Unknown results in the
[static analysis lesson](checking-notebook-plugins.md).

## Try it yourself

Inside `Help`, register a second command called `version`. Before and after
disposal, dispatch it in the host just as you dispatched `help`. Both commands
should disappear together because they have the same owner.

Then imagine installing the same component twice. Would the two calls to
`install` return the same owner? They would not. We will investigate competing
registrations in [Composing contributions](composing-notebook-plugins.md).

If you need a clean independent example, see the [first-plugin
checkpoint](../../examples/notebook-tutorial/01-first-plugin.ts) and the [removal
checkpoint](../../examples/notebook-tutorial/02-remove-plugin.ts).

[Next: Connect components through services](connecting-components.md)
