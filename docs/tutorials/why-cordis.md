# Why Cordis?

You know TypeScript. You can write an application with functions, classes, and a
few imported libraries. Why would you need another way to organize it?

Imagine a terminal notebook. It accepts commands such as `help`, `add`, and
`list`. We want people to install a plugin that adds a command, and remove the
plugin again without restarting the notebook. The program that accepts commands
should not need to know which plugins exist.

By the end of this lesson, you should be able to explain what a lifecycle effect
is and why Cordis Safe manages it. We will not use the Cordis API yet.

## Start with an ordinary command table

A map is a perfectly good starting point. The key is a command name; the value
is a function that answers a command.

```ts
type Handler = (input: string) => string
const commands = new Map<string, Handler>()

commands.set('help', () => 'Available commands: help')
console.log(commands.get('help')?.(''))
```

The application can look up `help` without knowing who installed it. A second
plugin can register a different command without editing a central switch.

Now suppose the help plugin goes away. Its function is still stored in the map.
Unless someone removes it, the application can keep calling it.

A natural fix is for each plugin to return a cleanup function:

```ts
function installHelp() {
  commands.set('help', () => 'Available commands: help')
  return () => commands.delete('help')
}
```

That solves the simplest case. But consider two independently installed plugins:

```ts
const removeA = installHelp()
commands.set('help', () => 'Help from plugin B')
removeA()
console.log(commands.has('help')) // false
```

Plugin A has accidentally deleted the entry installed by B. Saving the previous
value is not a general fix either: B might be removed before A, or A might be
removed while its old value is hidden by B.

The map knows the current value, but not **which installation owns which
registration**. We can build that bookkeeping ourselves. It becomes much more
interesting when plugins also depend on other plugins, open resources, or have
requests already in progress when we try to remove them.

## Name the problem

A **component** is a part of an application that the host can install and remove.
A component definition describes how to set up that part; each installation has
its own lifetime.

A **lifecycle effect** is work associated with such a lifetime: registering a
command, subscribing to an event, contributing a policy, or acquiring a resource.
A managed effect has an **owner**, so withdrawing one owner's contribution need
not remove another owner's work.

Not everything a component does should be undone. If a user saves a note, that
note is application data. Removing the plugin that accepted the write should not
necessarily erase the note.

| Thing a notebook creates | Intended lifetime                                  |
| ------------------------ | -------------------------------------------------- |
| Registration for `help`  | While its plugin is available                      |
| SQLite connection        | Until its owner retires and work using it finishes |
| A saved note             | According to the notebook's data policy            |

The last row is a business decision. Cordis does not infer it from a database
write or automatically undo arbitrary I/O.

## The idea behind Cordis Safe

Instead of letting every plugin separately implement registration, replacement,
and cleanup, give the application a runtime that manages these relationships.

```mermaid
flowchart LR
    H[Application host] -->|install / dispose| R[Runtime]
    R -->|activate| C[Plugin instance]
    C -->|register a managed effect| S[Command service]
    H -->|dispatch help| S
```

A **service** is a shared interface. In our notebook, it exposes a way to
register commands and a way to dispatch them. The runtime knows the components
using that interface and the lifetime of the effects created through it.

Cordis Safe supplies these managed interfaces and runtime checks. Cordis Lint is
a separate static checker: it examines TypeScript to establish or report problems
with lifecycle-related obligations, including effects that escape the managed
interfaces. It can also report that it lacks enough evidence. Neither tool
magically makes arbitrary application code correct.

## Before you continue

Suppose two plugins both offer `help`. Imagine storing both registrations,
including their owners, rather than overwriting one map entry. If you remove
only B, which registration should remain? What should happen while both are
present? We will choose explicit rules for that in a later lesson.

For now, remember the question that drives the whole tutorial: **who owns this
work, and for how long should it be available?**

[Next: Build your first plugin](getting-started.md)
