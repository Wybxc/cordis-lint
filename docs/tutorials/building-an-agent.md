# Project B: Build an extensible tool system for an agent

A command notebook lets a user choose a command. An agent can choose a tool
from a directory instead. The tool needs both a description that the agent
can discover and an implementation that can be invoked.

We will build this tool system, not a full language model. Our tiny deterministic
chooser stands in for a model's tool-selection step. The lesson uses the same
ownership, service and invocation concepts as the main tutorial and introduces
one new member: `catalogedCallback`.

## Start with a tool and a chooser

Create `tutorial-work/plain-agent.ts`:

```ts
function countWords(text: string): number {
  return text.trim().split(/\s+/).filter(Boolean).length
}

function turn(prompt: string): string {
  const [name, ...words] = prompt.trim().split(/\s+/)
  if (name === 'count') return `${countWords(words.join(' '))} words`
  return 'No available tool: ' + name
}

console.log(turn('count review the release'))
```

```sh
node tutorial-work/plain-agent.ts
```

The result is `3 words`. The first word chooses a tool and the remaining
words supply its input. Adding a second tool currently requires changing
`turn` itself.

A plugin-based design needs a directory of tool descriptions and a dispatch
interface for implementations. Suppose we implement those with two unrelated
maps. If unloading a plugin removes the handler but leaves its description,
the chooser sees a tool it can no longer call. If it removes the description
but leaves the handler, the tool remains registered but undiscoverable.

We want the two parts to belong to the same contribution. With Cordis,
`catalogedCallback` pairs an ordinary managed callback with a managed view of
the corresponding metadata. Discovery and dispatch use the same registration
eligibility rules. They are still separate operations: a lifecycle change
between them may make a previously discovered tool unavailable.

## Define the tool protocol

```ts
type ToolCard = { name: string; description: string }
const toolsMember = catalogedCallback<[name: string], string, number, ToolCard>()
const Tools = defineService('note tools', {
  directory: toolsMember.entries,
  invoke: toolsMember.callback,
})
```

The first three type arguments have the same meanings as `callback`: keys,
input and output. The fourth describes the tool's metadata. `catalogedCallback`
produces two member descriptors, `entries` and `callback`. We give them
application-specific names in the service. The runtime snapshots the JSON
metadata when the tool is registered.

## Build one discoverable plugin

Try implementing the word-counter component yourself. It requires `Tools`.
Instead of registering a handler by itself, register `{ value, handle }`,
where `value` is the tool card and `handle` is the function. The result of
`directory()` contains the metadata of eligible registrations; the chooser
uses it before dispatching the chosen name.

Create `tutorial-work/agent.ts`. Here is a complete reference solution:

<!-- notebook: program -->

```ts
import { catalogedCallback, createLifecycleRuntime, defineComponent, defineService } from 'cordis-safe'

function countWords(text: string): number {
  return text.trim().split(/\s+/).filter(Boolean).length
}

type ToolCard = { name: string; description: string }
const toolsMember = catalogedCallback<[name: string], string, number, ToolCard>()
const Tools = defineService('note tools', {
  directory: toolsMember.entries,
  invoke: toolsMember.callback,
})
const ToolHost = defineComponent({ name: 'tool host', exports: [Tools] }, (ctx) => {
  ctx.provide(Tools)
})
const WordCounter = defineComponent({ name: 'word counter', requires: [Tools] }, (ctx) => {
  ctx.use(Tools).invoke('count', {
    value: { name: 'count', description: 'Count the words in a note' },
    handle: countWords,
  })
})

const runtime = createLifecycleRuntime({ roots: [ToolHost, WordCounter] })
const host = runtime.install(ToolHost, undefined)
const counter = runtime.install(WordCounter, undefined)
const tools = runtime.bind(Tools)

async function turn(prompt: string): Promise<string> {
  const [name = '', ...words] = prompt.trim().split(/\s+/)
  const directory = await tools.directory()
  if (directory.kind !== 'value') return 'Tool directory unavailable'
  if (!directory.value.some(({ value }) => value.name === name)) {
    return 'No available tool: ' + name
  }
  const result = await tools.invoke(name, words.join(' '))
  if (result.kind === 'value') return `${result.value} words`
  return 'Tool selection: ' + result.kind
}

try {
  await runtime.settle()
  console.log(await turn('count review the release'))
  await runtime.dispose(counter)
  console.log(await turn('count review the release'))
} finally {
  await runtime.dispose(counter)
  await runtime.dispose(host)
}
```

Predict the second turn. Does the directory still contain the tool? Is the
word-counter's handler still available? Does the tool host still exist?

```sh
node tutorial-work/agent.ts
```

<!-- notebook: expect -->

```text
3 words
No available tool: count
```

Disposing `counter` withdraws the contribution that contains both the tool
card and the handler. The directory is still served by `ToolHost`, but the
removed tool is no longer in it. This is exactly the ownership rule from the
first notebook lesson, now applied to two related views of one contribution.

The chooser here uses only the tool name. A real model would use the
metadata, input schema, prompt and other context to propose a call. It would
still need to handle absent or conflicting tools and invocation failures. A
directory observation is not a reservation of the selected handler.

## Extend the tool system on your own

Add a `characters` tool using another component. It should return a number,
just as `count` does, so it fits the same protocol. Give it its own card and
handler. Install both components and verify that disposing one removes only
its own tool. You should not change the selection logic. You may want to
change the response formatting so it does not label a character count as
words; that is a business-level presentation decision, not a change to the
Cordis protocol.

Next, sketch a more powerful interface. If tools need permission checks, who
owns the policies? If a tool opens a file, should that resource belong to the
tool installation or the invocation? If an agent turn is recorded in a
session history, should unloading the tool erase that history? Use the ideas
from [Compose contributions](composing-notebook-plugins.md), [Own a resource](owning-resources.md),
and [Restrict capabilities](restricting-capabilities.md) to answer before you
look at the full implementation.

## Explore the full Agent Harness

The [Agent Harness](../../examples/agent-harness/README.md) is a separate
worked application. It uses a local deterministic model that recognizes
`read FILE` and `digest FILE`, real workspace files, permissions, managed file
leases, and a SQLite session journal. The additional components have the
same roles you have already learned:

| Feature                    | How to understand it                                          |
| -------------------------- | ------------------------------------------------------------- |
| Tool directory             | Metadata attached to tool contributions                       |
| Tool choice and invocation | Discovery followed by managed dispatch                        |
| Authorization              | Policy reads and an ordered execution layer                   |
| File read                  | An invocation-owned resource                                  |
| Session journal            | Application data that outlives individual tool calls          |
| Tool withdrawal            | Remove the contribution; drain work that was already admitted |

On a Unix-like shell, run the example in an isolated temporary directory:

```sh
agent_scratch=$(mktemp -d)
mkdir "$agent_scratch/workspace"
printf 'release reviewed\n' > "$agent_scratch/workspace/release.txt"

pnpm --filter @cordis-lint/example-agent-harness start \
  --workspace "$agent_scratch/workspace" --database "$agent_scratch/sessions.sqlite" \
  --session review --catalog
pnpm --filter @cordis-lint/example-agent-harness start \
  --workspace "$agent_scratch/workspace" --database "$agent_scratch/sessions.sqlite" \
  --session review read release.txt
pnpm --filter @cordis-lint/example-agent-harness start \
  --workspace "$agent_scratch/workspace" --database "$agent_scratch/sessions.sqlite" \
  --session review --history
```

The catalog contains `digest` and `read`. The read returns a successful result
with output `release reviewed\n`. The last command retrieves the recorded turn
from the same database in a new process. Keeping the database outside the
workspace makes the intended file-access boundary explicit; it is not by
itself operating-system isolation. When finished, you can delete the temporary
directory created for this exercise.

In the source, follow one turn from discovery through permission checking,
invocation, resource release and persistence. Do not try to learn every member
descriptor at once. Start with the tool service and its registrations, then
look at one additional layer at a time.

For an implementation task beyond this tutorial, see [Write middleware](../how-to/write-middleware.md),
[Restrict capabilities](../how-to/restrict-capabilities.md), or [Isolate tenants](../how-to/isolate-tenants.md).
