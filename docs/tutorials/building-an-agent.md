# Build an agent with local tools

In the [notebook tutorial](getting-started.md), the caller chose a command.
An agent makes that choice as part of a turn. Start with one tool that counts
the words in a note. Use Node 24 and the workspace packages you built for the
notebook.

## Run a turn with one tool

Create `agent-tutorial.ts` in the repository root.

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
node agent-tutorial.ts
```

It prints `3 words`. The first word chooses the tool. The remaining words
carry the note text to the tool. This is a small local decision rule that you
can trace through one turn.

## Let a plugin supply the tool

The fixed choice works with one tool. To let plugins extend the application,
give the turn a directory to check before it calls a handler.

Replace `agent-tutorial.ts` with this program. It keeps the same decision
rule and word counter.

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
await runtime.settle()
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

console.log(await turn('count review the release'))
await runtime.dispose(counter)
await runtime.dispose(host)
```

Run `node agent-tutorial.ts` again. You still get `3 words`. In the
notebook, a plugin owned a callback registration. Here, its one
`catalogedCallback` registration carries the tool card and handler
together. The turn discovers the card with `directory()`, chooses by name,
and sends the note to `invoke()`.

## Withdraw the tool between turns

Add this line immediately after `await runtime.dispose(counter)`, while
the tool host is still running.

```ts
console.log(await turn('count review the release'))
```

Run `node agent-tutorial.ts`.

```text
3 words
No available tool: count
```

The second turn reads the directory again. Disposal withdrew both the
tool card and its handler, so the decision rule has no available
`count` tool. The host still serves the directory.

## Follow a turn through the Agent Harness

The full harness uses the same discover, choose, and invoke sequence. It
adds tool permissions, opens a real workspace file for each accepted read,
and records results in SQLite. Run it from the repository root.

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

The catalog shows `digest` and `read`. The read returns
`{"kind":"done","module":"reader-blue","output":"release reviewed\n"}`.
A new process then reads the recorded turn from the same SQLite file.
The database lives outside the workspace so the tools work against the
intended files. [Agent Harness](../../examples/agent-harness/README.md)

[Write middleware](../how-to/write-middleware.md)
· [Restrict capabilities](../how-to/restrict-capabilities.md)
· [Isolate tenants](../how-to/isolate-tenants.md)
