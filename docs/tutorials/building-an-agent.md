# Build an agent with local tools

The Agent Harness discovers workspace tools, checks permission, calls the
selected tool, and records the result in SQLite. A deterministic local model
recognizes commands such as `read release.txt`. You can follow the entire
turn with a local file. Use Node 24 and the built workspace packages.
[Harness source](../../examples/agent-harness/app.ts)

## Give the agent a workspace

From the repository root, create a file and inspect the tool directory.
Keep the session database outside the tool workspace.

```sh
pnpm build
agent_scratch=$(mktemp -d)
mkdir "$agent_scratch/workspace"
printf 'release reviewed\n' > "$agent_scratch/workspace/release.txt"

pnpm --filter @cordis-lint/example-agent-harness start \
  --workspace "$agent_scratch/workspace" --database "$agent_scratch/sessions.sqlite" \
  --session review --catalog
```

The directory lists one `digest` and one `read` contribution. Each
registration carries the tool's description and handler under the same
owner. The model uses this directory to choose available work.

## Run one turn

```sh
pnpm --filter @cordis-lint/example-agent-harness start \
  --workspace "$agent_scratch/workspace" --database "$agent_scratch/sessions.sqlite" \
  --session review read release.txt
```

```json
{
  "kind": "done",
  "module": "reader-blue",
  "output": "release reviewed\n"
}
```

The turn first reads the tool directory, then passes the choice through
authorization and audit middleware. The winning callback opens the file in
its invocation scope. After it finishes, the driver records the result and
publishes a completion event. Compare `Driver`, `Authorize`, and the
workspace tool component in the harness source. [Turn workflow](../../examples/agent-harness/app.ts)

Ask a new process to read the same session history.

```sh
pnpm --filter @cordis-lint/example-agent-harness start \
  --workspace "$agent_scratch/workspace" --database "$agent_scratch/sessions.sqlite" \
  --session review --history
```

The history contains the `read release.txt` turn and its result. The SQLite
file survives the first process, and the file lease belonged to that turn.

## Separate registration from permission

The CLI mounts tools and grants permission together. Use the harness
directly to see what happens when you do these steps separately.

```sh
CORDIS_TUTORIAL_WORKSPACE="$agent_scratch/workspace" node --input-type=module <<'JS'
import { realpath } from 'node:fs/promises'
import { createManagedHarness } from './examples/agent-harness/app.ts'
import { reader } from './examples/agent-harness/domain.ts'

const agent = await createManagedHarness({
  filesystem: await realpath(process.env.CORDIS_TUTORIAL_WORKSPACE),
  database: ':memory:',
  actions: [],
})
const removeReader = await agent.mount(reader)
try {
  console.log((await agent.run('review', 'read release.txt')).kind)
  const removeRule = await agent.rule('read', { allow: true, byteLimit: 1024 }, 1)
  try {
    console.log((await agent.run('review', 'read release.txt')).kind)
  } finally {
    await removeRule()
  }
} finally {
  await removeReader()
  await agent.close()
}
JS
```

The two results are `denied` and `done`. Tool registration makes the
tool discoverable. Permission is a separate contribution. The tool stays discoverable
after a permission is withdrawn.

## Replace a running tool

Run the managed and native acceptance case. It keeps a Blue file call
open while Green is installed. The admitted call finishes on Blue, and
fresh calls use Green.

```sh
node --test tests/integration/agent-harness.test.mjs
```

To run the CLI with the native Cordis adapter, add `--native` before
`read release.txt`. Both adapters run the same file and session workflow.
[Write middleware](../how-to/write-middleware.md)
· [Restrict capabilities](../how-to/restrict-capabilities.md)
· [Isolate tenants](../how-to/isolate-tenants.md)
