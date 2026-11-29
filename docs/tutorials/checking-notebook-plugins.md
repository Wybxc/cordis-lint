# Check a plugin before running it

The notebook withdraws its commands when a plugin is removed. It closes the SQLite
connection because the provider told Cordis how to acquire and release it. Now
consider a plugin that calls `process.on` by itself. How would the runtime know
which listener belongs to that plugin or when to remove it?

In this lesson you'll ask Cordis Lint to check the finished notebook and then
point it at a plugin with a deliberate problem. You will need the same built
repository and Node.js version. [First plugin lesson](getting-started.md)

## Check your notebook

Create `tsconfig.tutorial.json` next to `tutorial.ts`. This tells the checker
which TypeScript file to inspect.

```json
{
  "extends": "./tsconfig.base.json",
  "compilerOptions": {
    "lib": ["ES2024"],
    "noEmit": true
  },
  "include": ["tutorial.ts"]
}
```

Run this from the repository root.

```sh
node packages/eslint-plugin-cordis/bin/cordis-lint.mjs check \
  --effects --project tsconfig.tutorial.json
```

The checker reads the code without starting your application. It examines
questions such as whether activation is synchronous, whether it can account
for a registration or resource acquisition, and whether a scope escapes the
callback that owns it. It may leave some of the notebook's resource or handler
behavior unresolved. The runtime still checks permissions and owns the
registrations and releases you gave it through the API.

## Check three small cases

To see what a report looks like on the simplest plugin, check the first lesson's
checkpoint. Its only managed effect is registering `help`.

```sh
node packages/eslint-plugin-cordis/bin/cordis-lint.mjs check \
  --effects --project examples/notebook-tutorial/tsconfig.first.json
```

```text
Cordis direct effect audit admitted for 2 components.
```

Now inspect the source of the deliberately broken plugin.

```ts
import { defineComponent } from 'cordis-safe'

export const Unmanaged = defineComponent({ name: 'unmanaged listener' }, () => {
  process.on('beforeExit', () => console.log('Goodbye'))
})
```

It registers a process-wide listener during activation and gives the component
no way to withdraw it. Check the bundled program. The second command below
explains why the checker complained about that call.

```sh
node packages/eslint-plugin-cordis/bin/cordis-lint.mjs check \
  --effects --project examples/notebook-tutorial/tsconfig.refused.json
node packages/eslint-plugin-cordis/bin/cordis-lint.mjs explain CL6003
```

Look for `CL6003` at `process.on`. This particular check exits with status
`1`. [Unmanaged listener source](../../examples/notebook-tutorial/lint/refused.ts)

The last example registers an `import` command. Unlike the listener, it does its
file read when the command is called. Run the command and check its source.

```sh
node examples/notebook-tutorial/lint/unknown.ts
node packages/eslint-plugin-cordis/bin/cordis-lint.mjs check \
  --effects --project examples/notebook-tutorial/tsconfig.unknown.json
```

The command prints `Notes from a real file` inside the result's `value`. The
source report includes `CL6000` for evidence the checker lacks. This default
check exits successfully. Add `--strict` to require evidence for all reported
obligations and it exits with status `1`. It still reports the open evidence
as Unknown. [File import source](../../examples/notebook-tutorial/lint/unknown.ts)

You can add `--format json` to see the result for each question the checker
asked about the code. The report calls these questions **obligations**.

| Outcome for an obligation | What you learned                                                   |
| ------------------------- | ------------------------------------------------------------------ |
| Verified                  | The checker established this property under its stated conditions. |
| Refused                   | The checker found evidence that this property fails.               |
| Unknown                   | There is an open question to investigate.                          |

Try moving the broken plugin's listener into a driver with an explicit
`release`, using the same acquire-and-release pattern as for SQLite. Then check
it again and compare the reports. The driver still has to remove the same
listener instance it installed. [Manage resources](../how-to/manage-resources.md)

## Build something with the same structure

If you add an `archive` command tomorrow, decide who should supply the archive
service, what the plugin should register during activation, and what belongs
inside the handler. For anything you open, name the component or the call that
should close it. After removing the plugin, check that the command is gone and
any data the application meant to keep is still there.

You can now use a real HTTP request or an agent turn to drive the same kind of
plugin. Use the how-to guides when you need a specific technique and the CLI
reference when you need to look up an option or diagnostic.
[HTTP notebook](building-an-http-app.md) · [Agent tools](building-an-agent.md) · [Documentation index](../README.md) · [CLI reference](../reference/cli.md)
