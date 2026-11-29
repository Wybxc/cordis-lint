# Check a plugin before running it

Cordis Safe manages the effects that components declare through its runtime
interfaces. It cannot automatically recognize every side effect of arbitrary
TypeScript. Consider an activation function that registers a global process
listener. If it does that outside a managed interface, where is the ownership
information?

Cordis Lint checks lifecycle-related properties without starting your program.
This lesson teaches you to read the analysis as evidence about particular
obligations, repair a known lifecycle mistake, and distinguish an actual
refusal from an open question.

## First predict the bug

Here is the source of the deliberately broken checkpoint:

```ts
import { defineComponent } from 'cordis-safe'

export const Unmanaged = defineComponent({ name: 'unmanaged listener' }, () => {
  process.on('beforeExit', () => console.log('Goodbye'))
})
```

`process.on` installs a listener in Node's process-wide event emitter. The
component does not pass the listener to Cordis or provide a corresponding
cleanup. If this component is removed, the runtime has no managed release for
that listener. Repeated activations can leave multiple listeners behind.

This is the same ownership problem as a command registration in an ordinary
map, not a problem with the message `Goodbye` or the Node API itself.

## Compare a managed and an unmanaged registration

From the repository root, check the first-plugin checkpoint, whose registration
is managed through `ctx.use(Commands).run`:

```sh
node packages/eslint-plugin-cordis/bin/cordis-lint.mjs check \
  --effects --project examples/notebook-tutorial/tsconfig.first.json
```

```text
Cordis direct effect audit admitted for 2 components.
```

Now check the unmanaged listener and ask the CLI to explain its diagnostic:

```sh
node packages/eslint-plugin-cordis/bin/cordis-lint.mjs check \
  --effects --project examples/notebook-tutorial/tsconfig.refused.json
node packages/eslint-plugin-cordis/bin/cordis-lint.mjs explain CL6003
```

Find `CL6003` at the `process.on` call. The check exits with status 1. The
[refused checkpoint](../../examples/notebook-tutorial/lint/refused.ts) gives the
checker concrete evidence of an unmanaged activation effect.

The CLI checks a TypeScript project rather than executing the file. The
`--project` argument names its `tsconfig`, and `--effects` selects the
lifecycle-effect audit. The diagnostic code is a stable way to look up the
reason for a finding; it is not a description of every possible bug in the
component.

## Repair the ownership mistake

In [Own a resource](owning-resources.md), you paired opening a resource with
closing it. Apply the same pattern to registering a process listener and
removing that exact listener. Create `tutorial-work/managed-listener.ts`:

<!-- notebook: program -->

```ts
import { createLifecycleRuntime, defineComponent } from 'cordis-safe'

const Managed = defineComponent({ name: 'managed listener' }, (ctx) => {
  ctx.acquire({
    acquire() {
      const listener = () => console.log('Goodbye')
      process.on('beforeExit', listener)
      return listener
    },
    release(listener) {
      process.off('beforeExit', listener)
    },
  })
})

const baseline = process.listenerCount('beforeExit')
const runtime = createLifecycleRuntime({ roots: [Managed] })
const owner = runtime.install(Managed, undefined)
try {
  await runtime.settle()
  console.log('Additional listeners', process.listenerCount('beforeExit') - baseline)
} finally {
  await runtime.dispose(owner)
}
console.log('After disposal', process.listenerCount('beforeExit') - baseline)
```

Run the repaired example:

```sh
node tutorial-work/managed-listener.ts
```

<!-- notebook: expect -->

```text
Additional listeners 1
After disposal 0
```

The listener is now a lease. It has an acquisition and an explicit release
owned by the component's generation. Passing a newly constructed function to
`process.off` would be incorrect because the emitter requires the same
listener identity.

To check your own source, create `tutorial-work/tsconfig.json`:

```json
{
  "extends": "../tsconfig.base.json",
  "compilerOptions": { "lib": ["ES2024"], "noEmit": true },
  "include": ["managed-listener.ts"]
}
```

```sh
node packages/eslint-plugin-cordis/bin/cordis-lint.mjs check \
  --effects --project tutorial-work/tsconfig.json --format json
```

Read the report for the driver and component. The runtime experiment checks
one observed acquisition and disposal; it is not a proof that every driver
execution is correct. In particular, a custom driver's external behavior may
remain Unknown to the checker. Do not treat merely wrapping arbitrary I/O in
`acquire` as establishing all of its properties.

## Understand Unknown

The third checkpoint registers an `import` command that reads a real file
when a command is invoked. The command can work even if the analysis cannot
establish every effect-related obligation.

```sh
node examples/notebook-tutorial/lint/unknown.ts
node packages/eslint-plugin-cordis/bin/cordis-lint.mjs check \
  --effects --project examples/notebook-tutorial/tsconfig.unknown.json
```

The program prints a successful result containing `Notes from a real file`.
The audit contains `CL6000`, indicating missing evidence. The default check
exits successfully. Repeat with `--strict`:

```sh
node packages/eslint-plugin-cordis/bin/cordis-lint.mjs check \
  --effects --project examples/notebook-tutorial/tsconfig.unknown.json --strict
```

The strict check exits with status 1, but its open evidence remains Unknown.
The command's actual behavior has not changed. You changed the acceptance
policy for the analysis report, not what the analyzer knows.

Use `--format json` to inspect coverage and individual results. An
**obligation** is a particular property that the checker is trying to
establish, not a verdict about the whole application.

| Obligation outcome | Meaning                                                           | Appropriate response                                                                    |
| ------------------ | ----------------------------------------------------------------- | --------------------------------------------------------------------------------------- |
| Verified           | The stated property is established under the report's conditions. | Check that the conditions and property are the ones you need.                           |
| Refused            | The checker has evidence against the stated property.             | Inspect the diagnostic and correct the violation or relevant specification.             |
| Unknown            | The evidence is insufficient to establish or refute the property. | Investigate the boundary, provide evidence, or accept the open obligation deliberately. |

Keep the obligation's result, the overall report verdict, and the process
exit code separate. A successful default audit can include Unknown
obligations. A strict failure due to Unknown is not a proof of a bug.
Conversely, a Verified lifecycle obligation is not a proof of all application
logic, security, or external driver behavior.

## Practice debugging with the checker

Add a second `process.on` registration to the managed component outside the
driver. Predict which registration should disappear and which should remain
when the component is disposed. Check the modified source without running it,
then move or remove the unmanaged registration. Compare the two reports and
explain the effect's owner in each version. Restore the original working file
before using it again.

You now have a basic workflow: decide what should be owned, express it through
the runtime's managed interfaces, test the intended lifetime, and inspect the
static evidence. For continuous checking, see [Configure Cordis Lint](../how-to/configure-lint.md).
For diagnostics and report options, see the [CLI reference](../reference/cli.md).

[Next: Build an HTTP notebook](building-an-http-app.md)
· [Alternative project: Build a tool system for an agent](building-an-agent.md)
