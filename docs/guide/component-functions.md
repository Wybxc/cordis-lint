# Write component functions

A component function describes its lifecycle effects using TypeScript. Service capability
methods take domain arguments and record contributions. Configuration and the presence of
declared optional dependencies can change the recorded effects.

```ts
import { createComponentAuthoring, createRuntime, defineRenderService } from 'cordis-safe'

const menu = defineRenderService('menu', {
  register: (label: string, href: string) => ({ slot: label, value: href }),
})
const search = defineRenderService('search', {})
const { defineComponent, elaboratePlan } = createComponentAuthoring({ menu, search })

const host = defineComponent({ provides: ['menu'] }, (ctx) => ctx.provide('menu'))

function registerLinks(
  menu: { register(label: string, href: string): void },
  pages: readonly string[],
) {
  for (const page of pages) {
    menu.register(page, `/docs/${page}`)
  }
}

const documentation = defineComponent(
  { requires: ['menu'], optional: ['search'] },
  (ctx, config: { pages: readonly string[] }) => {
    const links = ctx.use('menu')
    registerLinks(links, config.pages)
    if (ctx.optional('search')) {
      links.register('Search', '/search')
    }
  },
)

const plan = elaboratePlan(
  { config: { pages: ['intro', 'reference'] }, components: { host, documentation } },
  { trust: 'execute-render-callbacks' },
)
const runtime = createRuntime(plan)
runtime.install('host')
const plugin = runtime.install('documentation')
runtime.settle()
console.log(runtime.read('menu', 'intro'))
runtime.dispose(plugin)
runtime.settle()
```

> A dependency with no domain operations can still act as a presence signal.

The service token binds a declared key to typed method mappers. Each mapper returns a
contribution descriptor. The authoring instance exposes those methods through `ctx.use`
for required and provided keys and `ctx.optional` for the keys listed as optional.
`ctx.provide` initializes a declared provision. `ctx.spawn` records a child,
`ctx.fail` records a startup failure, and `ctx.acquire` records an owned resource operation.
Use the compatible runtime for the admitted profile.

## Compile a component declaration graph

Export the admitted plan expression from a TypeScript source and pass its name to
`cordis-lint compile`. The compiler interprets its supported declarations, service mappers
and render functions using fixed capability operations. It reads TypeScript source
through the project configuration. The selector is the entry file and named export.

```sh
cordis-lint compile --project examples/basic/tsconfig.certified.json \
  --entry examples/basic/certified.ts --export sitePlan --output /tmp/site-plan.json
```

The output file contains lifecycle IR accepted by the shared model. Pass the parsed file
to `definePlan` and give the admitted plan to the runtime. The JSON report records the
interpreter version, source fingerprint and IR digest for this compilation. Moving to
a different configuration or source requires a new compilation.

The supported declaration graph uses immutable module bindings. Component functions and
helpers can create and mutate local arrays or records, use conditions and finite
iteration, and call supported higher-order array operations. Render calls and service
mappers cannot write to previously captured state. Computation outside this model or
beyond its limits produces CL5101 and leaves the output destination untouched.
Ordinary module statements outside the declaration graph are outside the compilation
scope. The compiler checks the generated IR independently of host drivers.

[Standalone HTTP example](../../examples/basic/README.md)

## Supply deployment configuration

Use `configurationInput<Settings>()` in the selected declaration graph and supply
`--config settings.json`. The compiler validates the finite JSON against the supported
structural TypeScript shape at the call site. Supported shapes include interfaces,
unions, readonly arrays, tuples with optional elements and string-indexed records.
Missing values and field mismatches report source locations and configuration paths. The result records a SHA-256 of the
exact input bytes. A later change to the settings file requires recompilation.

The deployed program loads the emitted IR. Hosts can also construct plans with trusted
callbacks by passing configuration directly to `elaboratePlan`.

The compiler supports core plans and [scoped plans](scoped-services.md). Its report gives
the mode and the scoped theorem prerequisites. The emitted data goes through
`definePlan` or `defineScopedPlan` for the respective mode.

## Trusted callbacks and static analysis

Elaboration runs synchronous application callbacks at the explicit trusted boundary.
It copies and freezes configuration, enumerates optional presence projections and checks the
resulting IR. Changing the configuration requires admitting a new plan. Loading, teardown
and reloading interpret the admitted IR. A recorder and its capabilities close when
their callback completes.

The instruction and projection limits constrain recorded output. Application-owned callbacks
and service mappers must terminate and avoid ambient effects. The linter rejects recognized
direct process operations and global writes inside component renders. A source check of an
arbitrary callback preserves an unknown elaboration verdict. To obtain an interpreted plan,
use the explicit compile command on a supported declaration graph.

The same API has executable tests with HTTP routes, late optional services and an owned
file handle acquired only during lifecycle execution.
[Construction integration](../../tests/integration/constructed-effects.test.mjs) · [Engineering goal](../GOAL.md)
