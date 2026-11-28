# Write component functions

A component function describes its lifecycle effects using TypeScript. Service capability
methods take domain arguments and record contributions. Configuration and the presence of
declared optional dependencies can change the recorded effects.

```ts
import { createComponentAuthoring, createRuntime, defineService } from 'cordis-safe'

const menu = defineService('menu', {
  register: (label: string, href: string) => ({ slot: label, value: href }),
})
const search = defineService('search', {})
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

## Trust and static analysis

Elaboration runs synchronous application callbacks at the explicit trusted boundary.
It copies and freezes configuration, enumerates optional presence projections and checks the
resulting IR. Changing the configuration requires admitting a new plan. Loading, teardown
and reloading interpret the admitted IR. A recorder and its capabilities close when
their callback completes.

The instruction and projection limits constrain recorded output. Application-owned callbacks
and service mappers must terminate and avoid ambient effects. The linter rejects recognized
direct process operations and global writes inside component renders. Other render functions
receive an unknown elaboration verdict unless independent evidence establishes their semantics.
Strict source checking requires that evidence even when the generated plan passes runtime
admission.

The same API has executable tests with HTTP routes, late optional services and an owned
file handle acquired only during lifecycle execution.
[Construction integration](../../tests/integration/constructed-effects.test.mjs) · [Engineering goal](../GOAL.md)
