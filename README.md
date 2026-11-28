# Cordis Lint

Cordis Lint is a correctness-by-construction framework and static analysis toolchain for Cordis,
grounded in its [mechanized lifecycle semantics](formal/cordis-rocq).

| Package                                                 | Use                                                                                   |
| ------------------------------------------------------- | ------------------------------------------------------------------------------------- |
| [`cordis-safe`](packages/cordis-safe)                   | Construct admitted component plans and run their reversible lifecycles.               |
| [`eslint-plugin-cordis`](packages/eslint-plugin-cordis) | Check declarations in ESLint, through the standalone analyzer, or with `cordis-lint`. |

Cordis plugins can start, stop and reload while other plugins still use their services. Cordis
Lint checks declared dependencies before startup. Its runtime commits a provider generation to
each consumer, records an inverse for every contribution and waits for dependents and children
during teardown.

The [direct-execution architecture](docs/architecture/lifecycle-effects.md) defines the next
application API, invocation ownership and verification obligations. The examples below run
the current Rocq-aligned implementation.

## Quick start

Use Node 22 or later and the pnpm version declared in `package.json`.

```sh
pnpm install --frozen-lockfile
pnpm build
node packages/eslint-plugin-cordis/bin/cordis-lint.mjs check examples/http-server/routes.json --strict
pnpm --filter @cordis-lint/example-http-server start
```

Visit `http://127.0.0.1:4173/health`. Two different route contributions of equal priority
produce HTTP 409. Removing a contributor makes the surviving route available. See the
[HTTP example](examples/http-server) and [other runnable examples](examples).

## Construction API

Use [component functions](docs/guide/component-functions.md) to write domain effects with
ordinary TypeScript functions, branches and loops. `cordis-lint compile` interprets a
supported declaration graph and writes lifecycle IR checked by the same admission code. The [engineering goal](docs/GOAL.md) defines the source
certification boundary.

```ts
import { createComponentAuthoring, createRuntime, defineService } from 'cordis-safe'

const routes = defineService('routes', {
  get: (path: string, title: string) => ({ slot: path, value: { title } }),
})
const { defineComponent, elaboratePlan } = createComponentAuthoring({ routes })
const web = defineComponent({ provides: ['routes'] }, (ctx) => ctx.provide('routes'))
const help = defineComponent({ requires: ['routes'] }, (ctx) => {
  const router = ctx.use('routes')
  router.get('/help', 'Help')
})

const plan = elaboratePlan(
  { config: null, components: { web, help } },
  { trust: 'execute-render-callbacks' },
)
const runtime = createRuntime(plan)
runtime.install('web')
const plugin = runtime.install('help')
runtime.settle()
console.log(runtime.read('routes', '/help'))
runtime.dispose(plugin)
runtime.settle()
```

The example uses the explicit callback trust boundary. For source-checked deployment,
compile an exported plan with the CLI and deploy the admitted IR.
[Runnable deployment](examples/basic/README.md)

The [component guide](docs/guide/components.md) covers optional services and event payloads.
Use [scoped services](docs/guide/scoped-services.md) for private instance keys and public
provider selection with explicit conflicts.
The [migration guide](docs/guide/migration.md) shows how to introduce a managed service into
a native Cordis project.

## Static analysis

The analyzer can run independently, through the ESLint flat config, or from `cordis-lint`.
Each checks the same admission rules as the runtime. Checks on a declaration identify the exact
field and explain a failure or unknown result. The CLI can emit JSON and SARIF.

```sh
node packages/eslint-plugin-cordis/bin/cordis-lint.mjs check --project examples/basic/tsconfig.plan.json --strict --format json
node packages/eslint-plugin-cordis/bin/cordis-lint.mjs explain CL1012
```

For an existing Cordis application, `cordis-lint check --project tsconfig.json --native`
locates supported migration cases such as undeclared startup service reads and process
listeners without recognized fiber cleanup. See the [CLI reference](docs/reference/cli.md)
and the [ESLint package](packages/eslint-plugin-cordis).

## Guarantees

The runtime has an extracted Rocq reference and state-by-state conformance tests. Its
contribution algebra is machine checked. The
[guarantee matrix](docs/guarantees/theorem-mapping.md) lists the theorem assumptions,
engineering checks and remaining proof obligations. Host I/O has its own ownership and
failure contracts. The [dsh report acceptance matrix](docs/guarantees/limitations.md#practical-acceptance-from-the-dsh-report)
links real HTTP and process-listener regressions to the lifecycle failures that motivated them.

## Development

```sh
pnpm build
pnpm lint
pnpm format:check
pnpm typecheck
pnpm test
pnpm test:integration
pnpm test:pack
pnpm benchmark
```

Node tools and applications can build and run without Rocq. To reproduce formal verification,
install Rocq and OCaml, initialize the submodule, and run `pnpm verify`.

```sh
git submodule update --init formal/cordis-rocq
pnpm verify
```

See [architecture](docs/architecture/overview.md), [contributing](CONTRIBUTING.md) and the
[verification entry point](verification).

## Research

`cordis-rocq` contains the lifecycle theorems and reference semantics.
The paper, original formalization, experimental corpora and reproduction procedure live in
the [pinned cordis-research revision](https://github.com/Wybxc/cordis-research/tree/b5c2c7e5e6be1801e9f965b77dceb8ab81613b13).
