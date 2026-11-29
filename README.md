# Cordis Lint

Cordis Lint is a correctness-by-construction framework and static analysis toolchain for Cordis,
grounded in its [mechanized lifecycle semantics](formal/cordis-rocq).

| Package                                                 | Use                                                                                   |
| ------------------------------------------------------- | ------------------------------------------------------------------------------------- |
| [`cordis-safe`](packages/cordis-safe)                   | Run TypeScript components with owned effects and generation-scoped calls.             |
| [`eslint-plugin-cordis`](packages/eslint-plugin-cordis) | Check declarations in ESLint, through the standalone analyzer, or with `cordis-lint`. |

Cordis plugins can start, stop and reload while other plugins still use their services. Cordis
Lint checks declared dependencies before startup. Its runtime commits a provider generation to
each consumer, records an inverse for every contribution and waits for dependents and children
during teardown.

The [direct-execution architecture](docs/architecture/lifecycle-effects.md) defines component
activation, invocation ownership and the verification obligations for the TypeScript runtime.

## Quick start

Use Node 24 for the HTTP and SQLite application, and the pnpm version declared in `package.json`.
The framework packages support Node 22 or later.

```sh
pnpm install --frozen-lockfile
pnpm build
pnpm --filter @cordis-lint/example-lifecycle-effects start
```

Send `POST /alpha/notes` with `{"text":"hello"}` to `http://127.0.0.1:4174`, then read
`GET /alpha/notes`. The two notebooks use the same component with independent configuration.
The application combines a SQLite database prepared in an async startup scope, native async
request handlers, scoped child services, optional search, and an owned event listener and worker. [Run the application](examples/lifecycle-effects)

The Agent Harness runs real file tools and persists SQLite session history. Its two backends
run the same workflow on Cordis Safe and native Cordis, including tool replacement during an
active session and the completion of work holding the old file lease. Its Realm fixture isolates
two tool catalogs and SQLite sessions on one runtime while sharing a Model generation.
[Run the Agent Harness](examples/agent-harness)

The DSH migration runs the published `dsh-free-search` SQLite cache tool against both
runtimes. It compares the model-visible schema, actual execution results and behavior while
the prompt provider restarts. [Run the DSH comparison](examples/dsh-free-search-cache)

A second migration covers the plugin's settings editor. It verifies authenticated HTTP requests,
persisted configuration edits, explicit route conflicts, and an admitted write that crosses
provider replacement. [Run the DSH settings comparison](examples/dsh-free-search-settings)
The coupled case follows that edit through the live settings event, an updated
`cache_search` publication, and a real SQLite query in the same profile.
[Run the coupled migration](examples/dsh-free-search-settings#one-profile-from-settings-edit-to-tool-invocation)

## Construction API

Define components and service identities in ordinary TypeScript. A component callback runs when
its dependencies are ready. Registering a callback creates an effect owned by that activation.

```ts
import { callback, createLifecycleRuntime, defineComponent, defineService } from 'cordis-safe'

const routes = defineService('routes', {
  get: callback<[path: string], string, string>(),
})
const web = defineComponent({ name: 'web', exports: [routes] }, (ctx) => ctx.provide(routes))
const help = defineComponent(
  { name: 'help', requires: [routes] },
  (ctx, config: { paths: readonly string[] }) => {
    for (const path of config.paths) {
      ctx.use(routes).get(path, async (request) => `Help for ${request}`)
    }
  },
)

const runtime = createLifecycleRuntime({ roots: [web, help] })
runtime.install(web, undefined)
const plugin = runtime.install(help, { paths: ['/help'] })
console.log(await runtime.bind(routes).get('/help', 'the API'))
await runtime.dispose(plugin)
```

[Direct effects guide](docs/guide/direct-effects.md) · [Native Cordis migration](docs/guide/migration.md)

## Static analysis

The analyzer runs independently, as a typed ESLint rule, or through `cordis-lint`. Direct analysis
finds known lifetime and effect violations in TypeScript activation and business callbacks. It emits
source locations and per-obligation evidence. Strict mode treats incomplete coverage as a failed check.

```sh
node packages/eslint-plugin-cordis/bin/cordis-lint.mjs check --effects --project examples/lifecycle-effects/tsconfig.json --format json
node packages/eslint-plugin-cordis/bin/cordis-lint.mjs explain CL6002
```

For an existing Cordis application, `cordis-lint check --project tsconfig.json --native`
locates supported migration cases such as undeclared startup service reads and process
listeners without recognized fiber cleanup. See the [CLI reference](docs/reference/cli.md)
and the [ESLint package](packages/eslint-plugin-cordis).

## Guarantees

The reference calculi have machine-checked results and state-by-state conformance tests.
The direct execution runtime has engineering tests for typed admission, ownership, pinned
calls, cleanup, and generation changes. The [guarantee matrix](docs/guarantees/theorem-mapping.md)
records the evidence and outstanding refinement obligations. Host I/O has its own ownership and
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
pnpm benchmark:effects
pnpm benchmark:analyzer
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
The [research record](docs/research-status.md) tracks the hypothesis, experiments and open proof obligations.
The paper, original formalization, experimental corpora and reproduction procedure live in
the [pinned cordis-research revision](https://github.com/Wybxc/cordis-research/tree/b5c2c7e5e6be1801e9f965b77dceb8ab81613b13).
