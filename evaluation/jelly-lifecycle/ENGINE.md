# Build the pinned Jelly engine

The optional Cordis experiment loads Jelly's compiled frontend, solver and native token model directly. It uses Jelly source revision `62e60eb4fd5b991c5bf4cfc992f018984f560ea4`. The npm release with version `0.13.0` comes from a different revision. The Cordis analyzer's normal install and analysis do not require Jelly. [Pinned Jelly source](https://github.com/cs-au-dk/jelly/tree/62e60eb4fd5b991c5bf4cfc992f018984f560ea4)

Fetch Jelly source and warm the npm cache once while connected. The original lock supplies all dependency versions and integrities.

```sh
git clone https://github.com/cs-au-dk/jelly.git /tmp/cordis-jelly
git -C /tmp/cordis-jelly checkout --detach 62e60eb4fd5b991c5bf4cfc992f018984f560ea4
(cd /tmp/cordis-jelly && npm ci --ignore-scripts --no-audit --no-fund)
```

Once the source and cache are available, build and run the engine without network access. Use the supplied lock and Node 22 or later.

```sh
(cd /tmp/cordis-jelly && npm ci --offline --ignore-scripts --no-audit --no-fund && npm run build)
pnpm build
CORDIS_JELLY_ROOT=/tmp/cordis-jelly node --test evaluation/jelly-lifecycle/engine.test.mjs
```

The adapter checks the upstream lock and the compiled JavaScript fingerprint before loading Jelly. It isolates each analysis in a Node child process with no approximate interpretation. The parent applies an execution deadline, and V8 applies the configured old-space limit inside the child. It matches exact UTF-16 source spans and records their SHA-256. It returns native call candidates and a separate augmented view. The augmented view uses supplied framework entry constraints and Jelly's solver to propagate ordinary arguments and discover scoped callbacks. The model leaves dispatch, resource and local-scope result wrappers opaque. Caller-provided seeds are inputs to candidate discovery and require independent source and framework validation before certification.

For multicast, the low-level worker accepts a source route as a candidate seed. A source hash ties each location to the analyzed bytes. The project inspector authenticates the scope methods, service declarations, and registration sites through the TypeScript compiler before supplying the route. The multicast solver queries and adds candidate deliveries from the dispatch to those handlers. A handler reference at registration is a passive operand, and the report counts it separately from delivery. The independent audit requires the authenticated route and its role-specific solver evidence. Application admission and the audience remain runtime premises.

For a named TypeScript project, pass its configuration explicitly. The worker uses that config for the project roots declared inside the analysis base. Other dependencies retain Jelly's nearest-config lookup. This allows the actual workspace ProviderScope fixture to resolve `cordis-safe` through the installed workspace symlink.

The pinned build was reproduced with a fresh source archive using the existing npm cache. Its 89 compiled JavaScript files produce SHA-256 `8543699d8b9f121c7248e0f39d45f692da9e3bae96eba9a2aff9b2c38cbe14f0`. The upstream lock has SHA-256 `838af135ad811d64e4c12cbe3753e1227d97eb21ba38e827333c07d25d41c441`.

A process that reaches its deadline or exits before publishing a complete
result has no usable candidate evidence. The project layer retains the
independently checked source obligations and marks the Jelly audit incomplete.
Explicit opaque package boundaries use Jelly's own package filter. That mode
can return a useful exploratory graph while the strict coverage result stays
Unknown. [Jelly CLI limits](../../docs/reference/cli.md#bound-jelly-execution)
