# Basic Cordis plans

Run the small catalog plan with `pnpm --filter @cordis-lint/example-basic start`.

## Compile and serve a TypeScript component

`certified.ts` uses an ordinary typed helper and a `for...of` loop to register pages through a
service capability. Its immutable configuration supplies the pages. The optional search service
selects a richer startup program when present.

From the repository root, build the packages, compile the selected plan export, and pass the
emitted JSON to the HTTP host.

```sh
pnpm build
site_plan="$(mktemp -d)/site.plan.json"
node packages/eslint-plugin-cordis/bin/cordis-lint.mjs compile \
  --project examples/basic/tsconfig.certified.json \
  --entry examples/basic/certified.ts --export sitePlan --output "$site_plan"
node examples/basic/serve-certified.mjs "$site_plan"
```

The server binds to `127.0.0.1:4173`. `/ready` and `/help` serve the two configured pages.
`/search` returns the local lookup response. The integration test also installs the search
provider, checks the new route response, and verifies route removal on teardown.

The compiler interprets the selected export's supported source and emits an admitted declaration.
The host loads that declaration as data and constructs its runtime with `definePlan`.

## Compile deployment settings into a scoped plan

`certified-scoped.ts` declares two providers for the same public route service. Each
provider has a private memo service that its child uses. The client contributes its
readiness route to the selected public provider. The declaration reads deployment
settings through the typed `configurationInput` placeholder, which the compiler fills
from the JSON file.

```sh
site_plan="$(mktemp -d)/production.plan.json"
node packages/eslint-plugin-cordis/bin/cordis-lint.mjs compile \
  --project examples/basic/tsconfig.certified-scoped.json \
  --entry examples/basic/certified-scoped.ts --export sitePlan \
  --config examples/basic/settings.production.json --output "$site_plan" --format json
node examples/basic/serve-certified.mjs "$site_plan"
```

`/deployment` serves the primary provider's production page and `/ready` serves the
configured readiness message. Use `settings.staging.json` while compiling a staging
artifact to get that deployment's responses. The host admits the emitted JSON with
`defineScopedPlan` and runs it without reading deployment settings or authoring
source. Each compilation report includes the hash of the settings file used.

The integration test starts both deployments, activates a standby provider at the same
priority to observe HTTP 409, and removes the primary to verify the existing client
rebinds to the standby. It also checks that the two private memo services have separate
owners and verifies that invalid settings preserve the last compiled artifact.

The plan also admits a `monitor` root. It starts `client` as a startup child and its
`refresh` reaction can start another client. Both children inherit the monitor's
committed route provider. If a provider change makes that selection stale, pending
children wait for the monitor to reload. The integration test observes the old
contribution draining and the new startup child's readiness route on the standby.
