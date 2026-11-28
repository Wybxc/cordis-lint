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
