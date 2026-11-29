# Contributing

Run the engineering gates from a clean install.

```sh
pnpm install --frozen-lockfile
pnpm build
pnpm lint
pnpm format:check
pnpm typecheck
pnpm test
pnpm test:integration
pnpm test:pack
```

Lifecycle, service and admission changes also need `pnpm verify` after initializing the Rocq
submodule. Add a regression when a change addresses a missed behavior. Document changes to a
public guarantee with its theorem, premises and verification evidence.

Place learning sequences, task recipes, API contracts and design explanations in the
corresponding sections of the documentation. When a tutorial step changes, update its runnable
snapshot and the integration test that checks its observed behavior.
[Documentation index](docs/README.md)

Package versions follow SemVer. Keep both release package manifests at the intended
release versions and add an entry under Unreleased in [the changelog](CHANGELOG.md).
The release workflow builds and smoke-tests the packing artifacts. Registry publishing
requires the repository's configured release environment.
