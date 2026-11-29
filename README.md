# Cordis Lint

Cordis Lint helps you build TypeScript applications with plugins that can be installed, reloaded,
and retired at runtime. Cordis Safe tracks what each plugin owns, which service generations a
call uses, and when cleanup can begin. The toolchain is grounded in mechanized Cordis lifecycle
semantics. [Rocq reference](formal/cordis-rocq)

| Package                                                 | Use                                                                                        |
| ------------------------------------------------------- | ------------------------------------------------------------------------------------------ |
| [`cordis-safe`](packages/cordis-safe)                   | Build and run components with owned registrations, resources, and scoped calls.            |
| [`eslint-plugin-cordis`](packages/eslint-plugin-cordis) | Check TypeScript source through ESLint, the standalone analyzer, or the `cordis-lint` CLI. |

## Quick start

From a checkout of this repository, use Node 24 and the pnpm version in `package.json`.
The packages support Node 22 or later.

```sh
pnpm install --frozen-lockfile
pnpm build
node examples/notebook-tutorial/01-first-plugin.ts
```

The plugin registers and runs a help command.

```json
{ "kind": "value", "value": "Available commands: help" }
```

Continue from this program to add an uninstallable feature, share a notes service across
plugins, and replace a live SQLite provider. [Build a plugin-based notebook](docs/tutorials/getting-started.md)

## Documentation

| Start here if you want to                                    | Open                                          |
| ------------------------------------------------------------ | --------------------------------------------- |
| Build an application in a guided sequence                    | [Tutorials](docs/README.md#tutorials)         |
| Solve a specific problem in an existing app                  | [How-to guides](docs/README.md#how-to-guides) |
| Look up an API, command, or diagnostic                       | [Reference](docs/README.md#reference)         |
| Understand ownership, generations, or the guarantee boundary | [Explanation](docs/README.md#explanation)     |

## Examples

- The [HTTP and SQLite application](docs/tutorials/building-an-http-app.md) serves notebooks with separate configurations, private services, and an async database startup.
- The [Agent Harness](docs/tutorials/building-an-agent.md) runs real file tools, stores SQLite sessions, and compares managed retirement with a native Cordis adapter.
- The [DSH migrations](examples/dsh-free-search-settings) exercise authenticated settings changes, route competition, and real tool publications. The [coupled example](examples/dsh-free-search-settings#one-profile-from-settings-edit-to-tool-invocation) follows an edit through the settings event to a new tool version in the same profile. The [cache tool comparison](examples/dsh-free-search-cache) includes a matching workload benchmark.

## Development and verification

```sh
pnpm build
pnpm lint
pnpm format:check
pnpm typecheck
pnpm test
pnpm test:integration
pnpm test:pack
```

Rocq verification uses the pinned submodule and also needs Rocq and OCaml.

```sh
git submodule update --init formal/cordis-rocq
pnpm verify
```

[Contributing](CONTRIBUTING.md) · [Benchmarks](benchmarks/README.md) · [Verification procedure](verification/README.md)

## Research

The [guarantee matrix](docs/guarantees/theorem-mapping.md) tracks theorems, checked traces,
runtime tests, and their applicability. The [research record](docs/research-status.md) describes
the migration experiments, remaining proof obligations, and the upstream work.
The paper and original artifacts live at the [pinned research revision](https://github.com/Wybxc/cordis-research/tree/b5c2c7e5e6be1801e9f965b77dceb8ab81613b13).
