# Cordis Lint

Cordis Safe lets you add and remove TypeScript plugins while an application is running.
If a plugin registers a command, removing the plugin removes its command. If a command
is already using a database connection, the connection stays open until the command
finishes. Cordis Lint checks the source for lifecycle problems the runtime cannot see
on its own.

## Start here

Build a terminal notebook through independent lessons. Start with an ordinary
command table, then install and remove a plugin, add storage, and restart a service
while a command is using it.
[Why Cordis?](docs/tutorials/why-cordis.md) · [Build your first plugin](docs/tutorials/getting-started.md)

From an existing checkout, you can also run the first completed checkpoint. Use Node 24
for the tutorials and the pnpm version in `package.json`.

```sh
pnpm install --frozen-lockfile
pnpm build
node examples/notebook-tutorial/01-first-plugin.ts
```

The plugin prints `Available commands: help` as the result of the command.

## Documentation

| Start here if you want to                                    | Open                                          |
| ------------------------------------------------------------ | --------------------------------------------- |
| Build an application in a guided sequence                    | [Tutorials](docs/README.md#learn-cordis)      |
| Solve a specific problem in an existing app                  | [How-to guides](docs/README.md#how-to-guides) |
| Look up an API, command, or diagnostic                       | [Reference](docs/README.md#reference)         |
| Understand ownership, generations, or the guarantee boundary | [Explanation](docs/README.md#explanation)     |

## Examples

- The [HTTP and SQLite application](docs/tutorials/building-an-http-app.md) serves notebooks with separate configurations, private services, and an async database startup.
- The [Agent Harness](docs/tutorials/building-an-agent.md) runs real file tools, stores SQLite sessions, and compares managed retirement with a native Cordis adapter.
- The [DSH migrations](examples/dsh-free-search-settings) exercise authenticated settings changes, route competition, and real tool publications. The [coupled example](examples/dsh-free-search-settings#one-profile-from-settings-edit-to-tool-invocation) follows an edit through the settings event to a new tool version in the same profile. The [cache tool comparison](examples/dsh-free-search-cache) includes a matching workload benchmark. The [Whale widget comparison](examples/dsh-whale-widget) holds a real HTTP request through replacement of its route owner.

## Development and verification

The project has a plugin runtime and a source checker with ESLint rules and the
`cordis-lint` command. Both packages support Node 22 or later.
[cordis-safe](packages/cordis-safe) · [eslint-plugin-cordis](packages/eslint-plugin-cordis)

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

The project uses the mechanized Cordis lifecycle semantics in its pinned Rocq submodule.
[Rocq reference](formal/cordis-rocq)

The [guarantee matrix](docs/guarantees/theorem-mapping.md) tracks theorems, checked traces,
runtime tests, and their applicability. The [research record](docs/research-status.md) describes
the migration experiments, remaining proof obligations, and the upstream work.
The paper and original artifacts live at the [pinned research revision](https://github.com/Wybxc/cordis-research/tree/b5c2c7e5e6be1801e9f965b77dceb8ab81613b13).
