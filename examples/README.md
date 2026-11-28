# Examples

Build the packages with `pnpm build`, then run an example with
`pnpm --filter @cordis-lint/example-<name> start`.

| Example                            | Behavior                                                             |
| ---------------------------------- | -------------------------------------------------------------------- |
| [basic](basic)                     | Install a provider and remove one contribution.                      |
| [http-server](http-server)         | Serve managed routes and report conflicts through HTTP.              |
| [plugin-system](plugin-system)     | Dispatch finite payload reactions and dispose one child.             |
| [hot-reload](hot-reload)           | Replace a provider after its consumers drain.                        |
| [async-resources](async-resources) | Cancel and join a host-owned timer before retiring its declared job. |
| [existing-cordis](existing-cordis) | Add an admitted service to a native Cordis context.                  |

The asynchronous report is a host adapter: its cancellation and I/O contracts are covered by
ordinary engineering tests. The model's recovery theorem concerns the declared job contribution.
