# Examples

Build the packages with `pnpm build`, then run an example with
`pnpm --filter @cordis-lint/example-<name> start`.

| Example                            | Behavior                                                                                 |
| ---------------------------------- | ---------------------------------------------------------------------------------------- |
| [basic](basic)                     | Install a provider or compile a TypeScript plan and serve its HTTP routes.               |
| [http-server](http-server)         | Serve managed routes and report conflicts through HTTP.                                  |
| [plugin-system](plugin-system)     | Dispatch finite payload reactions or run a scoped provider handover with `start:scoped`. |
| [hot-reload](hot-reload)           | Replace a provider after its consumers drain.                                            |
| [async-resources](async-resources) | Cancel and join a host-owned timer before retiring its declared job.                     |
| [existing-cordis](existing-cordis) | Add an admitted service to a native Cordis context.                                      |

The [async resource example](async-resources) uses `createResourceRuntime` to abort and
join a timer on unload. It prints the held, released, and leaked tokens. The runtime
accounts for the outcome reported by the host release function.

The [DSH Windows MCP comparison](dsh-windows-mcp) runs the published updater
and a managed installation loop against the same local subprocess. It
compares cancellation of a pending mirror probe and a running attempt.
