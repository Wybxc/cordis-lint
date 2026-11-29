# Cordis Lint documentation

Cordis Safe runs TypeScript plugins that can be installed, replaced and retired while their
application is running. Cordis Lint checks lifecycle and ownership obligations in the source.

## Tutorials

Follow one of these guides with a terminal open.

- [Build a plugin-based notebook](tutorials/getting-started.md) starts with a single command and adds persistence, independent plugins, restart behavior and analysis.
- [Build an HTTP application](tutorials/building-an-http-app.md) follows a request through a published route and a SQLite provider.
- [Build an Agent Harness](tutorials/building-an-agent.md) follows a tool through discovery, execution and replacement.

## How-to guides

Use these when you have a concrete change to make.

| Goal                                                  | Guide                                                               |
| ----------------------------------------------------- | ------------------------------------------------------------------- |
| Own a connection, file, or request resource           | [Manage resources](how-to/manage-resources.md)                      |
| Replace a live provider and drain existing work       | [Handle hot reload](how-to/handle-hot-reload.md)                    |
| Add an ordered layer to request dispatch              | [Write middleware](how-to/write-middleware.md)                      |
| Organize children and private services                | [Organize components](how-to/organize-components.md)                |
| Limit a plugin to selected service members            | [Restrict capabilities](how-to/restrict-capabilities.md)            |
| Keep tenants separate while sharing selected services | [Isolate tenants](how-to/isolate-tenants.md)                        |
| Rebuild an owned artifact when managed inputs change  | [Derive a service](how-to/derive-a-service.md)                      |
| Read immutable configuration during startup           | [Read a stable input during startup](how-to/read-startup-inputs.md) |
| Run the analyzer locally or in CI                     | [Configure Cordis Lint](how-to/configure-lint.md)                   |
| Move part of an existing Cordis application           | [Migrate from Cordis](how-to/migrate-from-cordis.md)                |

## Reference

- [Components](reference/components.md) for declarations, configuration and children
- [Service protocols](reference/service-protocols.md) for member descriptors, facades and key semantics
- [Scopes](reference/scopes.md) for activation, startup, invocation and derived work
- [Runtime](reference/runtime.md) for installation, inspection, binding and lifecycle operations
- [Realms](reference/realms.md) for placement, imports and isolation
- [CLI](reference/cli.md) for commands, reports and diagnostics
- [API index](reference/api.md) for exports, recorded plans and compatibility profiles

## Explanation

- [Lifecycle and ownership](explanation/lifecycle-and-ownership.md)
- [Declarative components](explanation/declarative-components.md)
- [Contribution algebras](explanation/contribution-algebras.md)
- [Generation pinning](explanation/generation-pinning.md)
- [Static analysis](explanation/static-analysis.md)
- [Formal guarantees](explanation/formal-guarantees.md)

Contributors can follow the [architecture](architecture/overview.md), [project goals](GOAL.md),
[research record](research-status.md), and [verification procedure](../verification/README.md).
[Contributing](../CONTRIBUTING.md)
