# Cordis Lint documentation

Cordis Safe helps a running TypeScript application keep track of what its plugins add
and when that work should end. Cordis Lint checks whether the source respects those
boundaries.

## Tutorials

If you're new to Cordis, start with a blank file and build a terminal notebook.
The lessons use the same application, so you can keep editing the file as you learn.

- [Build your first plugin](tutorials/getting-started.md) gives the notebook a command, removes that command, and connects two plugins through shared storage.
- [Keep notes across a restart](tutorials/keeping-notes-across-restarts.md) replaces in-memory storage with SQLite and holds a command open while the connection is replaced.
- [Let plugins extend the same application](tutorials/composing-notebook-plugins.md) makes two plugins compete for a command, adds a removable policy, and sends a note event to independently installed listeners.
- [Check a plugin before running it](tutorials/checking-notebook-plugins.md) makes an unmanaged listener visible in an analysis report.

You can then take the same ideas into another application.

- [Build an HTTP notebook](tutorials/building-an-http-app.md) serves a first route, then connects it to shared storage.
- [Build an agent with local tools](tutorials/building-an-agent.md) lets a plugin supply the description and implementation of a tool.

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
[research record](research-status.md), [static analysis study](research/linter-status.md),
and [verification procedure](../verification/README.md).
[Contributing](../CONTRIBUTING.md)
