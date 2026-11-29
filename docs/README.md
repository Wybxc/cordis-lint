# Cordis Lint documentation

Cordis Safe helps a running TypeScript application track what its components
add, which services they depend on, and when their work should end. Cordis Lint
checks lifecycle-related properties in source code and reports the limits of
what it can establish.

## Learn Cordis

The tutorials assume that you know TypeScript and basic promises, but not
Cordis, dependency injection or program verification. No familiarity with the
original Cordis API is required. Start with a small terminal notebook. Each
lesson introduces a new design question, a focused experiment, and an exercise.
The examples share a domain and a small teaching module, but the files you
write are independent: you can resume at any lesson without recreating every
edit from previous lessons.

### Foundations

| Lesson                                                                       | What you will learn                                                    |
| ---------------------------------------------------------------------------- | ---------------------------------------------------------------------- |
| 1. [Why Cordis?](tutorials/why-cordis.md)                                    | Explain the ownership problem in an ordinary plugin system.            |
| 2. [Build your first plugin](tutorials/getting-started.md)                   | Install a component, register a command, and remove its effects.       |
| 3. [Connect components through services](tutorials/connecting-components.md) | Define, provide and consume services; understand waiting dependencies. |
| 4. [Separate setup from execution](tutorials/setup-and-execution.md)         | Decide whether a statement belongs to activation or invocation.        |
| 5. [Compose contributions](tutorials/composing-notebook-plugins.md)          | Choose between handler selection, priority values and multicast.       |

### Lifetimes, authority and verification

| Lesson                                                                         | What you will learn                                                            |
| ------------------------------------------------------------------------------ | ------------------------------------------------------------------------------ |
| 6. [Own a resource](tutorials/owning-resources.md)                             | Pair acquisition with release and distinguish a resource from persistent data. |
| 7. [Prepare a service asynchronously](tutorials/async-startup.md)              | Prepare before publication and cooperate with cancellation.                    |
| 8. [Restart a live service](tutorials/keeping-notes-across-restarts.md)        | Reason about captured generations and the draining of admitted work.           |
| 9. [Restrict what a plugin can do](tutorials/restricting-capabilities.md)      | Declare only the service members and phases a component needs.                 |
| 10. [Check a plugin before running it](tutorials/checking-notebook-plugins.md) | Interpret Verified, Refused and Unknown and repair an unmanaged effect.        |

You can check your first plugin with Cordis Lint as early as lesson 2. The
later analysis lesson explains what that feedback means in detail.

### Apply what you learned

Choose either project after the foundations. Return to the later lifecycle and
capability lessons as you take on the extension exercises.

- [Project A: Build an HTTP notebook](tutorials/building-an-http-app.md) uses a
  route service and a real local HTTP adapter. Extend it with independent
  routes, then study the complete SQLite application.
- [Project B: Build an extensible tool system for an agent](tutorials/building-an-agent.md)
  keeps tool descriptions and implementations in one managed contribution.
  Extend the tool set, then study the complete Agent Harness.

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

Contributors can follow the [architecture](architecture/overview.md),
[project goals](GOAL.md), [research record](research-status.md), and
[verification procedure](../verification/README.md).
[Contributing](../CONTRIBUTING.md)
