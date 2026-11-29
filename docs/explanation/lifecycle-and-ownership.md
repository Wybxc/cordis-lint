# Lifecycle and ownership

A plugin's source file describes a feature. Each installation gives that feature a distinct owner. When two installations register the same command, the runtime can withdraw either registration without touching the other.

| Identity            | What it answers                                                           |
| ------------------- | ------------------------------------------------------------------------- |
| Component reference | Which definition can the host install or a parent spawn?                  |
| Instance            | Which installation does this handle identify?                             |
| Generation          | Which activation and dependency view owns the current effects?            |
| Contribution token  | Which exact registration or value must be withdrawn?                      |
| Invocation          | Which accepted work still holds those generations or temporary resources? |

An instance can wait for dependencies, activate, prepare startup resources, publish its services, and retire. A restart keeps the instance handle and creates a new generation. Children have their own instances and generations. Their parent retains ownership of the child relationship. [Component declarations](../reference/components.md)

Each effect has a withdrawal rule. A command registration disappears when its owner retires. Removing an override reveals whatever other eligible contributions remain. A resource driver defines how to close the exact handle it acquired. Storage writes made by a command follow the application's transaction rules and can persist after its plugin leaves.

Retirement closes admission before it notifies listeners. Accepted calls and child scopes retain the generations they need until their work and cleanup finish. The runtime then walks owned cleanup work in reverse order where the declaration and algebra require it. A release failure is observable in the runtime's cleanup report. Driver code is responsible for releasing host-side work it started before returning an owned resource. [Manage resources](../how-to/manage-resources.md) · [Generation pinning](generation-pinning.md)
