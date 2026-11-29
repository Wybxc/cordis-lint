# Declarative components

A component function uses ordinary TypeScript. Loops can register several routes, conditions can use an optional service, and local variables can collect implementation data. The declarations around that function tell the runtime when it may run and which effects and dependency views it may establish.

For example, a help plugin can call a registration method synchronously. The resulting command belongs to that activation. If the plugin's captured dependencies change, the runtime retires the old registration before a later activation establishes the commands for the new view. The command body runs only when a request is accepted. [Build a notebook plugin](../tutorials/getting-started.md)

Activation establishes the feature and its owned effects. Startup prepares a generation's asynchronous resources before publication. Invocation does the work of one request under a captured view. This separation lets the runtime know what belongs to a generation, what belongs to an invocation, and which work it must wait for before releasing either. [Scope reference](../reference/scopes.md)

A service reference is an identity, even when another service uses the same display name. Declare the reference you actually use. Provider selection, private ancestry, and Realm imports resolve that reference to a physical service binding. A projection can restrict the members available through that binding. [Component reference](../reference/components.md) · [Realm reference](../reference/realms.md)

The direct API runs the supplied function and checks managed calls at its boundary. An effect budget limits admitted operations. Termination of arbitrary local JavaScript, ambient effects, and the behavior of host callbacks need separate evidence. [Static analysis](static-analysis.md)
