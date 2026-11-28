# Lifecycle and hot reload

Inputs such as `install` and `dispose` make one state change. Use `settle` before serving a
configuration to external clients. `advance` and `enabled` are useful for deterministic
control and tests. A snapshot taken between those steps may contain contributions from a fiber
still loading.

An installed fiber holds the same provider generations throughout its episode. During
teardown, a provider waits for consumers to release its generations. Undo is newest first.
The parent only passes a child undo record after the child has been removed.

Use `restart` to unload and reload the current provider. Use `createQueuedRuntime` for
replacement by a different component. Dispose the old provider, call `enqueue`, then
`settle`. The queue resolves after that provider has fully left. The queue's theorem
premise requires that children have no provisions.

The default runtime records failure until `reset`. The `superseded` profile discards
failures belonging to an obsolete startup view. `view-scoped-failures` clears failure
marks when their dependency view changes. Each profile has its own Rocq model and
supported component language.

The `confluent-failures` profile uses the same view-scoped transition rules and restricts
orchestration to roots. Admission rules out optional programs, reaction declarations and
startup children that provide services for this profile. The formal agreement concerns
quiet endpoints, the Active and failed bits, and managed service observations.
