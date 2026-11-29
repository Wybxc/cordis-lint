# Direct lifecycle effects

The runtime executes TypeScript components in a guarded lifecycle environment. The architecture
below describes the interfaces between activation, scheduling, service algebras and verification.
The notebook tutorial is the quickest way to see those interfaces at work.
[Build a plugin-based notebook](../tutorials/getting-started.md)

## Components, protocols and admission

`defineComponent` creates a reference with a configuration type and declares the services it
requires, may use, or provides. Its metadata also bounds the children it may create. Component
and service names appear in diagnostics. The runtime resolves identities by reference. Two
calls to `spawn(Component, config)` create independently owned instances with their own
configuration. Restart preserves the instance identity and creates a new activation and service
generation.

Admission checks the dependency rank, including possible child and reaction edges. Whenever
component code requests an effect, the runtime checks the applicable boundary and budget. Source
analysis can establish that additional preconditions hold for the TypeScript computation.
[Component reference](../reference/components.md) · [Static analysis](../explanation/static-analysis.md)

`defineService` describes the members of a protocol. The provider implements business operations.
Activation has access to registration methods, and invocation has access to scoped service
methods. The scheduler handles ownership and generations, while each member algebra controls
registration, observation and withdrawal.

| Algebra                | Examples                                  | Semantic boundary                                                                                              |
| ---------------------- | ----------------------------------------- | -------------------------------------------------------------------------------------------------------------- |
| Indexed selection      | Routes, commands and tools                | Each registration has an independent withdrawal token. Competing executable candidates can produce a conflict. |
| Multiset and broadcast | Listeners and extension entries           | Observations preserve multiplicity. Each withdrawal removes one owned entry.                                   |
| Priority register      | Configuration overrides and contributions | The observation follows declared priorities and equality.                                                      |
| Product                | Composition of independent member state   | Cross-member independence is a premise of the corresponding algebraic arguments.                               |
| Scoped resource        | Files, connections and tasks              | The host driver supplies the acquisition, cancellation and release contract.                                   |

Callback members normally index by their domain argument tuple in a member-specific namespace.
Data members accept immutable contributions and expose a snapshot of the current observation from
the pinned generation. A shared namespace is explicit. Each write records its own inverse. The
algebra specifies the equality of keys and observations, and proof obligations include
`WellBehaved`, `RevertIndep`, `UniformInv`, `RevAfter`, `TokIrr` and `ComG` where applicable.
An irreversible business operation such as a database transaction follows its application
contract. That transaction can use lifecycle-managed dependencies.
[Service protocols](../reference/service-protocols.md) · [Contribution algebras](../explanation/contribution-algebras.md)

## Realms and dependency resolution

A Realm determines the physical lane in which a protocol is resolved. Imports resolve to the
source lane and retain an allowance for exact capability references. An import chain preserves
or attenuates permissions. Component placement and service lookup carry the Realm explicitly.
Children inherit their parent's Realm and committed view. The runtime deduplicates holds on the
same physical generation and resolves a private self-reference separately from an imported
dependency.

Catalog admission checks the possible dependency graph formed by the old catalog and the entire
new batch, including inherited child views and private ancestor conditions. The catalog changes
only after admission succeeds. New providers can affect subsequent service selection after
installation. Existing calls retain their already committed bindings.
[Realm reference](../reference/realms.md) · [Runtime reference](../reference/runtime.md)

## Activation, publication and retirement

Activation pins the configuration and dependency view. Ordinary synchronous TypeScript control
flow drives capability operations directly. Effects remain private to the activation until it
commits. The runtime withdraws partially initialized effects in reverse order on failure.

During synchronous activation, `ctx.start` and `ctx.provideAsync` enqueue startup work. The
runtime then runs those jobs in registration order. A resource reservation records ownership at
acquisition. `startup.acquire` and `startup.provide` spend the same activation effect budget.
Publication requires successful startup jobs, all required provisions, and a current dependency
view. It makes the prepared provisions visible together.

Retirement closes publication and admission before signaling cancellation. It waits for accepted
acquisitions to settle, releases leases in reverse acquisition order and then releases
dependencies. A driver owns partial allocations until it delivers the lease. A late delivery
after closure triggers one compensation attempt. The driver's contract determines whether
external work completes and whether release succeeds. The same ownership and retirement
mechanisms cover component episodes, their children, invocations and temporary resources.
[Manage resources](../how-to/manage-resources.md)

A committed view includes optional bindings. Losing one or selecting a different generation
can retire an episode and start a replacement. Global selection preserves explicitly represented
priority conflicts. Private services resolve through the lexical ancestor chain. An inherited
child view must still match the selected public generations when the child starts.
[Handle hot reload](../how-to/handle-hot-reload.md)

## Invocation and draining

For a route, the application contributes a handler at activation. Dispatch chooses a currently
published candidate. The host facade created by `runtime.bind` reselects on every call. An
already admitted handler uses the invocation scope and its pinned permissions. Async-context
checks guard the host entry point against use from managed computation.

| Phase      | Effect                                                                                                                                       |
| ---------- | -------------------------------------------------------------------------------------------------------------------------------------------- |
| Admission  | Check the route, component and complete allowed dependency view together. Take holds on the owner and required physical generations.         |
| Execution  | Expose a limited facade and a cancellation signal. Record acquired temporary resources under this invocation.                                |
| Draining   | Close new admission before notification. Retain generations until admitted callbacks and their recorded work finish.                         |
| Completion | Clean up call-local resources and then release holds. Repeated completion observes the prior result.                                         |
| Retirement | Release component resources and bindings after child scopes and holders have exited. Record failed cleanup according to the driver contract. |

The operation facade checks scope lifetime and permissions on entry. Immutable business values
can be returned from a scope. Live handles require a valid owner, and the analyzer tracks escapes
through captures, aliases, returns and calls. A cancellation request alone releases no hold.
Shutdown can remain pending while an admitted handler or driver has yet to acknowledge
completion. [Scope reference](../reference/scopes.md) · [Generation pinning](../explanation/generation-pinning.md)

Middleware uses the same per-registration tokens. The runtime resolves the order by priority and
stable key, admits the full snapshot before the first handler runs and pins all its generations.
Each `next()` advances at most once to the next admitted layer. Short-circuited tail layers
release their reserved holds without running. Started work drains before its holds are released.
[Write middleware](../how-to/write-middleware.md)

## Observation and confluence

A member algebra defines equivalence for data observations. Executable registrations use opaque
callable values and independent undo tokens. If distinct executable candidates share the
highest priority at one position, the runtime reports a conflict. Establishing equivalence of
functions would require domain-specific evidence about their behavior and captured environment.
Route configuration can expose absence, one selected registration, or a conflict. Business I/O
and database results remain subject to separate assumptions.
[Contribution algebras](../explanation/contribution-algebras.md) · [Formal guarantees](../explanation/formal-guarantees.md)

## Static analysis and Rocq boundaries

The analyzer examines the TypeScript that the runtime executes. It tracks service and
component provenance, authority, call targets, effects, ownership and escapes. Additional
obligations concern provisions, possible children, finite execution and determinism under a
fixed configuration and view. A confirmed failure carries source evidence. An unresolved
obligation yields `Unknown`. Runtime checks enforce structural obligations independently.
[Static analysis](../explanation/static-analysis.md) · [CLI reference](../reference/cli.md)

An abstraction relates runtime instances, generations, bindings and inverses to Rocq states.
Ordinary local evaluation can stutter. A synchronous activation can correspond to several
formal steps. The relevant observation boundaries include commit, rollback and the return of
business results. Closures, key projectors, operation implementations and driver outcomes
each need an explicit host or source-level contract.

`traceLifecycle` records actual events with distinct identities for declarations, instances,
generations, bindings and inverse operations. Replay reconstructs dependency selection, child
ownership, invocation authority and close batches. It checks selection and multicast admission
against visible candidates and live holds. It distinguishes local completion from scheduler
release, checks that a parent's work lasts through its admitted children, and matches late
startup compensation to the original undo token.

The following reference connections state the main boundaries of the checked profiles.

- Required-dependency startup, replacement and retirement replay use upstream `Scoped.kstep`.
  Stable root and child slots reconstruct scopes. Separate PID identities cover distinct
  services even when they share a runtime generation. `LBegin` checks the captured view,
  `LUndo` checks the precise binding removed, and a subtree close expands into an upstream run.
- Optional replay uses scoped selection for the physical key and `Optional.xstep` for the full
  captured view. Children inherit the parent's committed optional view. `Optional.LDivert`
  handles a startup superseded solely by an optional binding change.
- A current startup failure enters retirement through `PFail`. `ViewFail` records all required
  and optional PIDs and can invalidate a failure when selection changes. Explicit restart uses
  `OReset` after `LUnloaded` if cleanup is still in progress.
- The static assembly certificate checks the supported declaration catalog and rank, decides
  whether traces are settled and drained, then compares normalized endpoints by stable root
  slot. Its original upstream profile uses required dependencies and failure-free endpoints.
  Separate optional endpoint evidence checks complete physical captures in the supported profile.
- `Ext.Intersect` describes lifetime intersection and dependency holds. The invocation
  model adds atomic admission, closure, draining and completion. Its physical-hold
  correspondence has explicit premises. `Resource.rstep` supplies abstract resource result
  accounting. Driver completion remains a host contract.

These results support specific reference relations and checked executions. A general transition
refinement for arbitrary TypeScript would require proving all relevant runtime steps and
combinations against their abstract semantics. The verification guide identifies which
connections are proved and which are tested or conditional.
[Verification procedure](../../verification/README.md) · [Guarantee matrix](../guarantees/theorem-mapping.md)

## Engineering acceptance

Acceptance exercises independent configuration, private and optional services, database
transactions, HTTP handlers, events and background work. Tests hold calls across withdrawal and
replacement and inspect old work, new admission and subsequent binding. They also cover partial
startup failure, exact cleanup, competition and nested ownership. Migration experiments compare
equivalent behavior, lifecycle outcomes and overhead under declared workloads.
[Project goals](../GOAL.md) · [Research record](../research-status.md)
