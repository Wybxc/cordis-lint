# Package API

- `defineService` and `extendProtocol` compose `operation`, `callback`, `multicast`,
  `priorityRegister`, `multiset`, `published` and `executable` as direct service protocols.
  `orderedContinuations` supplies the deterministic middleware policy for an executable member.
  `defineProtocol` is an alias for `defineService`.
  `select(Service, { invoke, activate, startup })` narrows phase-specific members on the existing service identity.
  `ProjectionInvocation`, `ProjectionActivation`, `ProjectionStartup` and `ProjectionHost` expose the narrowed types.
  `ProviderOf`, `ActivationOf`, `InvocationOf`, `StartupOf` and `OperationsOf` derive phase-specific interfaces.
  `defineComponent`, `local`, and `createLifecycleRuntime` admit and execute the declared service graph.
  `defineRealm` creates an immutable selection domain with exact, attenuable imports.
  `RealmPlacement` places a root in a Realm. `LifecycleRuntime.admit({ realm, roots })`
  validates and appends a host batch atomically. `install`, `bind`, `dispatch`, and `emit`
  accept an explicit Realm in their options.
  A bound host facade resolves the current public export for each call. A scope facade uses pinned
  generations and drains tracked work before release.
  `ActivationScope.implement` supplies a provider-owned `ProviderScope` for an async operation.
  `ProviderScope.self` gives access to that generation's own provisions.
  `CallScope.withScope` and `ProviderScope.withScope` create a child that inherits the captured
  authority and retains its own temporary resources.
  `ActivationScope.start(body)` runs a `StartupScope` for sequential preparation and staged provision.
  `StartupScope.read(ref)` exposes sealed JSON members from a declared and captured provider.
  `ActivationScope.start(driver)` and `ActivationScope.provideAsync` support single-driver jobs.
  `StartupProviderDriver` projects named operations from a private lease.
  `ActivationScope.derive(source, Output, build)` publishes a versioned async operation table from
  one coordinate or a nonempty tuple of declared priority-register coordinates.
  `ReactiveSource` and `ObservationOf` type the scalar form. `ReactiveCoordinates` and
  `ReactiveObservations` type the tuple and its ordered snapshot. Each visibility cut updates
  the tuple under one revision. `DerivationScope.acquire` attaches leases to the draft in sequence.
  Each draft receives a fresh `maxEffects` acquisition budget. Its leases withdraw in reverse order
  after its calls drain, and its trace records a `ticket` ordinal on each lease event.
  `LifecycleRuntime.requestDispose(handle)` initiates retirement synchronously. Host code can use
  `dispose(handle)` to wait for the same component and its held work.
  `settle()` waits for current lifecycle work. Host-only `drainRetired()` also waits for obsolete
  drafts across the runtime. It leaves the current publication available and only waits for its
  calls if that publication retires. Managed business callbacks and awaited resource releases
  cannot wait on lifecycle work.
  `LifecycleRuntime.takeReactiveTrace` reads the sequence of watch, attempt, publication, call
  and release events when `LifecycleOptions.traceReactive` is enabled.
  `LifecycleOptions.traceChronological` enables `LifecycleRuntime.takeChronologicalTrace` for host
  auditing of lifecycle receipts, reactive receipts and atomic visibility cuts in their emission
  order. `ChronologicalTraceEvent` batches include normalized data values and the origin of each
  nonempty stale sweep. They drain independently of the
  lifecycle and reactive batches.
  `LifecycleRuntime.takeStartupTrace` exposes the standalone driver trace.
  `LifecycleRuntime.takeLifecycleTrace` reads ordered `LifecycleTraceEvent` batches
  when `LifecycleOptions.traceLifecycle` is enabled.
  `LifecycleRuntime.lifecycleTraceIdentity` reads the recorded number for an exact Realm,
  component placement or owned service lane. Probes take the original references and leave
  the trace and allocation counters untouched.
  [Direct effects API](../guide/direct-effects.md)
- `defineRenderService` defines typed contribution methods for the elaboration API. `createComponentAuthoring` exposes
  `defineComponent` and `elaboratePlan` for declaring and compiling component functions.
  Use `createScopedComponentAuthoring` to render scoped effects. `configurationInput`
  selects a typed JSON value supplied by the compiler.
  [Component functions](../guide/component-functions.md)
- `cordis-safe` exports `definePlan`, `checkPlan`, `describePlan`, `componentsOf`,
  `createRuntime`, `createQueuedRuntime` and `createResourceRuntime`. For [scoped services](../guide/scoped-services.md),
  it exports `checkScopedPlan`, `defineScopedPlan`, `describeScopedPlan` and `createScopedRuntime`. It also exports
  declaration, diagnostic, lifecycle, resource driver, transition and inspection types.
- `eslint-plugin-cordis` exports the ESLint flat config and plan rule. Its
  `eslint-plugin-cordis/analyzer` subpath exports independent plan, source and project
  analysis entry points and report types. `compileProject` and `compileSource` interpret
  a selected authored plan and return admitted IR or source diagnostics. The package
  ships the `cordis-lint` binary.
  See [CLI](cli.md).

The [runtime package guide](../../packages/cordis-safe/README.md) details input rejection,
immutable data, prepared reads, optional presence and service observations.
