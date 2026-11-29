# Engineering goals

Cordis Lint develops a practical TypeScript lifecycle effect system grounded in the original
[cordis-rocq](https://github.com/alpha-beta-eta/cordis-rocq) semantics. `cordis-safe` provides the
construction API and runtime. `eslint-plugin-cordis` provides the standalone analyzer, ESLint rules
and CLI. `cordis-research` keeps the research artifacts and reproduction experiments. Cordis Lint
pins its Rocq submodule and follows the original upstream repository. Engineering results go to
the main branch.

The long-term goal is a composable lifecycle framework for real applications. The research
question is whether explicit ownership, lifetime boundaries, effect composition and withdrawal
can express and prevent actual lifecycle failures. Evaluate expressiveness, correctness,
developer experience and practical adoption together. [Evidence and open questions](research-status.md)

Choose research priorities from the limitations real applications expose. Reuse composition of
identity, scope, environment, algebra, computation and observation. Counterexamples and proof
evidence can change the API. Matched application comparisons should disclose manual coordination,
analysis coverage, dynamic behavior and measured costs. Record the scope of proofs, reference
semantics, checked executions and finite experiments independently.

## Imperative TypeScript with lifecycle semantics

Components are ordinary TypeScript functions that execute when their dependencies are ready.
They can use variables, local mutation, conditions, loops, higher-order functions and closures.
Typed service references, component references and per-instance configuration support both
application components and third-party extensions. Controlled activation capabilities execute
managed effects. The runtime owns dependency generations, scheduling, publication and withdrawal.

The application path runs the component function through controlled effects and the lifecycle
runtime. Metadata supports admission. Formal instructions, traces and inverse records support
verification. Keep whole-program elaboration and optional-view enumeration out of this path.

A service can combine construction capabilities, business operations, effect algebras and host
implementations. Develop registries, multisets, priority registers, product algebras and scoped
resources with formal evidence. A third-party algebra earns the guarantees of the contracts and
proofs that apply to it.

## Composable service protocols

Opaque service identities can combine different operation semantics within one generation.
A protocol declaration determines the provider contract, activation registrations and invocation
facade. Member access supports business operations, callback selection and multicast. Each host
dispatch resolves the current public generation, while an invocation uses its captured generation.
Third parties can explicitly define or extend protocols.

Structural keys express a business position under a specified key algebra. A callback has its own
namespace by default. A projector expresses domain equivalence. Key equality and callback
equivalence have separate rules. Connect exact withdrawal and member-level observation to the
Rocq service algebras. Track the real provenance of protocol, permission and operation references
in the analyzer.

## Business execution and lifetimes

An asynchronous call pins its owning component and authorized service generations. Call resources
retire with the invocation. Managed component effects withdraw with their owners. Durable writes
follow the application contract. Close admission before waiting for accepted work to finish and
clean up, or for cancellation to be acknowledged and cleaned up. Cancellation itself is cooperative.
Combine scoped runtime guards with static escape analysis. Use explicit observation equivalence for
function contributions and a deterministic conflict when several top candidates remain.

## Composable lifecycle computation

Unify ownership, environment resolution, reversible effects and computation around Scope,
Environment, Algebra and Computation. Run scoped provider operations in the provider's committed
view, with holds on dependencies and authorized access to its own services. Propagate cancellation
and drain child work and resources before its owning call. Retain lightweight synchronous operations.
Use intersection lifetimes to develop first-class child scopes, structured concurrency, temporary
components and multi-step startup. State ownership transfer and publication conditions.

Build service members from composable contribution, indexing, product, selection, ordering and
aggregation algebras. Prove where exact withdrawal and independence compose. Ordered middleware
should exercise order, conflict, snapshot and short-circuit behavior. Member grants constrain the
actual facade and distinguish registration, subscription, invocation and emission. Compose Realm
isolation, rebinding, interception and re-export as environment operations that respect protocol
compatibility, authority and pinned generations.

Develop incremental admission for third-party modules and managed reactive derivation. Establish
convergence conditions after finite external input and stable derived observations. Exercise
provider-owned events, middleware, sessions, tenant isolation, dynamic tools, reactive routes,
blue-green replacement and partial startup failure in modular applications. Compare equivalent
native Cordis implementations on expressiveness, lifecycle behavior, analysis and cost.

## Composition and real migrations

Prioritize general service algebras, real application migration and global progress theory.
Use independently owned contributions for indexing, selection, ordering, aggregation and execution.
Let multiple domain observations share a single owned contribution and check that third-party
packages can compose the constructors. Migrate audited DSH plugins and hosts. Record equivalent
business behavior, corrected lifecycle failures, remaining host contracts, analysis coverage and cost
under matching workloads. Use new applications to exercise capabilities beyond those migrations.

Specify binding consistency, contribution observation consistency, publication version consistency
and business transaction consistency. Develop explicit cross-operation observation boundaries,
atomic managed publication, reactive invalidation, old-version drain, dynamic components and
long-lived scopes. Prioritize cross-module authority, escape, async ownership, resource contracts
and derivation dependencies in the analyzer. Third-party summaries require checkable evidence.

State progress theorems in an abstract calculus and prove checker correctness and runtime refinement
separately. Make finite inputs, host reentry, async settlement and cleanup premises explicit.
Move from finite trace bounds to well-foundedness and convergence. General upstream review proceeds
alongside downstream implementation, migration and verification.

## Compositional lifecycle effect analysis

Give ordinary TypeScript functions summaries that compose across calls, closures, modules and
asynchronous work. Track required phase, provenance and authority, immediate and deferred effects,
structural actions, effect bounds, ownership and escapes, and outcomes on return or throw.
Instantiate borrowed authority at each call site. An unsupported identity, path or external
contract leaves the corresponding obligation Unknown.

Prioritize phase-aware control flow, alias and record domains, and affine analysis of middleware
continuations. Distinguish outstanding unowned work from work joined by the runtime.
Use an analysis language for control flow while application components continue to run as
ordinary TypeScript. Keep the closed plan checker, recorded elaboration and native migration audit
available through their existing interfaces.

State each result as a property of a defined subject and scope. A semantic refusal requires a
feasible violation witness. A source policy finding and a runtime admission failure have their own
meaning. Report which module initialization, deferred work and dependencies were assessed, and
keep inferred, constructed, proved and assumed evidence distinguishable. ESLint and CLI
consume the same analysis, with stricter evidence requirements available in the CLI.

Prove soundness for the internal summary semantics, then establish TypeScript lowering and
connect checked certificates to actual activation, ownership and upstream assembly premises.
Evaluate changes against matched obligations on Notebook, Agent Harness, HTTP/SQLite and DSH.
Track unsound verification, spurious refusal and omitted regions using separate regressions.
Report the reason for each evidence change alongside any aggregate counts.

## Acceptance criteria

- Establish the abstraction from actual TypeScript execution to Rocq transitions. Explain local
  computation, synchronous activation, rollback, async invocation, closures and resource release.
  Track well-formedness, lifecycle safety, ordering, progress, termination, exact recovery,
  confluence, static assembly, scope and failure evidence under their premises.
- Unify components, invocations, views, resources, admission and retirement. Prove the supported
  compositions of optional, scoped, queue, resource and failure semantics. Reproduce the fixed
  upstream reference, independent replay and engineering regressions.
- Enforce authority, ownership, generation identity, inverse operations and release ordering through
  the API and runtime. Analyze effects, aliasing, escapes, ownership and finite work where supported.
  Retain Verified, Refused and Unknown. Reject unknown obligations in strict certification.
- Exercise HTTP, transactional storage, concurrent requests, plugins, listeners, background work,
  private services, optionals and hot reload in an application. Cover partial failure, repeated
  teardown, isolation, competition, nested ownership and generation replacement. Reproduce the
  native failures and matching workloads. [Report acceptance matrix](guarantees/limitations.md#practical-acceptance-from-the-dsh-report)
- Provide standard build, type, test, CI, standalone install and release gates. Deliver a tutorial,
  focused guides, references, guarantee and analysis coverage, and reproducible examples.

[Direct execution architecture](architecture/lifecycle-effects.md)
