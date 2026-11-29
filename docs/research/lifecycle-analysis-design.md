# Property-directed lifecycle analysis

The unit of evaluation is a property at an independently selected program subject.
For ordered middleware, the property is that an admitted body attempts its own
continuation at most once. The runtime enforces the limit on successful use.
Source analysis can establish whether a program will try to cross that limit.
[Runtime continuation](../../packages/cordis-safe/src/effects/runtime.ts) ·
[Independent property definitions](../../benchmarks/corpora/lifecycle/properties.json)

## What the analysis needs to establish

| Analysis purpose      | Source question                                                                                                    | Evidence to report                                                                                         |
| --------------------- | ------------------------------------------------------------------------------------------------------------------ | ---------------------------------------------------------------------------------------------------------- |
| Bug finding           | Can an application leak a scope, detach work, or leave an external resource without an owner?                      | A feasible path, the affected owner or resource, and the host premises used in the witness.                |
| Admission safety      | Can the application exceed its effect budget, use an undeclared capability, or attempt a second continuation call? | A bound on all relevant executions or a feasible trace reaching the rejection condition.                   |
| Theorem certification | Does the application supply the premises needed for a lifecycle theorem?                                           | The named premise, its scope, independently supplied driver contracts and the theorem that can consume it. |

Runtime-enforced scope revocation, successful continuation count, and holds of already
admitted work belong to the runtime contract. A source proof can establish conditions
that make the runtime guards unnecessary on particular paths. Its score is counted
against that source property. Resource acquisition, release, and eventual settlement
can require separate host contracts.

The current continuation result is about the body conditional on invocation.
A callback can be analyzed at a declaration even when its registration always rolls
back. Reporting a violation of the complete application requires evidence that an
appropriate runtime invocation reaches that body. The independent corpus includes
this admission distinction.

## Framework contracts

Use authenticated runtime identity from the TypeScript program to select a contract.
Each contract supplies entry points, scope ownership, relevant authority, and the
events that acknowledge work. An unknown occurrence of a similarly named method
requires source analysis or an explicit contract.

| Operation                                             | Framework facts available to source analysis                                                                            | Application-side obligation                                                                                        |
| ----------------------------------------------------- | ----------------------------------------------------------------------------------------------------------------------- | ------------------------------------------------------------------------------------------------------------------ |
| Activation · `ctx.use`, `provide`, `spawn`            | Dependency and provision identities are allocated by the declared component. The generation owns its installed effects. | Exact granted identities, bounded activation, and behavior of effects outside the runtime.                         |
| Startup · `ctx.start`, `startup.read`                 | The startup runs against its captured view before publication. Resources transfer through the startup scope.            | Settlement and driver contracts, approved startup observations, and rollback of partially acquired host resources. |
| Invocation · middleware, listeners, `scope.withScope` | Admission captures concrete generations. A nested scope belongs to its caller and its work participates in drain.       | Authority escape and paths that create work outside that ownership.                                                |
| Provider · `ctx.implement`                            | The provider body runs in its own captured environment. The caller owns a tracked nested operation.                     | Recursive and asynchronous behavior that can prevent progress, and uncaptured external effects.                    |
| Derivation · `ctx.derive`                             | The builder gets a revisioned observation and owns the draft's resources. Invocation uses an admitted publication.      | Purity and dependencies of the relevant observations, builder settlement and driver obligations.                   |
| Reaction · `runtime.react`                            | A reaction owns a child attached to two concrete endpoints. Endpoint cleanup waits for physical removal.                | Exact provenance of owner and subject, declared child availability, and application-side lifecycle premises.       |
| Publication · `withPublication`                       | The callback receives one publication and holds its generation until the scope acknowledges.                            | Scope escape and work that bypasses the publication lease.                                                         |
| Resource · `scope.acquire`                            | A successful acquisition transfers to the admitted scope. Registered cleanup follows the journal.                       | Every physical object acquired on success or failure needs an owner, and release must match its acquisition.       |
| Timers · `ctx.timeout`, `ctx.interval`                | A firing is admitted as an invocation. Closure fences waiting notifications and admitted work drains before cleanup.    | Termination of the callback and any external work that it starts.                                                  |

[Scopes](../reference/scopes.md) · [Generation pins](../explanation/generation-pinning.md) ·
[Runtime and proof premises](../guarantees/theorem-mapping.md)

## Analysis direction

Ask which values can carry the authority relevant to the property. A shared query
should represent provenance, aliases, access paths, closures and call contexts.
For correctness, it must include every relevant value. A complete absence result
requires evidence that the authority never reached an opaque closure, shared object,
global store or indirect callee. For an error witness, record a particular value,
source path and input that realize the violation. Both questions use the same
framework identities.

Preserve completion when abstracting business work. A calculation that cannot
use the continuation can still throw, return from a helper, or execute a
`finally` that replaces an earlier completion. The previous continuation analysis
verified a body that resumed after a helper's `finally { return }` and attempted
`next()` for a second time. An unsupported loop containing an early helper return
caused another incorrect certification. Both are executable with the actual middleware
runtime. An abstract completion can justify Unknown. A refutation requires the
concrete completion and the repeated identity on a feasible path.

An outcome must indicate whether it describes a body conditional on admission, a
whole application path, a runtime guarantee, or a missing host contract. A closed
fragment can establish a proof in its stated scope. A permissive analysis can direct
the search to interesting paths. Application-side witnesses must also establish the
source-to-model correspondence and the relevant framework entry.

## Prior research and the adoption boundary

- **Authority and closures.** Defensive Capability Analysis makes its guarantee for a
  protected execution environment and reports escapes where the relevant objects leave
  precisely modeled operations. Keeping Track of Capabilities shows how captures
  propagate through higher-order functions, structured values and mutable storage.
  These motivate explicit capture and escape facts for Cordis. The guarantees of a
  typed calculus or protected JavaScript runtime require their own premises here.
  [Defensive Capability Analysis](https://cs.au.dk/~amoeller/papers/capa/) ·
  [Keeping Track of Capabilities](https://abgruszecki.github.io/publication/capturing-types/capturing-types.pdf)
- **Modular value flow.** Modular Call Graph Construction uses summaries and cross-module
  reachability to focus downstream analyses. Boomerang identifies aliases and fields
  at a selected program point and call context in a Java model. JSAI combines distinct
  domains over a concrete JavaScript semantics and varies analysis sensitivity.
  These support a demand-driven interface with separate control, identity and value
  facts. Their results describe different languages or semantic boundaries.
  [Modular Call Graph Construction](https://cs.au.dk/~amoeller/papers/jam/paper.pdf) ·
  [Boomerang](https://drops.dagstuhl.de/entities/document/10.4230/LIPIcs.ECOOP.2016.22) ·
  [JSAI](https://arxiv.org/abs/1403.3996)
- **Asynchronous work and resource obligations.** The callback graph separates
  scheduling order from ordinary control flow. A Cordis adapter also needs
  admission, cancellation and acknowledgment edges. The Resource Leak Checker
  uses accumulation together with resource aliasing and ownership transfer.
  Its specification-inference follow-up separates inferred intent from actual
  implementation correctness. An inferred Cordis driver contract remains conditional
  until independently validated.
  [Asynchronous JavaScript analysis](https://drops.dagstuhl.de/entities/document/10.4230/LIPIcs.ECOOP.2019.8) ·
  [Resource Leak Checker](https://homes.cs.washington.edu/~mernst/pubs/resource-leak-esecfse2021.pdf) ·
  [Inference of Resource Management Specifications](https://arxiv.org/abs/2306.11953)
- **Feasible errors.** Incorrectness Logic uses under-approximate outcomes.
  Outcome Separation Logic combines reasoning about universal correctness and
  realizable outcomes with local resource reasoning. JaVerT 2.0's bounded
  symbolic soundness assumes a well-behaved external procedure table.
  Gillian exposes a parameterized symbolic memory model and separates assumptions
  used to prove or refute properties. Cordis would need its own source lowering
  and external framework contracts before reusing those proof conclusions.
  [Incorrectness Logic](https://discovery.ucl.ac.uk/id/eprint/10095439/1/IL.pdf) ·
  [Outcome Separation Logic](https://www.cs.cornell.edu/~noamz/files/pubs/osl.pdf) ·
  [JaVerT 2.0](https://web.ist.utl.pt/jose.fragoso/papers/javert2.0.pdf) ·
  [Gillian](https://drops.dagstuhl.de/entities/document/10.4230/LIPIcs.ECOOP.2024.25)
