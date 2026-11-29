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
[Runtime and proof premises](../guarantees/theorem-mapping.md) ·
[Property and framework contract catalog](lifecycle-properties.md)

## Analysis direction

Ask which values can carry the authority relevant to the property. A shared query
should represent provenance, aliases, access paths, closures and call contexts.
For correctness, it must include every relevant value. A complete absence result
requires evidence that the authority never reached an opaque closure, shared object,
global store or indirect callee. For an error witness, record a particular value,
source path and input that realize the violation. Both questions use the same
framework identities. Jelly was able to locate authored helper calls but missed
the native delivery edge into a provider. The comparison also found a factory
capture where TAJS needed a context-sensitive analysis to establish the desired
result. These experiments inform what the shared query should retain.
[Tool comparison and primary literature](lifecycle-analyzer-tool-fit.md)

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

## A continuation-specific control-flow join

The ordered check needs the identity of the frame's continuation, a first
attempt if one occurred, and the facts that determine future access to it.
Consider a middleware body that performs a series of policy checks and then
calls `next(request)`. Each policy check can return or throw. When it cannot
obtain the continuation, its ordinary result may be irrelevant to the count.
Retaining an independent path for every combination of policy answers can
exhaust the analysis before it reaches the only call.

At each statement boundary, the analyzer keeps one representative of paths
with the same completion and completion value, lexical frames and initialized
slots, guard constraints, first attempt, helper path, and set of open premises.
These are identity tests over immutable state, a sufficient condition for
equality that deliberately misses some equivalent paths. The paths
`continue after an attempted call` and `throw before any call` stay separate.
So do an execution with a closed source prefix and a candidate that depends
on an opaque guard. Each retained state represents the union of the discarded
states' concrete prefixes for subsequent transfer. A continuation can still
escape if one of those paths passes a capturing closure to opaque code.

Continuation and async-work analysis share two source facts. The first
follows a fresh record through local const aliases. Every alias must lead
only to its own data fields, simple destructuring, or another checked alias.
A write through any alias, a getter, or passing the whole record to unresolved
code leaves that fact open. A field in the continuation analysis may hold
a lexical arrow. Invoking that arrow uses its defining frame and any
continuation captured there.

The second fact follows a named value import and its re-exports to a
particular ESM helper. A top-level function declaration must have an
inspectable body and stable binding. For example, a barrel can forward
`run(scope, job)` to an imported helper, which can in turn access the
invocation scope through a local alias. The analyzer retains the outer call
site as the subject and the inner operation as a separate source range.
A static member of a value namespace import follows the same named export
chain. The current namespace query accepts a stable top-level function
declaration whose body cannot use the namespace as its receiver. A local
alias can carry the resolved function after it is initialized. Type-only
imports, CommonJS, computed member names, and replaceable exports leave
the target open.
[ECMAScript module namespace objects](https://tc39.es/ecma262/2026/multipage/ordinary-and-exotic-objects-behaviours.html#sec-module-namespace-exotic-objects)

The [ESM ownership regression](../../packages/eslint-plugin-cordis/test/shared-esm-value-flow.test.mjs)
executes the same forwarding helper through a named import, a namespace
member, and an alias of a namespace member. All three create one runtime
child and retain both call sites in the source result. The
[continuation regression](../../packages/eslint-plugin-cordis/test/affine-continuation.test.mjs)
checks the bound of one for both namespace forms. A helper with two
attempts still leaves an open source witness when callee initialization
is unproved. The runtime test confirms the second attempt separately.

These facts are shared inputs to distinct analyses. The continuation solver
tracks possible completion and the particular token passed to a helper. The
async-work solver tracks the origin of the invocation authority and the
operation or completion that would hold its work. Resolving one of these
facts alone establishes neither a continuation bound nor eventual resource
release. A violation still needs a feasible path with the relevant entry and
authority. General TypeScript source lowering remains a separate proof
obligation.

An inspected synchronous helper can return a closure that carries the
continuation, and an inspected higher-order call can accept it. The closure
records its defining frame. Its initialized slots stay accessible when the
creating helper returns or is called again with other arguments. The
activation of an actual callback provides the fresh continuation tracked by
these transfers. Any return to the framework with that capability, an
uninspected callee taking it, or a detached async helper taking it keeps the
obligation open. The closed structural-certificate path still excludes
returned borrowed closures.

A bound discharges the admission question over the supported paths. A repeat
is reported only from a closed attempt sequence conditional on entry into
the middleware body. An open sequence remains a candidate with its missing
premises. Exhausting the interpreter, losing a guard or callee distinction,
and leaving the supported profile have separate Unknown reasons. The
join preserves the new reporting facts as well as the continuation count.

This argument concerns the analyzer's transfer states. The Rocq affine
summary theorem covers its own internal language. A checked lowering that
establishes that this TypeScript transfer covers every concrete execution
has yet to be established.

The affine model now makes the completion obligation explicit. In
`opaque_region_projects_in_context`, a finite region can be abstracted by
its possible normal, throwing, and ordinary-return outcomes if it produces
no events retained by the property and exits only in the modeled ways.
The projection composes through sequences, branches, aliases, and calls.
It preserves the order of retained events and the exact completion. A lowered
source fragment also needs evidence that the chosen environment and guards
are faithful. The model does not interpret TypeScript or host scheduling.

A lower witness has an additional premise. The completion used by the
abstract run must be realizable in the concrete region under the same modeled
entry. The checked examples show a throw-only program whose upper approximation
allows a duplicate, and an early helper return whose erasure can hide a
duplicate. The source-to-model witness and runtime admission still have
separate obligations.

[Opaque business projection](../../verification/rocq/AffineOpaqueBusiness.v) ·
[Continuation transfer](../../packages/eslint-plugin-cordis/src/analyzer/effects-continuation.ts) ·
[Shared value references and access paths](../../packages/eslint-plugin-cordis/src/analyzer/lifecycle-value-flow.ts) ·
[Affine summary model](../../verification/rocq/AffineEffectSummary.v)

## Evaluation against the published baseline

The comparisons use independent property labels and the real ordered middleware
runtime. The runtime checks the exact continuation grant and the selected owner.
A run that stops before the first attempt also checks the abrupt business outcome.
The classification measures distinguish Unknown from a missing obligation.

| Fixed cohort                                                    | Satisfying subjects certified | Violating subjects detected |
| --------------------------------------------------------------- | ----------------------------: | --------------------------: |
| Shipping middleware transformations                             |               5 of 8 → 7 of 8 |             2 of 8 → 3 of 8 |
| Separate blind closure capture cohort                           |               0 of 5 → 5 of 5 |             0 of 5 → 3 of 5 |
| Original lifecycle corpus, including Agent Harness and Notebook |           14 of 15 → 14 of 15 |           1 of 10 → 1 of 10 |

These cohorts showed no incorrect certification or false refutation. The shipping
cohort was used to inspect failure modes after the first comparison, so its final
scores are regression results. The capture cases and labels were independently
frozen and observed in the runtime before their source verdicts were measured.

The shipping changes are a one-use callback behind repeated business branches
and the safe and violating variants of a returned closure that captures a borrowed
continuation. A repeat after opaque tariff checks remains Unknown. It now has a
candidate with two attempt sites and unresolved conditions. Of the blind
violations, attempts across an unsupported `finally` path and after an uncertain
`await` remain Unknown. The original real-application anchors kept their previous
verdicts. The controlled improvements do not establish broader application recall.

[Shipping cohort and reproduction](../../benchmarks/corpora/continuation-relevance) ·
[Blind capture cohort](../../benchmarks/corpora/local-returns) ·
[Original lifecycle corpus](../../benchmarks/corpora/lifecycle)

## Evidence for a captured continuation guard

A middleware factory returns a helper when called with `refresh = false`.
The next factory call has `refresh = true` and invokes the returned helper.
The admission question concerns one borrowed continuation. Resolving the
Boolean requires the lexical frame of the first call, even after it returns.
With those inputs the middleware returns its cached response without attempting
to forward the request. Reversing the two inputs in the error variant exercises
two attempts on the same continuation.

The analysis can expose the finite sequence of binding reads and guard decisions
behind a zero-use result. An independent checker looks up each claimed read by
its defining frame. The experiment checks the watched values in a fresh Node
process and matches the effects against actual Cordis receipts. A separate
activation covers a numeric threshold, private provision, spawning and route
registration. These fixed examples test source correspondence. The analyzer
still needs a general justification for its lowering and its treatment of
opaque work.
[Authored programs](../../verification/conformance/fixtures/lexical-guarded-program.ts) ·
[Checked evidence](../../verification/conformance/lexical-binding-evidence.mjs)

The continuation analysis now records initialized slots per execution path.
A returned closure retains the identity of its original frame. It can read
a constant initialized after the closure was created, including when the
current caller has an identically named binding. Paths that return the
closure before the constant initializes still lack the necessary evidence.

The same capture query checks whether a closure passed to opaque code can
gain authority later. An earlier analyzer verified a body that passed a
closure to an opaque receiver before destructuring an alias of `next`.
The receiver eventually invoked that closure, causing a second attempt
on the same continuation. The analysis now inspects the pending destructuring
declaration and returns Unknown for the opaque delivery.

On 12 independently labeled programs, the repair increased verified safe
cases from 2 of 6 to 6 of 6 and detected repeated attempts from 1 of 5 to 5 of
5 on both Node 22 and 24. The remaining case throws before initialization and
remains Unknown for this property. The benchmark verifies the actual runtime
outcomes before measuring the static verdicts.
[Held-out programs and reproduction](../../benchmarks/corpora/late-capture)

## Ownership evidence for a local fork

The async ownership diagnostic and source replay use the same authority path
to a framework child. The path starts at the registered invocation parameter
and follows actual aliases, fresh record fields and forwarded helper arguments.
The source candidate also requires a single terminal fork over an inspected
prefix. Ahead of that call, the checker allows primitive values, initialized
bindings and the known field reads supplied by the ownership analysis.
Application work inside the child is checked separately.

An admitted callback can receive a framework-child fact for a conditional
`withScope` call. The condition can prevent the call on other runs. A handler
can also return an ordinary Promise and receive source-joined evidence. That
evidence concerns completion and supplies no managed child. The HTTP conformance
run carries a real fork through a record during SQLite provider replacement and
checks its exact parent work ticket before and after revocation. An independent
corpus compares the analyzer with actual SQLite and file releases, closed-scope
refusals and nested acknowledgments.
[Ownership corpus](../../benchmarks/corpora/async-ownership) · [HTTP and SQLite replay](../../verification/conformance/async-source-evidence.mjs) ·
[Application proof boundary](../../verification/rocq/SourceScopeRefinement.v)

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

## Tool comparison and implementation decision

Jelly found candidates through aliases, fields, destructuring and imported
closures. It missed the actual Node EventEmitter delivery and did not connect
Cordis's dispatcher to the registered handler. The framework's source
registration and runtime admission must therefore create explicit call and
ownership edges. Jelly can supply optional candidate lists and a comparative
precision baseline.

TAJS established two overwritten targets in a controlled ES5 program. It
generalized observed call counts to a numeric class and its Node mode stopped
at the genuine events builtin. Gillian proved a bounded ES5 closure example
and gave a concrete input for a duplicate-use mutation. Node independently
replayed that input. Its compiler rejected the modern Cordis fixture. A symbolic
backend is a useful witness comparator once a Cordis fragment has a checked
source translation and explicit host contracts.

The Cordis baseline certified one more async-work obligation when a named
handler and child function became arrows. Both variants produce the same
concrete invocation and child-scope receipts. This points to shared ownership
and call binding as an implementation priority. The trusted part of the
analyzer needs authenticated entry points, conservative target and capture
information, and sufficient source evidence for each definite error.
[Executable probes, tool versions and raw outputs](../../evaluation/lifecycle-analyzer-tools)

## First measured comparison

The dataset was labeled independently of the analyzer and split before the baseline
ran. The first comparison uses the analyzer at
[`f79a1c0`](https://github.com/Wybxc/cordis-lint/commit/f79a1c0e343cbbb45adf5b6855a52ae731161cbd)
and the completion-aware analyzer, with the same runtime, sources and TypeScript
5.9.3. The application oracle checks representative inputs separately from analysis.
[Corpus and oracle](../../benchmarks/corpora/lifecycle) ·
[Recorded comparison](../../benchmarks/corpora/lifecycle/completion-comparison.json)

| Independently labeled subjects  | Count | Verified before → after | Refuted before → after | Unknown before → after | Unrecognized before → after |
| ------------------------------- | ----: | ----------------------: | ---------------------: | ---------------------: | --------------------------: |
| Development, satisfies          |    11 |                   8 → 8 |                  0 → 0 |                  3 → 3 |                       0 → 0 |
| Development, violates           |    10 |                   2 → 0 |                  0 → 0 |                 8 → 10 |                       0 → 0 |
| Development, contract-dependent |     2 |                   0 → 0 |                  0 → 0 |                  2 → 2 |                       0 → 0 |
| Development, outside property   |     2 |                   0 → 0 |                  0 → 0 |                  1 → 1 |                       1 → 1 |
| Holdout, satisfies              |     4 |                   4 → 4 |                  0 → 0 |                  0 → 0 |                       0 → 0 |
| Holdout, contract-dependent     |     2 |                   0 → 0 |                  0 → 0 |                  1 → 1 |                       1 → 1 |

Both changed labels describe an admitted callback that attempts a second use.
The runtime oracle executes both failures. In the `finally` case, the opaque
error construction prevents a source witness. In the early-return case, the
loop is conservatively abstracted and its return lacks a feasible source
witness. Unit regressions also cover a closed, concretely witnessed `finally`
variant and a finalizer that throws before the second attempt can occur.
The corpus has no observed false refutations. Defect recall on the ten
development violations is 0/10 and the holdout has no violation labels.
[Targeted input](../../benchmarks/corpora/lifecycle/continuations.ts) ·
[Closed regressions](../../packages/eslint-plugin-cordis/test/affine-continuation.test.mjs)

The semantic-preserving pairs identify where value flow needs to be shared.
The direct safe callback and a local alias are both Verified. The safe
object-field and destructuring variants remain Unknown. The inspected cross-module
helper retains its Verified result.
Some variants contain a directly observable second use at runtime, yet their
source analysis cannot witness it through aliasing or a downstream await.
[Paired inputs and labels](../../benchmarks/corpora/lifecycle/manifest.json)

One measurement with Node 24.22.3 on macOS ARM64 recorded separate worker
wall time and peak RSS per TypeScript project. The development project measured
352 → 323 ms and 281 → 280 MiB. Agent Harness measured 814 → 688 ms and
387 → 389 MiB. Notebook measured 427 → 382 ms and 310 → 344 MiB.
Process peak RSS includes loading TypeScript. These samples describe the
comparison run. Estimating a performance change requires repeated samples.

## Shared value flow for local records

The continuation and async-work analyses now use the same source check for
fresh local object literals. It records the object's own fields and checks each
use of the exact local binding. A supported use reads an existing field through
a static property access or simple destructuring. Mutating a field, using
accessors or spreads, passing the object itself, and dynamic lexical access
leave the object outside the fragment. The field is available only after its
initializer executes on the analyzed path.

Each property analyzes the values it needs. The continuation check tracks the
identity of the borrowed `next`; the async-work check tracks the borrowed
scope or its bound methods. The same binding and field facts serve both checks.
For an async error witness, reaching a raw scheduler is insufficient. The
scheduled callback must reach an authentic scope operation after closure.
Argument evaluation can throw before a scope operation is attempted.
[Shared source check](../../packages/eslint-plugin-cordis/src/analyzer/plain-record.ts)

The first shared-record comparison at `ad25c25` used the original
`f79a1c0` baseline. The unchanged development corpus certifies 10 of 11 satisfying subjects, up from 8 of 11. The additional
certifications are the own-field call and the destructured alias. Two incorrect
certifications become Unknown. All ten development violations still lack a
source witness in this corpus, so measured defect recall is 0/10. A separate
closed runtime regression confirms that two direct uses of the same field
can be reported as Refuted. The held-out results are identical. The native
source-word checker uses a separate source profile.
[Follow-up comparison](../../benchmarks/corpora/lifecycle/record-comparison.json) ·
[Real continuation cases](../../packages/eslint-plugin-cordis/test/affine-continuation.test.mjs) ·
[Detached-call cases](../../packages/eslint-plugin-cordis/test/async-source-witness.test.mjs)

## Call binding and loop completion

Continuation analysis shares a lexical stability check with async ownership.
When a helper has mutable parameters, the continuation analysis needs evidence
for the values at each read. It now leaves the affected flow Unknown. TypeScript
erases explicit `this` parameters, so they occupy no runtime argument position.
A spread can occupy multiple positions, and an unsupported spread carrying
authority leaves the flow Unknown.

Three additional regression subjects previously received an upper bound of zero.
All three execute an actual second attempt in an admitted Cordis invocation.
The erased-receiver case now has a static witness. The mutation and spread cases
remain Unknown. These regressions sit outside the frozen accuracy denominator.

The analyzer follows definite first iterations of supported loops. A false
pre-test skips the body. A first iteration whose paths return or throw
determines how the helper completes. A false post-test allows one body execution.
Unresolved repetition and loop jumps retain a conservative approximation.

On the fixed development corpus, the first-iteration return moves from Unknown
to Refuted. Static detection is now 1/10 with 10/11 correct cases certified and
zero observed false certifications or false refutations. Held-out outcomes are
unchanged.
[Binding and control regressions](../../packages/eslint-plugin-cordis/test/affine-continuation.test.mjs) ·
[Updated comparison](../../benchmarks/corpora/lifecycle/iteration-comparison.json)

## Observed continuation reuse

The controlled deployment runner executes the original eight async handlers
with both their short-circuit and forwarding inputs and runs the two synchronous
violations. The runtime records the
actual duplicate guard with the request, ordered position, call and work ticket.
The first work must finish before the async witness is counted. A spoofed error
message, a foreign caller or a rejected first `next()` produces no repeat receipt.
A handled duplicate still leaves a receipt. A detached callback with the same
async context can also reach the guard after acknowledgment. A failed activation supplies a
separate control for deployment admission.

These are concrete executions of the original handlers, including their actual
terminal registration. The harness can request tracing without changing any
handler or label. The runner reports its receipts separately from static
verdicts. A controlled deployment witnesses a failure for its input and
physical selection. General source certification still needs an argument from
TypeScript to the source analysis and the named lifecycle property.
[Deployment runner](../../benchmarks/corpora/lifecycle/deployment-oracle.mjs)

The optional deployment comparison joins the frozen case ID and source digest
to the callback's exact compiler range. The controlled runner connects the
installed component to its generation, owned registration and selected call.
For an awaited case, the first forward completes before the same call's refusal
and acknowledgment. Two synchronous cases reach the guard before their first
forward completes. The input-zero cases short-circuit and a failed activation
withdraws its registration before selection. These cases exercise different
parts of the lifecycle contract.
[Reproduction](../../benchmarks/corpora/lifecycle/README.md#observe-a-deployed-violation)

Nine violations remain Unknown in static analysis while carrying two possible
call paths. A path records helper call sites from the handler to the
continuation attempt. Two calls through the same helper can therefore have
different paths. Branch choice, opaque computation and await settlement are
examples of premises still open. An optional V8 experiment authenticates the
loaded source scripts, then reads the actual physical recorder tuple and authored
stack at both attempts. It observes ten pairs and matches all nine Unknown
candidates at their exact ranges and helper paths. The async wrapper illustrates
why both matter. Its two attempts reach the same expression in the helper but
have distinct asynchronous caller frames. This establishes source positions for
the observed executions. A general simulation from TypeScript to the analyzer
and lifecycle model remains a separate obligation.
[Expression comparison](../../benchmarks/corpora/lifecycle/expression-comparison.json)

The same comparison locates a previously unrecognized Notebook host call.
The timer awaits `config.onFlush` while the host owns the obligation to join
its own work. The audit handler returns the callback result and lends it a
database facade. Any retention of that facade beyond the invocation requires
separate analysis. The selected examples are now regression cases.
[Notebook source](../../examples/lifecycle-effects/app.ts) ·
[Comparison](../../benchmarks/corpora/lifecycle/deployment-comparison.json)

## Primitive guards and lexical frames

The [primitive guard cohort](../../benchmarks/corpora/primitive-guards)
pairs 14 independently labeled subjects with 322 controlled deployments.
Inputs include signed zero, NaN, infinities, and objects with changing
coercion or getter results. The current analyzer certifies six of eight
safe subjects and recognizes all five violations as Unknown.

A separate runtime regression exercises a closure from one factory
invocation during a second invocation of the same factory. The old analyzer
reported zero continuation attempts after reading the second invocation's
flag. The actual runtime reached the duplicate guard. The current
analysis keeps the saved frame and identifies the repeat. A late
initializer can supply a slot only from its defining invocation.
[Affine regression](../../packages/eslint-plugin-cordis/test/affine-continuation.test.mjs)

## Independently witnessed application failures

Three additional subjects were selected from working applications and replayed
without running the analyzer. They belong to a separate validation cohort.
They leave the first comparison's frozen labels and denominators intact. The
[recovery evaluation](../../benchmarks/corpora/recovery) executes the published
DSH and report C2 pairs with matched positive controls.
The native analysis now reports the published DSH guard and the exact
skipped settings route setup. The benchmark joins independently observed Context
identity, provider replacement, guard execution and HTTP outcomes. The C2
profile also joins a statically resolved Cordis import with the independently
observed host package, route withdrawal and failed reentry.
[Native recovery evaluation](../../benchmarks/recovery-accuracy.md)

- **Plugin recovery.** The published `dsh-free-search@0.9.82` settings route
  initially responds with HTTP 200. After a real system-prompt dependency
  restart, the DSH loader reports Active and the authenticated route returns 404. The earlier competing route is already removed. The shipped package
  contains an `appliedContexts` guard in `lib/index.js` at line 1546. The
  pinned JavaScript digest is
  `fd3d010a13131ffe5700a5fcb97e5a84cf4ac350281364563a26cad76eb66083`.
  Score this as a recovery bug under the restored-dependency contract.
  [Pinned migration fixture](../../examples/dsh-free-search-settings) ·
  [Native HTTP oracle](../../examples/dsh-free-search-settings/fixture/compare.mjs#L121)
- **Invocation borrow.** An injected Notebook hook waits until a real HTTP
  cancellation and then calls its borrowed database facade. The attempt throws
  `AbortError`. The old SQLite handle remains open until work drains, and its
  replacement serves requests. The negative subject is the hook's late read.
  The call to an arbitrary user-supplied hook has an external contract.
  [HTTP and SQLite oracle](../../tests/integration/lifecycle-effects.test.mjs#L298)
- **Realm admission.** Agent Harness deliberately includes a component with an
  ungranted but structurally identical service projection in an admission batch.
  The runtime refuses the entire batch. The permitted sibling can mount after
  a separate, authorized request. The tested property is exact capability
  identity and atomic admission.
  [Component and batch](../../examples/agent-harness/app.ts#L324) ·
  [Realm oracle](../../examples/agent-harness/realm-evidence.ts#L157)
