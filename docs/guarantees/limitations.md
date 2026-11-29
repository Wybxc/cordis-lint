# Guarantee boundaries

Direct TypeScript activation runs ordinary callbacks under runtime-guarded capabilities.
Owned registrations, startup resources and invocation resources follow their recorded lifetime.
External drivers and arbitrary host effects need independent contracts and tests. Termination,
arbitrary aliasing and behavior across opaque calls can remain unknown in direct source analysis.
[Formal guarantees explained](../explanation/formal-guarantees.md)

The reference instruction model covers declarations, priority contributions, required and optional
dependencies, children, finite event families, fixed external inputs, owned resources, failure and
queued replacement. Its bounded compiler supplies admitted IR for a supported declaration graph.
[Elaboration boundary](../guide/component-functions.md#compile-a-component-declaration-graph)

The proof and test layers use different observations. Service results erase operation tokens.
Audit traces can distinguish those tokens and observe intermediate states. Confluence
requires the applicable orchestration and failure conditions from the
[guarantee matrix](theorem-mapping.md).

The TypeScript reference implementation has bounded transition conformance evidence. A general machine
proof requires refinement of every runtime transition. Error and extension proofs apply to
their stated models and conditions.

## Lexical and exported provisions

Cordis Safe currently requires each service identity to appear only once in a component's
`provides` and `exports` declarations. The upstream Scoped semantics allow a single
provision to be available both through the lexical environment and through public
priority selection. The downstream lexical assembly result uses the disjoint declaration
profile. Supporting dual visibility for one binding also requires a correspondence for
Realm resolution, capability projection, and generation pinning.
[Upstream lexical rank review](../upstream-review-status.md#3-lexical-dependency-rank)

## Practical acceptance from the dsh report

The [dsh lifecycle report](https://github.com/alpha-beta-eta/cordis-rocq/blob/003066a393b666154855f7b101f4223e067fc6d3/checker/REPORT.md)
records which findings were reproduced on the released dsh host. It supplies concrete
sequences and observations for engineering acceptance.

| Report case                                                  | Evidence required here                                                                                                                                                                          | Coverage                                                                                                                                                                                                                                                                                                                                                           |
| ------------------------------------------------------------ | ----------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------- | ------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------ |
| A and A′, partial startup and normal unload leave old routes | Induce a collision after one route is registered. Check real HTTP responses before and after unloading and on reinstallation, including which handler responds.                                 | [Paired HTTP regression](../../tests/integration/report-routes.test.mjs) compares the bare registration contract with managed handler contributions.                                                                                                                                                                                                               |
| A′, stable dispatcher retains an old deployment              | Stage the replacement while an accepted request remains on the old deployment. Observe traffic before and after publication, then verify the old connection closes only after its last request. | [Paired blue-green regression](../../tests/integration/report-blue-green.test.mjs) reproduces the stale native dispatcher and runs the managed handover over HTTP with independent SQLite connections. The managed execution also feeds the Rocq replay.                                                                                                           |
| C2, services arrive late or restart                          | Compare final routes after a declared dependency appears, is retired, or is replaced. See whether an obsolete activation can commit.                                                            | [Paired restart regression](../../tests/integration/report-routes.test.mjs) reproduces a skipped native re-registration and verifies a fresh managed handler. [HTTP integration](../../tests/integration/http-server.test.mjs) covers late optional dependencies.                                                                                                  |
| R3 and P1, a service name is contested                       | Refuse a conflicting live provider before it has side effects, and give an explicit path to replace a retired provider.                                                                         | [Paired HTTP handover](../../tests/integration/report-routes.test.mjs) reproduces the native service gap and checks managed conflict rejection, delayed admission and consumer reconnection. The [scoped service regression](../../tests/integration/scoped-services.test.mjs) checks explicit ties and rebinding after export selection changes.                  |
| P2, a failure belongs to a retired generation                | Compare a run that fails early with a run that first loads against the replacement. Inspect the current failure view and check the routes over HTTP.                                            | The [HTTP failure scenario](../../tests/integration/http-server.test.mjs) clears the obsolete mark and recomputes the outcome. An explicit failure can recur. The [direct migration regression](../../tests/integration/lifecycle-migration.test.mjs) compares the same HTTP setup behind pinned native Cordis and the direct runtime across provider replacement. |
| B and P3, process-wide effects persist or accumulate         | Compare hosted process listeners, global slots, DNS settings and external handle ownership across repeated reloads.                                                                             | The [listener regressions](../../tests/integration/report-resources.test.mjs) check repeated acquisition, exact async cleanup and release failures. The [paired DNS regression](../../tests/integration/report-dns.test.mjs) checks module-load leakage and restoration through an exclusive lease. Other process-wide slots require their own host contracts.     |
| P4, event dispatch with and without HTTP                     | Trigger the index registration and check the count across install, unload, and dispatch while the web service is absent.                                                                        | The [dispatch regressions](../../tests/integration/report-dispatch.test.mjs) reproduce widget row counts of one, zero and one in the reference model and through the direct multicast API. The built-in entry survives and the direct check covers index assembly in the host.                                                                                     |
| P5, opt-in tools and non-default configuration               | Enable three tool groups, check every registered tool across reloads, and observe the registry after disposal.                                                                                  | The [configuration regression](../../tests/integration/report-configuration.test.mjs) compares default and opt-in configurations in the reference and direct runtime. The direct mixed protocol checks the inventory and all thirteen named tool calls over three reloads, and verifies exact withdrawal with the built-in tool preserved.                         |

The [direct HTTP and SQLite tests](../../tests/integration/lifecycle-effects.test.mjs) also exercise
partial-startup route withdrawal, exact conflict recovery, optional-service changes, provider restart,
listener and worker ownership, and independently owned event listeners receiving the same database
write. The event test covers partial delivery failure and preserves delivery to the other subscriber
after unload. During SQLite restart, an admitted subscriber can finish reading its pinned connection.
The retiring generation accepts neither new events nor new HTTP calls. After replacement, fresh
requests and their subscribers use the new service generation and see the persisted rows.

The [structured startup and handover fixture](../../tests/integration/structured-startup-evidence.test.mjs)
takes the report's A′ and C2 observations as acceptance criteria. It checks both route
identities and actual resource use while a replacement fails, becomes obsolete, and
finally publishes. It uses a controlled HTTP application with real SQLite and files.

The [ordered middleware comparison](../../tests/integration/ordered-continuation-evidence.test.mjs)
builds the same HTTP chain with Cordis Safe and native Cordis. Both adapters sort
the same coordinates and own their withdrawals. The test retires an audit layer
before downstream entry and while downstream work is active. Cordis Safe keeps
the admitted SQLite lease until the audit frame acknowledges. The native fixture
releases it on plugin disposal and reproduces a closed-connection error in the old
request. The comparison exercises the report's observable registration and
handover failures in a controlled application.

The [prompt section comparison](../../tests/integration/report-prompt-ownership.test.mjs)
isolates the dsh-ops ownership ordering in the pinned native Context. A collision leaves a row
in the original control, preserving its sequence counter and its change callback. The repaired
native control attaches the inverse before registering the section and uses stable mode names.
The direct component owns its multicast subscription and the section's driver receipt.
Both corrected runs recover the same prompt and preserve the built-in entry across restarts.
The [responsive prompt comparison](../../tests/integration/prompt-publication.test.mjs)
adds same-provider input revision changes and real asynchronous file work to the
controlled workload. It tests the case where the visible data returns to its earlier
value while an old draft is still running. The managed and explicitly repaired
native adapters serve the same fresh and held HTTP requests, compensate late
acquisitions, and recover from a failing revision.

These fixtures isolate host contracts and observable behavior from the report. The report's
application reproductions and its rejected stubs are separate evidence. Run the product
fixtures with `pnpm test:integration`.
