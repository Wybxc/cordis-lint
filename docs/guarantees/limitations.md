# Guarantee boundaries

The closed plan language can express declarations, priority contributions, required and optional
dependencies, children, finite event families, fixed external inputs, owned resources, explicit
failure and queued replacement. The strict analyzer establishes admission of the declarations.
Native resource drivers and arbitrary host effects rely on their own contracts and tests.
Trusted TypeScript callbacks require a host contract for termination and ambient effects.
The bounded compiler gives an admitted IR for the selected declaration graph and its
fixed configuration. Computation outside its supported semantics remains unknown.
[Elaboration boundary](../guide/component-functions.md#compile-a-component-declaration-graph)

The proof and test layers use different observations. Service results erase operation tokens.
Audit traces can distinguish those tokens and observe intermediate states. Confluence
requires the applicable orchestration and failure conditions from the
[guarantee matrix](theorem-mapping.md).

The TypeScript implementation has bounded transition conformance evidence. A general machine
proof requires refinement of every runtime transition. Error and extension proofs apply to
their stated models and conditions.

## Practical acceptance from the dsh report

The [dsh lifecycle report](https://github.com/alpha-beta-eta/cordis-rocq/blob/003066a393b666154855f7b101f4223e067fc6d3/checker/REPORT.md)
records which findings were reproduced on the released dsh host. It supplies concrete
sequences and observations for engineering acceptance.

| Report case                                                  | Evidence required here                                                                                                                                          | Coverage                                                                                                                                                                                                                                                                                                                                          |
| ------------------------------------------------------------ | --------------------------------------------------------------------------------------------------------------------------------------------------------------- | ------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------- |
| A and A′, partial startup and normal unload leave old routes | Induce a collision after one route is registered. Check real HTTP responses before and after unloading and on reinstallation, including which handler responds. | [Paired HTTP regression](../../tests/integration/report-routes.test.mjs) compares the bare registration contract with managed handler contributions.                                                                                                                                                                                              |
| C2, services arrive late or restart                          | Compare final routes after a declared dependency appears, is retired, or is replaced. See whether an obsolete activation can commit.                            | [Paired restart regression](../../tests/integration/report-routes.test.mjs) reproduces a skipped native re-registration and verifies a fresh managed handler. [HTTP integration](../../tests/integration/http-server.test.mjs) covers late optional dependencies.                                                                                 |
| R3 and P1, a service name is contested                       | Refuse a conflicting live provider before it has side effects, and give an explicit path to replace a retired provider.                                         | [Paired HTTP handover](../../tests/integration/report-routes.test.mjs) reproduces the native service gap and checks managed conflict rejection, delayed admission and consumer reconnection. The [scoped service regression](../../tests/integration/scoped-services.test.mjs) checks explicit ties and rebinding after export selection changes. |
| P2, a failure belongs to a retired generation                | Compare a run that fails early with a run that first loads against the replacement. Inspect the current failure view and check the routes over HTTP.            | The [HTTP failure scenario](../../tests/integration/http-server.test.mjs) clears the obsolete mark and recomputes the outcome. An explicit failure can recur.                                                                                                                                                                                     |
| B and P3, process-wide effects persist or accumulate         | Compare hosted process listeners, global slots, DNS settings and external handle ownership across repeated reloads.                                             | The [real listener regression](../../tests/integration/report-resources.test.mjs) checks three reloads, disposal and an injected release failure. Global slots, DNS defaults and other unmanaged effects retain independent host contracts.                                                                                                       |
| P4, event dispatch with and without HTTP                     | Trigger the index registration and check the count across install, unload, and dispatch while the web service is absent.                                        | The [dispatch regression](../../tests/integration/report-dispatch.test.mjs) observes widget entry counts of one, zero and one, with exact removal and preservation of the built-in entry.                                                                                                                                                         |
| P5, opt-in tools and non-default configuration               | Enable three tool groups, check every registered tool across reloads, and observe the registry after disposal.                                                  | The [configuration regression](../../tests/integration/report-configuration.test.mjs) compares default and opt-in plans, observes thirteen tools over three reloads, and checks teardown.                                                                                                                                                         |

These fixtures isolate host contracts and observable behavior from the report. The report's
application reproductions and its rejected stubs are separate evidence. Run the product
fixtures with `pnpm test:integration`.
