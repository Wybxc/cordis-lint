# Formal guarantees

The Rocq submodule fixes the reference semantics used by Cordis Lint. The repository also contains proofs that connect service algebras and checked runtime receipts to that model. The pinned revision, source, and proof build are available to contributors. [Reference lock](../../verification/rocq.lock.json) · [Verification entry point](../../verification/README.md)

| Evidence                    | What it establishes                                                                            |
| --------------------------- | ---------------------------------------------------------------------------------------------- |
| Rocq theorem                | A property of the stated transition relation under its precise premises.                       |
| Checked replay              | The supplied receipts pass the supported reference transitions and checks.                     |
| Runtime or integration test | The exercised TypeScript application produced the expected observations and resource behavior. |
| Source obligation           | The analyzer established, refuted or could not establish a property of its inspected fragment. |

Examples of the current evidence include exact contribution withdrawal, retained generations for checked invocations, and checked ordering for resource cleanup. Bounds on physical starts and derivation attempts use a ranked catalog and finite management inputs. Swept retirement reaches a drained boundary when the required host work can settle at successive frontiers. General progress also needs fairness and completion of application work. [Theorem and evidence matrix](../guarantees/theorem-mapping.md)

Confluence and static assembly concern the observations and endpoint conditions in each theorem. Application callbacks can read clocks, update databases, or perform other host operations whose results require separate contracts. The runtime's receipts, along with the reference projectors and conformance tests, provide evidence for selected TypeScript execution paths. A general refinement of unrestricted JavaScript and all extension compositions remains open. [Limitations and report-driven tests](../guarantees/limitations.md)

Overwrite-style settings have a separate host boundary. The layered-value proof
uses the upstream contribution algebra for exact withdrawal and order-independent
observation. The DNS conformance test compares real Node reads with the extracted
observation function. Physical restoration requires a single writer and successful
synchronous readback. The runtime stops writing when it detects drift or an adapter
failure. [Rocq proof](../../verification/rocq/LayeredValue.v) · [Resource guide](../how-to/manage-resources.md#share-an-overwrite-style-setting)
