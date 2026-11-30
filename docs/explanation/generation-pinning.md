# Generation pinning

A long-running request can overlap a provider restart. A global lookup after an `await` could select the replacement even if the request opened work against the old connection. A call scope instead retains the bindings selected when the request entered.

1. Admission selects the handler and captures its authorized provider generations.
2. Retirement prevents fresh work from entering the old view and can send a cooperative cancellation signal.
3. Accepted work retains its original generations until the body, tracked operations, child scopes, and cleanup finish.
4. Acknowledgment releases the exact holds. Cleanup requires all dependent holds and child work to finish as well.

Each call on a bound host facade selects the current public provider. A
higher-priority provider can accept new requests while older calls retain
their original generation. Equal top priorities produce a conflict.
Withdrawing the higher provider lets the remaining lower provider serve
new calls. An imported Realm projection selects from its declared lane
with its granted members.

An already admitted provider child continues with its captured view.
Starting another scoped provider operation requires a live view at its own
admission. When that admission is refused, the caller keeps its original
bindings for the work it already holds. Wait for lifecycle completion from
the host and distinguish cancellation from confirmation of completed work.
[Handle hot reload](../how-to/handle-hot-reload.md) ·
[Provider rebinding comparison](../../evaluation/k4-provider)

Several consistency boundaries matter within a generation.

| Boundary                 | What stays fixed                                                                  |
| ------------------------ | --------------------------------------------------------------------------------- |
| Captured binding         | `scope.use` selects a generation for the invocation.                              |
| One contribution read    | A data member observes eligible contributions at that read.                       |
| Grouped derivation input | A builder reads its input tuple at one visibility cut.                            |
| Publication lease        | `scope.withPublication` selects a derived operation table once for several calls. |
| Business transaction     | The storage or external service defines atomicity, visibility, and durability.    |

A derived service can publish several operation tables during one provider generation. A lease keeps one table and its resources until the scoped body and admitted work finish. It expires with that scope. Capturing a component generation alone leaves separately invoked methods free to choose newer publications. [Derive a service](../how-to/derive-a-service.md) · [Invocation scope reference](../reference/scopes.md)
