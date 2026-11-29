# Contribution algebras

Suppose two plugins offer a note-length policy. Saving the latest number would lose the base policy when the override goes away. Cordis Safe keeps both contributions and observes them according to the service member's rules. Every registration also has a token for precise withdrawal, even if two contributions carry equal data.

| Observation          | Rule                                                                                                                                             |
| -------------------- | ------------------------------------------------------------------------------------------------------------------------------------------------ |
| Callback at a key    | Dispatch to the unique highest-priority eligible registration. A tie returns a conflict.                                                         |
| Multicast            | Admit the eligible subscriptions and deliver to each. One failure leaves the others able to run.                                                 |
| Priority register    | Read the maximum-priority value. Equal top values agree. Unequal top values conflict.                                                            |
| Multiset             | Observe the counts of equal values.                                                                                                              |
| Ordered continuation | Order layers by priority and stable key. A duplicate coordinate conflicts.                                                                       |
| Cataloged callback   | Read metadata from the same owned entries that supply dispatch candidates. Catalog membership and winning a dispatch are different observations. |

Structural keys determine which contributions occupy the same position. A callback's domain parameters form its default tuple key, and member identity separates it from other callbacks. A projector can choose a domain equivalence such as normalized paths. Data equivalence still belongs to the member's algebra. Two functions at the same key remain independent executable contributions. [Service protocol reference](../reference/service-protocols.md)

Registration and exact withdrawal can be independent even when execution has observable order. A middleware chain can produce a different response after changing its layer order. Rocq's composition results require the service operations and observations to satisfy their stated premises, including independence where the model needs it. Custom projectors, arbitrary code and host effects require their own evidence. [Formal guarantees](formal-guarantees.md) · [Write middleware](../how-to/write-middleware.md)
