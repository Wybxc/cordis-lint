# Lifecycle properties and evidence

The analyzer API exposes a catalog of application properties, the Runtime
contracts they rely on, and a classifier for obligations the analyzer already
emits. Each classification retains the original obligation and its evidence.
The ESLint and CLI policy continues to decide how to present findings and when a
check fails.

| Responsibility        | Question                                                     | Example                                                                                                                         |
| --------------------- | ------------------------------------------------------------ | ------------------------------------------------------------------------------------------------------------------------------- |
| Bug finding           | Can application work or authority escape its owner?          | A raw scheduler retains invocation authority after the synchronous handler returns.                                             |
| Admission safety      | Does the application respect a Runtime guard?                | An admitted ordered handler attempts its granted continuation at most once on every covered path.                               |
| Theorem certification | Does the application supply the premises of a named theorem? | A finite assembly supplies structural bounds, total provisions, rank and capture evidence with a checked relation to execution. |

Runtime ownership supplies a premise when analysis identifies an authentic
framework entry. For example, a successful call to `scope.withScope` makes the
child part of its parent's managed work. The analyzer can establish that an
exact source call site uses this authority. The child body, its host effects
and its termination each require their own evidence. Likewise, a continuation
is redeemable at most once at runtime. The source property counts attempts,
including those the Runtime refuses.

## Read the classified obligations

```ts
import {
  classifyLifecycleObligation,
  lifecyclePropertyCatalog,
  lifecycleFrameworkContracts,
} from 'eslint-plugin-cordis/analyzer'

const classified = report.obligations.map(classifyLifecycleObligation)
for (const item of classified) {
  const { quantifier, contracts } = lifecyclePropertyCatalog[item.property]
  console.log(item.property, item.claim, item.obligation.verdict, quantifier)
  for (const contract of contracts) {
    console.log(lifecycleFrameworkContracts[contract].entry)
  }
}
```

`claim` identifies the scope of the evidence. `admitted-handler-paths` describes a
source proof conditional on invocation. `admitted-handler-witness` gives a
witness within the recorded source and framework premises. These results leave
deployment reachability open. `admitted-framework-work-at-site` records
successful admission as a condition. `source-joined-work-at-site` describes the
identified source computation under its own reported assumptions. A
`source-profile-exclusion` records a front-end refusal to check a plan
expression. A `finite-declaration` claim records an actual model check.
An `activation-return-witness` records a native Promise returned at activation
entry. Global `Promise.resolve()` uses the explicit standard Promise intrinsics
premise. A TypeScript thenable annotation or cast on an unresolved expression
leaves its JavaScript return value open.

Scoped assembly is a theorem-certification target. The
`inspectEffectsAssembly` source result may supply a candidate catalog.
Certification of an assembly and its execution also requires the matching
runtime evidence and named Rocq checks.
[Scoped premises and theorem mapping](../guarantees/theorem-mapping.md)

## Prioritize Unknown results

| Reason                 | What to investigate                                                                                                 |
| ---------------------- | ------------------------------------------------------------------------------------------------------------------- |
| `analysis-limitation`  | A needed inference or analysis budget.                                                                              |
| `precision-limitation` | A distinction lost in abstract values, aliases or paths.                                                            |
| `missing-contract`     | An application, driver or host specification. The evidence may identify `host-completion` or `borrow-no-retention`. |
| `outside-profile`      | The selected analyzer profile and the program features it covers.                                                   |
| `unattributed`         | The raw evidence and the reason the analyzer left the property open.                                                |

The classifier uses a reason from the solver when present. An evidence record
with an open premise can remain unattributed when the report does not establish
which reason applies.

In an evaluation, choose properties and label program subjects independently
of analyzer output. A recognized subject can have an Unknown obligation. An
unrecognized subject has no matching obligation and belongs in a separate
coverage column. Count the application property at its labeled site and scope.
Keep runtime guarantees and independently checked executions as separate
evidence.
[Evaluation design](lifecycle-analysis-design.md)
