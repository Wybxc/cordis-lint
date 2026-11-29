# Derive a service from changing inputs

When a service owns an index or another resource that depends on changing managed values, give its builds to a derivation.

Use `ctx.derive(source, Output, build)` for a single priority-register coordinate.
Pass a nonempty tuple of coordinates when the artifact needs several inputs. The builder then
receives one revision and a typed `observations` tuple in declaration order. Declare each source
as a dependency and the output in `provides` or `exports`. A projected source needs invocation
rights to its named member. Each source provider must be present at enrollment. An empty
or tied register in an enrolled provider gives that slot an `absent` or `conflict` observation.

```ts
const Policy = defineService('policy', { version: priorityRegister<[string], string>() })
const Sections = defineService('prompt sections', { text: priorityRegister<[], string>() })
const Index = defineService('derived index', { get: operation<(id: string) => Promise<string>>() })
const PolicyReader = select(Policy, { invoke: ['version'] })

const BuildIndex = defineComponent(
  { name: 'index builder', requires: [PolicyReader, Sections], exports: [Index], maxEffects: 2 },
  (ctx) => {
    ctx.derive(
      [
        { service: PolicyReader, member: 'version', keys: ['global'] },
        { service: Sections, member: 'text', keys: [] },
      ],
      Index,
      async ({ observations: [policy, sections] }, attempt) => {
        if (policy.kind !== 'value' || sections.kind !== 'value') {
          throw new Error('An index needs a selected policy and sections')
        }
        const snapshot = await attempt.acquire({
          acquire: (signal) => openPolicySnapshot(policy.value, signal),
          release: (owned) => owned.close(),
        })
        const index = await attempt.acquire({
          acquire: (signal) => openIndex(snapshot, sections.value, signal),
          release: (owned) => owned.close(),
        })
        return {
          async get(id) {
            return index.get(id)
          },
        }
      },
    )
  },
)
```

A visibility cut that changes eligible contribution identities advances the revision once.
This includes replacement by an equal value and withdrawal back to an earlier value. For a tuple,
the runtime reads all slots from the same cut before advancing the revision. Repeated coordinates
retain their declared positions. Separate derivations can publish at different times, so keep
inputs needed by the same artifact in one derivation. The builder gets immutable input and can
acquire leases in sequence. Await each acquisition before starting
the next. Each attempt gets its own `maxEffects` acquisition budget from the component declaration.
A new revision can prepare while an obsolete driver is still returning. Only the current revision
can publish its whole operation table. The runtime requests cancellation for the old attempt and
compensates any late acquisition.

A fresh call uses the latest successful table. A current failure leaves that table available and
appears as `derivationFailures` on the owning instance in `runtime.inspect()`. Before the first
successful publication the output method rejects. An admitted operation holds the table it
selected until it settles. Retiring the owner stops new admission and waits for calls and
outstanding drafts before completing teardown. `runtime.settle()` waits for the current build
when the owner is active. `runtime.drainRetired()` gives the host a barrier for current lifecycle
work and outstanding obsolete drafts. Calls on the publication that is still serving can
continue. If that publication retires while the barrier is pending, it becomes part of the
work the barrier waits for. Eventual drain depends on the admitted calls and resource drivers
settling. Check `cleanupFailures` for failed external releases.

Use `runtime.requestDispose(handle)` from a business callback to start retirement synchronously.
An admitted callback can finish with its captured services after requesting teardown. The host
can wait for that handle with `runtime.dispose(handle)`. Lifecycle waits are rejected in managed
business bodies and awaited release drivers, where waiting for work held by the callback could
deadlock. Ordinary abort notifications can reenter the existing routing and disposal operations.

An output protocol contains asynchronous business operations. Returned operations can retain the
leases from their build. The acquisition scope closes when preparation returns and drains any
admitted acquisition. A late result is held for compensation. Retirement waits for the selected
table's calls and releases its leases in reverse order. A release failure is reported and the
remaining leases are still processed.

## Keep several operations on one publication

Use `withPublication` inside a business callback when its methods must share one derived
operation table. Pass the same service reference or invocation projection declared by the
component.

```ts
const ReportReader = select(Report, { invoke: ['summary', 'details'] })

// In a handler with ReportReader declared as a dependency.
return scope.withPublication(ReportReader, async (report) => {
  const summary = await report.summary(id)
  const details = await report.details(id)
  return { summary, details }
})
```

Admission requires a current derived publication and a grant to at least one of its operations.
The callback receives a frozen facade with just those methods. It selects the table once.
Even if a replacement publishes between the two calls, both methods use the retained table.
Fresh leases select the new table. When the body finishes or is cancelled, its facade closes.
The runtime waits for every operation admitted by the body before releasing the table, even
if the body dropped a returned promise. A copied method is valid only in its owning
publication callback.

Ordinary `scope.use` retains the component generation and selects a publication for each
operation. The explicit lease adds consistency of the selected operation table. Other
contribution reads and application data transactions follow their own contracts.
[SQLite publication lease acceptance](../../tests/integration/publication-lease.test.mjs)

Hosts can enable `traceChronological` to audit a revision against the owned data at its actual
visibility cut. Read the ordered batches through `runtime.takeChronologicalTrace()` at the host
boundary. The trace includes canonical data values.
[Prompt publication integration](../../tests/integration/prompt-publication.test.mjs) ·
[Grouped HTTP and SQLite integration](../../tests/integration/grouped-observation.test.mjs) ·
[Readiness and retirement integration](../../tests/integration/grouped-settlement.test.mjs)

[Generation and publication consistency](../explanation/generation-pinning.md)
