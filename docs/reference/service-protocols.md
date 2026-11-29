# Service protocols

`defineService(name, members)` creates an opaque service reference from an
exact descriptor table. `defineProtocol` is an alias. Member names are
nonempty and `then` is reserved. Use a literal table or `satisfies` to preserve
specific keys. Optional members, index signatures and conditional member tables
cannot describe a precise facade.

`extendProtocol(Base, name, extraMembers)` retains the base member definitions
and creates a new service identity. It rejects duplicate member names.
Declare and provide the new reference where you use the extended protocol.

## Members and facades

In the table, `keys` means the positional arguments declared in a member's
`Keys` tuple. An empty tuple gives a member without positional keys.

| Descriptor                                                | Provider implementation                                                                         | Activation facade                      | Invocation and host facades                            |
| --------------------------------------------------------- | ----------------------------------------------------------------------------------------------- | -------------------------------------- | ------------------------------------------------------ |
| `operation<Signature>()`                                  | Function of the declared signature or a scoped implementation for a Promise-returning signature |                                        | Invocation facade calls the method                     |
| `callback<Keys, Input, Output>(options?)`                 |                                                                                                 | `member(...keys, handler)`             | `member(...keys, input)` selects and calls one handler |
| `multicast<Payload>()`                                    |                                                                                                 | `member(listener)`                     | `member(payload)` delivers to eligible listeners       |
| `executable<Keys, Input, Output>(orderedContinuations())` |                                                                                                 | `member(...keys, order, handler)`      | `member(...keys, input)` runs an ordered chain         |
| `priorityRegister<Keys, Value>()`                         |                                                                                                 | `member(...keys, { value, priority })` | `member(...keys)` reads a ranked value                 |
| `multiset<Keys, Value>()`                                 |                                                                                                 | `member(...keys, value)`               | `member(...keys)` reads counts                         |
| `published<Value>()`                                      | Immutable JSON value                                                                            |                                        | Read through `startup.read` in a startup job           |

`ctx.provide(Service, implementation)` supplies the declared operations and
published fields. For protocols containing only managed members, use
`ctx.provide(Service)`. Each managed member has runtime-owned storage in
the provider generation. The activation facade registers effects in that
storage and attributes each registration or contribution to its activating
owner.

Use `ProviderOf<S>` for provider fields, `OperationsOf<S>` for operational
methods, and `ActivationOf<S>`, `InvocationOf<S>`, `HostOf<S>` and
`StartupOf<S>` for the corresponding facade types. See [scopes](scopes.md)
for how a facade is obtained and how long it remains usable. The host facade
exposes managed dispatch and observation members.

## Keys and callback namespaces

A callback's default key is its tuple of domain arguments. A synchronous
projector passed as `callback({ key: project })` can return a structural key
or a `{ key, priority }` registration descriptor. Keep the projector
deterministic and free of side effects. Priorities are nonnegative safe
integers and default to `0`. Each callback has its own namespace by default.
Pass the same `callbackNamespace<Input, Output>(name)` to the `namespace`
option of callbacks with matching input and output types to make their
registrations compete in one namespace.

Structural keys accept strings, finite numbers, booleans, bigints, null,
dense nested tuples and tokens from `defineIdentityKey(name)`. Arrays compare
structurally, `-0` and `0` are equal, and identity tokens compare by reference.
Insertion captures the canonical key even if the caller later mutates an
array. Cycles, sparse arrays, accessor-bearing arrays, proxies and nonfinite
numbers are rejected.

## Callback selection and discovery

A selected callback receives `(input, scope)`. The runtime ranks only the
registrations whose owner, registry, captured providers and their ancestry
can be pinned. Dispatch returns `{ kind: 'value', value }` for the unique
highest-priority eligible registration, `{ kind: 'conflict' }` for a tie,
or `{ kind: 'absent' }` when there is no eligible registration. Host calls
also return `absent` for a missing public provider and `conflict` for a
provider tie. A handler failure rejects the call.

`catalogedCallback<Keys, Input, Output, Metadata>()` returns a `callback`
descriptor and an `entries` descriptor. Give each descriptor its own member
name in the same protocol. Register the handler with
`member(...keys, { value, handle })`. The runtime snapshots `value` as JSON.
Calling the entries member with no arguments returns a multiset of metadata
from eligible registrations in that private callback namespace. Discovery
and dispatch use the same eligibility test. A lifecycle change between
the two calls can change the answer.

## Multicast and ordered execution

A multicast listener receives `(payload, scope)`. The runtime admits the
eligible listeners as one batch before running their bodies. Bodies start
in subscription order and their asynchronous work may overlap. Delivery
returns `{ kind: 'delivered', fulfilled, rejected }` after all admitted
listeners settle. The rejection list follows subscription order. A listener
failure leaves the other deliveries intact. A missing provider or empty delivery returns `absent`. A provider tie
returns `conflict`. Repeated subscriptions
are independently owned effects.

An executable member accepts an order descriptor `{ key, priority? }`.
Higher priorities run first. At equal priorities, the runtime compares
string order keys in UTF-16 order. Duplicate pairs among eligible layers produce a conflict.
Each layer receives `(input, next, scope)` and returns a dispatch result.
`next()` forwards the input. `next(replacement)` sends a replacement.
Each continuation can be used once during its owning invocation. The runtime
admits the chain before running its first body, joins admitted downstream work
and releases the unused reservations when a layer short-circuits. An empty
chain or tail returns `absent`.

## Contribution observations

A priority register resolves the highest-priority contributions. Equal JSON
values at the top coalesce. Different values at the top produce `conflict`.
An empty register returns `absent`. A multiset groups equal contributions into
`{ value, count }` records, ordered by canonical JSON text. A multiset with an
active provider and no eligible contribution returns `{ kind: 'value', value: [] }`.
Missing and tied providers return `absent` and `conflict` before member lookup.

Contribution values and catalog metadata are finite JSON data. The runtime
makes detached, deeply frozen copies. Reads observe the currently eligible
contributions in the selected generation. Withdrawal removes the exact
contribution, so removing an override can reveal the previous value.

## Member projections

`select(Service, { activate, invoke, startup })` returns an opaque access
reference to the same physical service. Each option takes an exact list of
member names present on that phase's facade. An omitted phase grants no
members for that phase. Use the exact projection reference in the component
declaration and at the point of use. `runtime.bind(Projection)` offers the
invocation grant as a host facade.

`ProjectionActivation`, `ProjectionInvocation`, `ProjectionStartup` and
`ProjectionHost` expose the narrowed types. Separate projections can read
and register on one physical generation. Members that explicitly share a
callback namespace share their underlying registry. See
[Realm imports](realms.md#imports-and-exact-authority) for exporting a selected
access reference across Realms.

## Derived operations

`ctx.derive(input, Output, build)` stages a service that builds and publishes
operation tables from live priority-register observations. The input is
`{ service, member, keys }` or a nonempty tuple of such coordinates. Declare
each exact source as a dependency with invocation permission for the named
member. The providers must be present when the derivation enrolls. Declare the
output in `provides` or `exports`. Its protocol must consist of asynchronous
business operations.

The scalar builder receives `{ revision, observation }`. The tuple builder
receives `{ revision, observations }` with the input order and a single
revision across all coordinates. One visibility cut advances the revision
once when eligible contribution identities change. Replacing a contribution
with an equal value or returning to an earlier value still advances the
revision. `DerivationScope.acquire` admits sequential leases for the draft,
with a fresh acquisition budget per attempt.

Only the current revision can publish. A failed attempt leaves the last
successful table available and records a derivation failure. A method call
before the first successful publication rejects. An admitted call holds its
table through completion. Use [`withPublication`](scopes.md#publication-scopes)
when a block of work must use one table across several operations.
[HTTP and SQLite example](../../examples/lifecycle-effects) ·
[Agent Harness example](../../examples/agent-harness)

## Compatibility constructors

`defineOperationalService` with `method` descriptors, `defineRegistryService`,
`defineCallbackService` and `defineEventService` remain available. The host
uses `dispatch`, `dispatchCallback` or `emit` for the corresponding legacy
routing APIs. Legacy callback methods can share a namespace through
`inCallbackNamespace`. Raw registry calls use a separate namespace.
See [runtime](runtime.md#host-service-access).
