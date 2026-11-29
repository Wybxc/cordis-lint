# Realms

`defineRealm(name, { imports? })` creates an immutable, opaque service
selection domain. The name is for diagnostics. Two Realms with the same name
are distinct. The runtime uses a default Realm for plain root declarations
and host operations without a Realm option.

One component definition may be admitted in several Realms. The same
protocol can have independently selected exports in each Realm. Within
a Realm, instances contributing to a service's public lane are ranked
together. An import can make several Realms resolve the same physical lane.

## Imports and exact authority

| Field     | Meaning                                                                           |
| --------- | --------------------------------------------------------------------------------- |
| `service` | The base service reference for the import.                                        |
| `from`    | An existing source Realm.                                                         |
| `allow`   | An optional list of exact service and projection references the importer may use. |

A Realm can import a service once. Reimporting a service through another
Realm retains its original physical lane. Omitting `allow` inherits the
source grant. An explicit list can only narrow that grant. Two separately
created projections are distinct authorities, even if their member masks
are equal.

A Realm cannot export a protocol that it imports. It can stage its own
private provision of the same protocol. A provider operation uses
`scope.self(Service)` for that owned provision and
`scope.use(ImportedProjection)` for a declared captured import. The two
bindings retain distinct lanes and generation holds.

Private dependencies declared with `local` resolve through ancestry.
Children inherit their parent's Realm and captured globals.

## Placements

A `RealmPlacement` is `{ component, realm }`. Include placements in
`createLifecycleRuntime({ roots })`. Pass the same Realm through
`runtime.install(component, config, { realm })`.
The host also passes it to `runtime.bind`, `dispatch`, `dispatchCallback`
or `emit` to resolve that Realm's public services.

## Incremental admission

`runtime.admit({ realm, roots })` appends a host batch of root definitions.
All proposed roots and their reachable children are checked against the
prospective catalog. This includes the effect of a new provider on already
admitted required and optional dependencies. Invalid definitions, import
authority violations and cycles reject the batch as a whole.

Admission changes the available definitions. Install an admitted component
to start an instance. Accepted definitions remain in the catalog when their
instances are disposed. A newly installed provider can change future
selection. Already-admitted calls retain their captured generation.

## Trace identities

With lifecycle or chronological tracing enabled, use the original references
to query an already-issued numeric identity.

| Probe                                     | Meaning                                                |
| ----------------------------------------- | ------------------------------------------------------ |
| `{ kind: 'realm', realm }`                | The Realm identity.                                    |
| `{ kind: 'placement', realm, component }` | The component definition's placement in the Realm.     |
| `{ kind: 'lane', realm, service }`        | The physical lane owned by the Realm for that service. |

Use the physical owning Realm when querying an imported lane. These probes
return `undefined` if the runtime has yet to record the identity. Identity allocation and trace consumption are separate operations.
[Agent Harness example](../../examples/agent-harness)
