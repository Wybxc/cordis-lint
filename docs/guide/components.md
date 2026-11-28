# Components and services

An admitted plan is a set of component definitions. Each definition declares required service
keys, reserved provision keys and a finite startup program. The last instruction can be
`fail`; reaching the end activates the fiber. Each successful path must provide every reserved
key exactly once.

`provide` opens one generation of a service. `put` contributes immutable JSON to one slot.
It may use a declared requirement or a service that the same program already provided.
The highest priority among a slot's contributions determines the value. Equal top payloads
agree. Different top payloads give `conflict`. The provider's initial value is the fallback
when the slot has no live contribution.

An `optional` declaration adds services if they are active when loading begins. A variant
matches an exact set of visible optional keys. The base program handles unlisted sets.
If optional presence changes, the current episode unwinds and starts a new variant.

`spawn` adds a startup child. A `reactions` map admits runtime children when the parent
is active. A reaction can name one child component or use
`{ cases: { payload: 'component' } }` to select a child from finite payload values.
Any required agent entry is part of the child's committed view. Parent retirement drains
the child, and provider retirement waits for the child to release its view.
