# Runtime

The lifecycle interpreter owns fibers, reservations, bindings and dependency references.
One counter allocates every fiber, provider generation and operation token. A provider retains
its reserved keys until removal. Only an active provider can open a new dependency view.

The contribution bag is per provider generation. The inverse of a put deletes the matching
token. Public observation projects live bags to slot values and erases tokens, while audit
inspection includes the full undo stack and provider identities. An inverse never sees a raw
host callback.

The queue wraps core lifecycle inputs and assigns a fiber only on admission of its FIFO head.
Optional and failure profiles select the startup and unload rules documented in
[the guarantee matrix](../guarantees/theorem-mapping.md).
