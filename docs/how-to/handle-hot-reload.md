# Handle hot reload

Keep the instance handle returned by `runtime.install`. From the host, call
`runtime.restart(handle)` to replace that instance's generation with the same
configuration. To install a different configuration, retire the old handle
and install a new instance.

A request admitted before retirement keeps its dependencies until it settles.
Fresh requests may see an unavailable route while the old provider drains or
the replacement starts. Map an unavailable route to the appropriate response
at your host boundary. [HTTP adapter](../../examples/lifecycle-effects/app.ts)

Run the restart test against the notes application.

```sh
node --test --test-name-pattern 'keeps SQLite open across restart' \
  tests/integration/lifecycle-effects.test.mjs
```

The test pauses a request after it reads database generation 1, requests a
restart, and sends a fresh request. The old connection stays open until the
paused call finishes on generation 1. Afterwards the next request sees
generation 2 and reads the same stored note.
[Restart scenario and barriers](../../tests/integration/lifecycle-effects.test.mjs)

If a request needs to start its own retirement, call
`runtime.requestDispose(handle)` and let the host await
`runtime.dispose(handle)`. Awaiting teardown from work the runtime needs to
drain creates a circular wait. Keep a separate shutdown or restart completion
path at the host. [Runtime reference](../reference/runtime.md)
