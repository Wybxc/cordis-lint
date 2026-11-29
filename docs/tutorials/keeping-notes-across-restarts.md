# Restart a live service

We can now replace a storage provider, and we know why it should publish only
after preparation is finished. There is one harder problem: what if someone is
already using the old provider when the host asks to replace it?

By the end of this lesson, you should be able to explain generation pinning and
draining, and distinguish them from a guarantee of continuous availability.

## A request that outlives its provider's availability

Imagine a preview command that reads the notebook, performs a slow computation,
then reads the notebook again. While it is paused, the host restarts storage.

If the runtime immediately closes the old database, the second read can use a
closed connection. If the runtime silently switches the preview to another
connection, the two reads no longer use the same bound provider. If the runtime
keeps admitting new work to the retiring provider indefinitely, it may never
be able to close it.

Cordis separates **availability for new work** from **lifetime of resources
retained by admitted work**. Every activation produces a **generation**. An
admitted call holds the generations it is bound to. Retiring a generation
removes its availability for new work, but releases its resources only after
its admitted work and other holds have drained. A restart can then activate a
replacement generation.

```mermaid
sequenceDiagram
    participant H as Host
    participant P as Preview call
    participant O as Old storage
    participant N as New storage
    H->>P: Start preview
    P->>O: First read
    Note over P,O: Old generation held
    H->>O: Request restart / retire
    Note over H,O: New list request is absent
    P->>O: Second read
    P-->>H: Finish preview
    Note over O: Drain and close old connection
    H->>N: Replacement opens and publishes
    H->>N: Later request
```

The diagram is a timeline of this lesson's restart, not a claim that all
lifecycle changes must cause a gap. In this experiment new `list` requests
cannot be admitted during the gap. Generation pinning is also not a database
transaction or a promise that mutable data remains unchanged between reads.

## Inspect the held request

The [restart checkpoint](../../examples/notebook-tutorial/07-restart-with-a-held-read.ts)
uses SQLite with the asynchronous preparation you learned in the last lesson.
Its preview component contains the following code:

```ts
const entered = Promise.withResolvers<void>()
const resume = Promise.withResolvers<void>()
const Preview = defineComponent({ name: 'held preview', requires: [Commands, Notes] }, (ctx) => {
  ctx.use(Commands).run('preview', async (_, scope) => {
    const notes = scope.use(Notes)
    const before = notes.list()
    entered.resolve()
    await resume.promise
    const after = notes.list()
    return before.join(', ') + ' -> ' + after.join(', ')
  })
})
```

The `entered` promise tells the host that the preview has finished its first
read. The `resume` promise holds the preview between its reads. These are
experimental controls, not a special Cordis synchronization mechanism. The
`notes` facade stays inside the invocation that owns it and represents the
call's captured storage binding.

The host then follows this order:

1. Start `preview` and wait until it reaches its pause.
2. Call `runtime.restart(storage)` without awaiting its promise yet.
3. Try a fresh `list` request and observe the connection log.
4. Resolve `resume`, allowing the admitted preview to finish.
5. Wait for restart and retirement work, then call `list` again.

Do not await restart before step 4. The old generation cannot drain while the
preview is waiting for a signal only the host can send. The complete checkpoint
uses a `finally` block to release the gate and clean up even if an experiment
fails.

## Run and interpret the trace

```sh
node examples/notebook-tutorial/07-restart-with-a-held-read.ts
```

```text
New request during restart {"kind":"absent"}
While the old preview waits {"drained":false,"connections":["open 1"]}
Admitted preview {"kind":"value","value":"Before restart -> Before restart"}
After restart {"kind":"value","value":"Before restart"}
Connections ["open 1","close 1","open 2"]
```

The old connection was still open while the preview held it. No new `list`
handler was available during retirement. Once the held call finished, the old
connection could close and the replacement could publish. The two generations
use the same database file; the saved note is business data and survives.
The checkpoint prints the final log before its `finally` block closes the
second connection.

| Thing                       | What happens during this restart?                           |
| --------------------------- | ----------------------------------------------------------- |
| Storage installation handle | The host uses the same handle to request restart            |
| Old generation              | Retired for new work, retained while admitted work holds it |
| Old connection              | Remains open until cleanup is safe                          |
| Admitted preview            | Uses its captured generation until it finishes              |
| New generation              | Publishes after replacement preparation                     |
| Saved row                   | Remains in the SQLite file                                  |

The runtime cannot force a stalled external driver or handler to finish. Use
cancellation-aware operations and bounded business work. A cancellation signal
requests cooperation; release still waits for admitted work and cleanup to
settle. Lifecycle waits such as `dispose`, `restart` settlement, and
`drainRetired` belong at the host, not inside a callback that might itself hold
up the retirement.

**Exercise.** Draw this timeline without looking at the diagram. Mark when the
old provider stops accepting new work, when the old connection closes, and
when the new provider starts accepting requests. Then modify a copy of the
checkpoint to release the preview _before_ requesting restart. Predict which
line in the observed trace will differ. The point is to reason about holds,
not to memorize promise scheduling.

[Handle hot reload](../how-to/handle-hot-reload.md) · [Runtime reference](../reference/runtime.md)

[Next: Restrict capabilities](restricting-capabilities.md)
