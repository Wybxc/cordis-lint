# Cancel an installation in DSH Windows MCP

Cancelling an install should stop future attempts as well as the one that
has started. The published `dsh-windows-mcp@0.2.11` updater can start a child
after cancellation in two situations. A mirror probe can finish late, or a
cancelled child can exit and trigger a retry on the next mirror.

The comparison runs the published JavaScript and a Cordis Safe migration
of the installation loop. Both profiles use the same local Node worker.
An offline mirror probe controls when a response arrives, and a local
publication callback records the selected version and mirror. The test
executes on macOS and Linux and uses temporary state.

| Scenario                                 | Published updater                                                    | Cordis Safe migration                                                     |
| ---------------------------------------- | -------------------------------------------------------------------- | ------------------------------------------------------------------------- |
| Cancel while the mirror probe is pending | Starts a child after the probe returns                               | Waits for the probe to settle and starts no child                         |
| Cancel with the first child running      | Returns while the child is still alive, then retries after it closes | Joins the child's release and skips the retry                             |
| Retry after an ordinary failure          |                                                                      | Releases the first child, then tries the second mirror and publishes once |

The migrated installation loop uses an admitted callback. Each mirror
attempt owns a `ProcessResource` inside `withScope`. On cancellation, the
scope closes to new work and the existing attempt waits for its release.
The loop checks the signal after the probe and after joining each attempt.
A probe that never settles can delay acknowledgment. The installation
policy and host publication callback remain application responsibilities.

## Run the comparison

Use Node 22 or 24. From the repository root:

```sh
pnpm build
npm --prefix examples/dsh-windows-mcp/fixture ci --ignore-scripts
npm --prefix examples/dsh-windows-mcp/fixture test
```

The fixture verifies the published module hashes. The standard integration
tests run the managed example, and `pnpm verify` replays its three traces.
The reference decision accepts the same resource reservation before the
first signal and refuses it once the call is revoked. It also refuses an
unreserved fulfillment and early acknowledgment while the child lease is
being released.

The static baseline recovers calls between the published updater's
probe, cancellation, and mirror attempts. CL4005 identifies both selected
resumption paths in the original source. A same-record guard in the loop
blocks both paths in the source comparison and in the physical controls.
The timing and physical close observations come from the separate runtime
comparison. On the managed
source, the pinned Jelly coverage audit confirms the driver factory,
managed acquisition, and private lease transfer. Other obligations in
the program remain open.
[Static comparison](../../evaluation/jelly-lifecycle/README.md#published-dsh-windows-mcp-baseline) ·
[Managed installer](fixture/managed-updater.ts) ·
[Published npm version](https://www.npmjs.com/package/dsh-windows-mcp/v/0.2.11)
