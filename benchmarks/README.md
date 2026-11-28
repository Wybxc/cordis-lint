# Direct lifecycle benchmark

Build the workspace and run the comparison with the exact native Cordis dependency
from `examples/existing-cordis`.

```sh
pnpm build
node benchmarks/effects.mjs
node benchmarks/effects.mjs 250 5000 7
```

The optional arguments are lifecycle cycles per sample, dispatch calls per sample,
and sample count. The script checks all four routes before and after lifecycle
samples, then checks the result checksum for each dispatch sample.

Both engines start with a live provider. Each lifecycle cycle installs a plugin,
registers four paths using the same async callback, and disposes the plugin. Native
Cordis declares injection and owns each registration through `ctx.effect`. The
native dispatcher uses a map and checks registration identity during removal. The
direct runtime uses its public lifecycle and registry APIs. Validation dispatches
are outside the measured lifecycle interval.

The dispatch comparison uses an already-installed plugin and measures sequential,
awaited calls. It excludes network, SQLite, and process startup. The direct runtime
uses its normal invocation scopes. The native adapter has no request-draining
mechanism, and neither workload unloads a plugin with an in-flight call. Compare
these timings for the measured workload only.

The report gives the Node, OS, architecture and CPU, warm-up sizes, individual
sample means, and their median and 95th percentile. Engine order alternates between
samples. There are no timing thresholds.

## Recorded run

The default command on Apple M4, macOS arm64, and Node 24.22.3 used seven samples.
Each sample ran 250 four-route lifecycle cycles or 5,000 dispatches.

| Workload                   | Direct Cordis Safe median | Native Cordis median |
| -------------------------- | ------------------------: | -------------------: |
| Four-route lifecycle cycle |                   6.94 µs |             64.37 µs |
| Sequential dispatch        |                   1.11 µs |             0.088 µs |

The native result uses Cordis `4.0.0-rc.13` for lifecycle and the unpinned map adapter
for dispatch. The script reports every sample mean and verifies the resulting behavior.
