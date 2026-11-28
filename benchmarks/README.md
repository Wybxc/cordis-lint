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
direct runtime registers through a named `callback` member and dispatches through `runtime.bind`. Validation dispatches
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
| Four-route lifecycle cycle |                  11.81 µs |             61.20 µs |
| Sequential dispatch        |                  1.877 µs |             0.094 µs |

The native result uses Cordis `4.0.0-rc.13` for lifecycle and the unpinned map adapter
for dispatch. The script reports every sample mean and verifies the resulting behavior.

## Ordered middleware

```sh
node benchmarks/effects.mjs middleware 250 5000 7
```

Each of four paths uses an offset layer and a terminal handler. The native
adapter sorts the same coordinate snapshots, detects ties, permits one
continuation per layer, and withdraws registrations through `ctx.effect`.
Measurements are sequential and taken with a stable provider. The direct
runtime holds the admitted frames and drains their nested work. Paired HTTP
retirement is exercised separately. [HTTP and SQLite regression](../tests/integration/ordered-continuation-evidence.test.mjs)

The same machine and Node 24.22.3 produced these median sample means.

| Workload                           | Direct Cordis Safe median | Native Cordis median |
| ---------------------------------- | ------------------------: | -------------------: |
| Eight-registration lifecycle cycle |                  18.07 µs |             94.34 µs |
| Sequential two-layer dispatch      |                  3.711 µs |             0.250 µs |

## Realm Agent Harness

Build the workspace and run the paired harness. The first argument sets the number of
samples per point. The second sets the unrelated Realm counts.

```sh
pnpm build
node examples/agent-harness/realm-benchmark.ts 7 0,32,96
```

Each sample uses one Alpha and one Beta tenant alongside the requested number of live
unrelated Realms. Each unrelated Realm has one independent status provider and one owned
callback. The native adapter uses isolated Cordis contexts, exact withdrawal and explicit
joins for accepted work. Both engines check fresh fallback, independent Beta results,
and one physical close of the held file. Samples alternate engine order.

The script disables tracing and reports each sample mean, median and range in
microseconds. Each sample measures 1,500 no-I/O status calls, 28 real file and SQLite
turns, and five plugin retirement cycles. Install and idle stop are separate intervals.
Retirement to fresh traffic includes a directory observation and one full fallback
turn. Each drain clock starts immediately before the old request's gate opens.
Startup, admission and the time spent holding that gate fall outside the measurements.

On Apple M4 with Node 24.22.3 and native Cordis 4.0.0-rc.13, a seven-sample run compared
the acknowledgement-path change with commit `588315e` using the same benchmark
sources. These are medians of batch means.

| Unrelated Realms | No-I/O status before → after | File and SQLite turn before → after |
| ---------------- | ---------------------------: | ----------------------------------: |
| 0                |               4.58 → 1.71 µs |                        335 → 291 µs |
| 32               |               6.85 → 1.83 µs |                        363 → 310 µs |
| 96               |              11.55 → 2.51 µs |                        411 → 336 µs |

At 96 unrelated Realms the matched native adapter's file and SQLite median moved from
251 to 231 µs between the two processes. That variation limits comparisons of
end-to-end I/O costs. The no-I/O result was consistent across runs with reversed Realm
order. The pilot did not establish a stable improvement in idle retirement or old
tool drain. These measurements cover the stated workload on one machine.

## TypeScript effect analysis

Run the analyzer against the same real TypeScript project as the compiler-only
baseline. The optional arguments set the sample count and the number of warmed
queries per sample.

```sh
pnpm build
node benchmarks/analyzer.mjs
node benchmarks/analyzer.mjs 5 100
```

`freshProcess` measures full subprocess time for `tsc --noEmit` and
`cordis-lint check --effects --format json` with the same workspace TypeScript.
These samples include Node startup and CLI output and share operating-system
caches. The benchmark alternates tool order between samples.

`freshProgram` separates configuration, Program creation and TypeScript
diagnostics from a first effect audit on that newly checked Program. Both run
inside one already started process. `reusedProgram` measures repeated TypeScript
diagnostic queries and warm effect-cache hits with the same Program. The warm
results are means of batched queries and are a measure of lookup overhead.

The benchmark checks both TypeScript diagnostics and effect-audit coverage. The
effect audit records runtime obligations, so an unknown verdict can be expected.
The script records the actual verdict and has no timing thresholds.

On Apple M4 with Node 24.22.3 and TypeScript 5.9.3, a five-sample run recognized
9 components and 69 obligations across two source files. It reported `Unknown` with zero
refusals. The median measurements were as follows.

| Measurement                                                  |    Median |
| ------------------------------------------------------------ | --------: |
| Fresh process, `tsc --noEmit`                                | 292.15 ms |
| Fresh process, `check --effects`                             | 438.85 ms |
| In-process TypeScript configuration, Program and diagnostics | 146.42 ms |
| First effect analysis after diagnostics                      |   4.30 ms |
| Reused Program diagnostic query                              |  13.25 µs |
| Reused Program cached effect query                           |   1.02 µs |
