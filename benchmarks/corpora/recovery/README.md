# Independent route recovery cohort

The four labels come from source review and real runtime observations. They form
a separate cohort from the fixed lifecycle analyzer corpus.

A route satisfies **settled route recovery** when it serves again after a
dependency replacement settles without an explicit reinstall of the route
consumer. In these cases a valid request reaches the same logical route under a
live consumer with its dependencies restored and no competing route owner. A
temporary 404 during retirement is allowed. The explicit native plugin remount
establishes a successful baseline before the measured dependency replacement.

## Oracles

- The published-program pair runs the existing DSH settings comparison.
  The native host loads the original `dsh-free-search@0.9.82` release. On
  `systemPrompt` replacement the plugin stays Active, and Describe changes
  from HTTP 200 to 404. The managed host replaces its logical profile provider,
  waits for a real held write, and serves the committed settings on a fresh
  generation. The two schedules exercise the same route recovery contract
  in separate hosts. The comparison supplies observed HTTP statuses and
  managed generation IDs in the report.
- The report C2 pair runs one exact native Cordis and managed integration test.
  The native branch receives the same context on dependency restart and loses
  its route. The managed branch records a fresh provision and registration
  token, then serves the replacement handler. The runner reports the relevant
  assertion locations after checking the test source digest and a passing
  test result.

These are application recovery and registration-ownership cases. The report
keeps the published plugin and the controlled report reproduction in separate
strata, because the two negatives illustrate the same mechanism. The pinned
schedules provide runtime evidence for the stated observables. Formal
certification would additionally require a source-to-model argument and the
applicable theorem premises.

## Reproduce

Use Node 24 and build `cordis-safe` from the repository root.

```sh
pnpm --filter cordis-safe build
node benchmarks/corpora/recovery/oracle.mjs --report-only
npm --prefix examples/dsh-free-search-settings/fixture ci --ignore-scripts --legacy-peer-deps
node benchmarks/corpora/recovery/oracle.mjs
```

The published fixture runs in a temporary profile with loopback networking.
It uses `sandbox-exec` on macOS and user/network namespaces with `unshare` and
`ip` on Linux. The launcher uses its existing controls for credentials,
cache, telemetry, and network access. The `--report-only` run explicitly
marks the published pair as skipped.

The manifest pins the npm lock integrity, installed version and license, the
shipped JavaScript SHA-256, the source revision, and the host package versions.
The original MIT-licensed source remains in the external package. If the
report oracle's digest changes, review its assertions against the labels
before updating the pin.
