# Native FileHandle release ownership

This independent cohort measures whether the caller joins release of the exact selected Node FileHandle. Its seven subjects and truth labels were frozen before the release analyzer was queried. It executes ten actual calls using Node FileHandles and a selected Cordis route. The earlier native acquisition and work-ownership corpora stay unchanged.

## Reproduce

From the repository root, build the workspaces and run the oracle and comparison. Both analyzers use the same installed runtime and TypeScript packages. The `36cd256` baseline comes from a local Git object.

```sh
pnpm build
node benchmarks/corpora/native-file-release/oracle.mjs > /tmp/native-file-release-runtime.json
baseline_dir=$(mktemp -d)
git archive 36cd256 packages/eslint-plugin-cordis tsconfig.base.json | tar -x -C "$baseline_dir"
ln -s "$PWD/node_modules" "$baseline_dir/node_modules"
ln -s "$PWD/packages/eslint-plugin-cordis/node_modules" "$baseline_dir/packages/eslint-plugin-cordis/node_modules"
node node_modules/typescript/bin/tsc -p "$baseline_dir/packages/eslint-plugin-cordis/tsconfig.json"
node benchmarks/corpora/native-file-release/compare.mjs \
  --baseline "$baseline_dir/packages/eslint-plugin-cordis/lib/analyzer/index.js" \
  > /tmp/native-file-release-comparison.json
```

The comparator runs the oracle first and scores only `native-file-release` at the preselected authored operation. It preserves the conditional premises and compares all four verdict columns. Static measurements cover TypeScript program creation and analysis in a separate worker, with its peak RSS. Runtime observation and the historical analyzer build are outside those measurements.

## What the oracle observes

- The exact aliased close awaits a real in-flight read and closes selected ordinal 1 before acknowledgment. The companion `void close` calls the same native method but returns while the read still holds the physical descriptor. The oracle observes the selected owner finish, then the eventual physical close.
- Closing a different genuine FileHandle closes ordinal 2 while the selected ordinal 1 stays physically open. The two descriptors refer to different files. The finally control closes ordinal 1 on both the normal return and the thrown body. With the otherwise similar unguarded sequence, a thrown body bypasses close.
- The same host release hook is run with two actual policies. One fulfills after closing the exact FileHandle. The other rejects before native close, and the descriptor remains open after acknowledgment and owner retirement. This is an external promise contract. It does not simulate a kernel `close` failure.
- In the managed control, the actual acquisition, read and held release are attributed to the same resource ticket. The separate retirement request cannot finish while the release gate remains held. Native close and managed release acknowledgment both precede retirement.

A local Node Inspector session authenticates the position-preserving fixture source and reads the actual FileHandle from the fixture's authored allocation and close sites. The oracle checks the physical descriptor against the device and inode of its expected temporary file. The original object's debugger reference permits cleanup of deliberately leaked controls only after all observations. The fixture never hands that object to the test for normal cleanup. Source truth assumes real Node intrinsics, the specified body/host outcomes, exclusive ownership of the opened descriptors and progress of the explicitly controlled gates.

All ten executions agreed on Node 22.23.5 and 24.22.3. The manifest SHA-256 is `b99e9611ad745c29b2de3c4bedd74a1d946ac4c79c22ec4fc13d94148e5ee0d0`, and the fixture source SHA-256 is `6d00cb9b10975614c559284c7fd8eb8733f835ce921e39085a7e1623255869fa`. The `36cd256` baseline has no matching release obligation at the seven exact subjects. It can still analyze acquisition completion separately.

## Reference comparison with `36cd256`

| Truth              | Analyzer  | Verified | Refuted | Unknown | Unrecognized |
| ------------------ | --------- | -------: | ------: | ------: | -----------: |
| Satisfies          | Baseline  |        0 |       0 |       0 |            3 |
| Satisfies          | Candidate |        0 |       0 |       2 |            1 |
| Violates           | Baseline  |        0 |       0 |       0 |            3 |
| Violates           | Candidate |        0 |       0 |       3 |            0 |
| Contract-dependent | Baseline  |        0 |       0 |       0 |            1 |
| Contract-dependent | Candidate |        0 |       0 |       1 |            0 |

The candidate recognizes all six explicitly selected raw allocation sites and reports unresolved release at the first host observation callback. The callback receives a numeric descriptor for the physical probe. A general host callback could throw or operate on that descriptor, so these observed fixture runs do not clear the source-level uncertainty. The managed control remains Unrecognized for the separate release property, even though its runtime lease is recorded. The exact candidate digest was `e184494adf0ce68e6b2b1b5f3b57428d901aa6a1953ed01f916e93a90a6c24a9`. One paired Node 24 run recorded 282 and 280 ms for the baseline and candidate workers, with peak RSS of 296,800 and 297,920 KiB. The paired Node 22 run recorded 351 and 343 ms, with peak RSS of 222,656 and 222,928 KiB. Both workers used TypeScript 5.9.3. The Node 22 and 24 runs used the same compiled analyzer snapshot and agreed on all outcomes. These are individual development-machine observations.

The previous native work corpus remains a separate regression. Its `split-release` subject still reports joined acquisition while release is Unknown. No release verification is inferred from joining acquisition.

A separate [matched source and runtime regression](../../../packages/eslint-plugin-cordis/test/native-file-release.test.mjs)
exercises a private file lease with declared borrowing operations. It checks
the inferred release parameter, the reported close identity, and the actual
sequence from acquisition through release to the selected call's acknowledgment.
The source controls also cover a close targeting a second handle and a
finally block bypassed by a potentially throwing prefix.
