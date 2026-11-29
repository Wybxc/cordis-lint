# Native file work ownership

This independent nine-subject cohort compares actual Node `FileHandle` work under a selected Cordis callback. It was authored and frozen before querying the analyzer. The earlier `authority-paths` raw-file case remains a regression and is outside this sample.

## Reproduce

Build with the installed workspace dependencies and run from the repository root. The baseline uses the local Git object `3c46f73` and the same runtime as the candidate.

```sh
pnpm build
node benchmarks/corpora/native-file-work/oracle.mjs > /tmp/native-file-work-runtime.json
baseline_dir=$(mktemp -d)
git archive 3c46f73 packages/eslint-plugin-cordis tsconfig.base.json | tar -x -C "$baseline_dir"
ln -s "$PWD/node_modules" "$baseline_dir/node_modules"
ln -s "$PWD/packages/eslint-plugin-cordis/node_modules" "$baseline_dir/packages/eslint-plugin-cordis/node_modules"
node node_modules/typescript/bin/tsc -p "$baseline_dir/packages/eslint-plugin-cordis/tsconfig.json"
node benchmarks/corpora/native-file-work/compare.mjs \
  --baseline "$baseline_dir/packages/eslint-plugin-cordis/lib/analyzer/index.js" \
  > /tmp/native-file-work-comparison.json
```

The comparison runs the native oracle before the analyzers and validates the exact subject IDs, source positions, digests and truth labels. It derives the exact subject column from the frozen source text. At the external handoff, the nested native job and the outer host call get separate results, even though both start on line 101. Pass `--analyzer` to run a separately built candidate. Source reports preserve Verified, Refuted, Unknown and Unrecognized as distinct outcomes. The report records TypeScript program and analysis time and peak worker RSS. The temporary-file runs are outside the analysis measurements.

## Independent evidence

- The direct dropped allocation, the dropped re-exported callable and the unrelated record return leave the actual file open after the selected callback acknowledges and its owner fully retires. Each test then permits actual reading and closes the file during teardown.
- Returning the exact native job directly or from an own record holds the caller through actual open, read and a separately blocked cleanup. An independently requested retirement cannot finish until release. The managed-discard control has the same physical boundary, with an exact runtime reserve, acquisition, claim and release even though source discards the framework-owned promise.
- A same-name `.open` decoy only produces a preview. It allocates no physical file and issues no managed resource receipt. The same external handoff call is separately run with an exact promise-forwarding policy and with a policy that returns an unrelated fulfillment. The external case retains its contract-dependent label.
- The split-release control joins the allocation and read but detaches close. It observes a live file after acknowledgment and owner retirement. Its label is out of scope for the acquisition-completion score and serves as a check that the experiment distinguishes allocation from release.

The trace checks the selected ownership token, call pins, acknowledgment and final owner teardown. Two independent physical barriers let the oracle distinguish the file remaining open during read from the file remaining open during cleanup. No persistent files, external credentials or network are involved. The Node 22.23.5 and 24.22.3 runs agree on all ten executions.

Frozen SHA-256 values are `9ff6a1ca56a49f00fcc3536edcda762e84736ed00076f8d628e00b05fd034ccd` for `manifest.json`, `4b03e2be32f3ee2bea875602cb05cf34cb645da55c9c699b2da25086913e1b84` for `programs.ts`, and `b43ca0deb94422ff1005b07c4f0d3e9930a5319d56b323e987195bbb1dd3dd2d` for `native.ts`.

## Reference comparison

| Truth              | Analyzer  | Verified | Refuted | Unknown | Unrecognized |
| ------------------ | --------- | -------: | ------: | ------: | -----------: |
| Satisfies          | `3c46f73` |        1 |       0 |       0 |            3 |
| Satisfies          | Candidate |        3 |       0 |       0 |            1 |
| Violates           | `3c46f73` |        0 |       0 |       0 |            3 |
| Violates           | Candidate |        0 |       3 |       0 |            0 |
| Contract-dependent | `3c46f73` |        0 |       0 |       0 |            1 |
| Contract-dependent | Candidate |        0 |       0 |       1 |            0 |

The candidate refutes the dropped direct allocation and re-exported job.
It verifies both direct return and return through an own field. Returning
an unrelated field through `Promise.resolve` drops the native job and
carries the standard Promise intrinsic premise. The same-name preview
produces no native finding and receives no affirmative verification credit.
The outer host handoff already had an Unknown contract at `101:14` in the
baseline. The native job at `101:22` separately becomes Unknown because the
host controls its completion. The split-release subject is outside the
scored property. The sample had no wrong-direction decisions.

The two record cases differ in the value returned to the invocation owner.

```ts
const saved = { completion: nativeArchive(work), summary: 'queued' }
return saved.completion
```

The detached variant uses `return Promise.resolve(saved.summary)`.

The candidate digest was
`e0f161012b3979e7822290e54566d2f3dfcd42ea0f651abb05514b4a0b66ff61`.
Both Node versions recorded the same verdict changes. In the single measured
worker per configuration, baseline and candidate program construction and
analysis times were 280 ms and 286 ms on Node 24, and 353 ms and 357 ms on
Node 22. Peak RSS was 296,432 and 298,464 KiB on Node 24, and 222,704 and
222,464 KiB on Node 22. These are measurements on this project, with
TypeScript 5.9.3.
