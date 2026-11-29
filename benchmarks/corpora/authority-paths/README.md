# Authority paths and ownership evaluation

This separate holdout challenges how the analyzer identifies one lifecycle authority through local own fields, destructuring, lexical shadowing, and cross-module callable aliases. Seventeen subjects were fixed and labeled independently before either analyzer was queried. The same authored mutable-host case exercises two actual policies. The original lifecycle and application corpora are unchanged.

## Reproduce

Build the workspace and run the following from the repository root. The baseline command uses an existing local Git object. Installed workspace dependencies and the current Cordis Safe runtime are shared by both analyzers. The oracle uses direct in-process dispatch and temporary local files. It uses no external network or credentials.

```sh
pnpm build
node benchmarks/corpora/authority-paths/oracle.mjs > /tmp/authority-paths-runtime.json
baseline_dir=$(mktemp -d)
git archive f4533c0 packages/eslint-plugin-cordis tsconfig.base.json | tar -x -C "$baseline_dir"
ln -s "$PWD/node_modules" "$baseline_dir/node_modules"
ln -s "$PWD/packages/eslint-plugin-cordis/node_modules" "$baseline_dir/packages/eslint-plugin-cordis/node_modules"
node node_modules/typescript/bin/tsc -p "$baseline_dir/packages/eslint-plugin-cordis/tsconfig.json"
node benchmarks/corpora/authority-paths/compare.mjs \
  --baseline "$baseline_dir/packages/eslint-plugin-cordis/lib/analyzer/index.js" \
  > /tmp/authority-paths-comparison.json
```

The comparator runs the oracle before analyzer workers. It checks the common manifest and exact case ID, truth, source digest, and subject line for every result. Use `--analyzer` for an alternative compiled candidate and `--samples` to change the default of three independent workers per version. Worker time covers construction of the TypeScript program and analysis. Peak RSS includes the worker's complete process. Runtime observation and baseline compilation are outside these measurements.

## Native labels

- The continuation cases execute the actual selected middleware and compare its registration token, invocation, before-ack forward attempts and carrier response. Variants preserve the direct program's lifecycle behavior while redirecting the capability through a re-exported callable alias, one or more owned fields, or lexical shadowing. Copy controls distinguish a property overwritten by a harmless preview from a property retaining the real continuation. In each violating run, one carrier dispatch succeeds and the runtime refuses the second attempt. Refusal is an observation of the source attempt.
- The exported `configured` object is intentionally mutable. With a one-call host implementation the same authored middleware satisfies the property. With a two-call implementation it violates it. Its independent label is contract-dependent. Neither observed policy establishes the other.
- The file cases compare direct acquisition, a joined cross-module wrapper, and a nested own-field scope alias using real temporary `FileHandle`s. The runtime reserves, acquires, uses and releases each exact managed ticket before acknowledgment. A separate control discards the return promise from a genuine `scope.acquire`; the runtime still owns it, delays acknowledgment and closes the file. An ordinary same-named `acquire` creates no managed reservation. Awaiting its promise joins the resource normally. Dropping its promise leaves a physical file descriptor open after the selected callback acknowledges and its owner fully retires. The oracle then resumes and cleans up that deliberately unowned task.

The Node 22.23.5 and 24.22.3 oracle results agree across 18 executions. Manifest SHA-256 is `3f0eb528a17e87df35c1f45b5857f693a730e4028d3daec28a78d663f4953a91`. Authored program SHA-256 is `6e4cde2de343746b2879222219b17026499ba19f7dc3c0ff88c9ace7c1076e73`. The oracle reports the remaining module digests. Positive labels use the finite source paths and the documented host and driver behavior. Runtime witnesses supply concrete outcomes on those inputs.

## Comparison with `f4533c0`

| Truth              | Analyzer              | Verified | Refuted | Unknown | Unrecognized |
| ------------------ | --------------------- | -------: | ------: | ------: | -----------: |
| Satisfies          | Baseline              |        4 |       0 |       4 |            2 |
| Satisfies          | Access-path candidate |        5 |       0 |       3 |            2 |
| Violates           | Baseline              |        0 |       1 |       4 |            1 |
| Violates           | Access-path candidate |        0 |       2 |       3 |            1 |
| Contract-dependent | Both, each            |        0 |       0 |       1 |            0 |

The local own-field/destructuring pair accounts for the observed gains. The candidate verifies the single-use path and refutes the repeat path. Imported single-use continuation was already verified. Imported repeat still has an open opaque-evaluation premise. Nested shadowing and copied-field paths remain outside the current profile. The nested record FileHandle acquisition is recognized as Unknown. The joined imported FileHandle case and both ordinary raw-method cases have no matching async-work obligation. The static false-certification and false-refutation counts are both zero on this sample. Recognition remained 14/17.

The changed case forwards the registered middleware's continuation through
two names for the same fresh record.

```ts
const envelope = { next }
const current = envelope
const { next: forward } = current
return forward()
```

The repeat case calls `void forward()` before `return envelope.next()`.
Both access paths reach the same token. The native trace records both
attempts even though Cordis refuses the second.
[Authored middleware and controls](programs.ts)

The candidate analyzer digest was
`26c2abbe9b29913491c1fb02c71fd2a542314c8886dba87f254e705311a229a5`.
Both Node versions reported the same two verdict changes. In the seven-worker
Node 24 repeat, baseline and candidate median program-construction and analysis
times were 323 ms and 333 ms. Median peak RSS was 308,432 KiB and 310,640 KiB.
The initial three-worker run measured 350 ms and 469 ms on Node 24, and
394 ms and 426 ms on Node 22. A separate seven-worker comparison against
the immediate pre-refactor commit `995a16f` recorded 332 ms and 329 ms.
These timings describe this fixture on one development machine.
They leave performance on larger projects open.
