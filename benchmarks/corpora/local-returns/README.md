# Blind returned-continuation challenge

The ten source subjects and labels were specified independently and their shapes were kept private until the synchronous returned-closure analyzer was frozen. The cohort exercises continuation identity through local factories, nested helpers, fresh return captures, record destructuring and aliases. A controlled real Cordis carrier stays pending after accepting the call. The oracle checks that the request is still incomplete while the carrier is held, that the selected registration belongs to the authored middleware, and that the carrier acknowledges before its caller. It also checks that each repeat has the exact same continuation receipt tuple and occurs before the caller acknowledgment. No runtime observations change the analyzer's verdict.

From the repository root, use the installed workspace dependencies and a local Git history containing baseline `9996920`:

```sh
pnpm build
node benchmarks/corpora/local-returns/oracle.mjs > /tmp/local-returns-runtime.json
baseline_dir=$(mktemp -d)
git archive 9996920 packages/eslint-plugin-cordis tsconfig.base.json | tar -x -C "$baseline_dir"
ln -s "$PWD/node_modules" "$baseline_dir/node_modules"
ln -s "$PWD/packages/eslint-plugin-cordis/node_modules" "$baseline_dir/packages/eslint-plugin-cordis/node_modules"
node node_modules/typescript/bin/tsc -p "$baseline_dir/packages/eslint-plugin-cordis/tsconfig.json"
node benchmarks/lifecycle-accuracy.mjs \
  --manifest benchmarks/corpora/local-returns/manifest.json --split holdout \
  --baseline "$baseline_dir/packages/eslint-plugin-cordis/lib/analyzer/index.js" \
  > /tmp/local-returns-comparison.json
```

The oracle passed all ten subjects on both Node 22.23.5 and 24.22.3. The manifest SHA-256 is `9ec0cd24e64d656c62c08cb5db5fe311c8f9ee58bac5a4efab03264d439691a3` and the authored source SHA-256 is `efaecf31181a64004e04df5cba31f4aa96b42af17b4d0e8fda52e4a1afdc1842`.

| Truth     | Analyzer               | Verified | Refuted | Unknown | Unrecognized |
| --------- | ---------------------- | -------: | ------: | ------: | -----------: |
| Satisfies | `9996920`              |        0 |       0 |       5 |            0 |
| Satisfies | Returned-closure stage |        5 |       0 |       0 |            0 |
| Violates  | `9996920`              |        0 |       0 |       5 |            0 |
| Violates  | Returned-closure stage |        0 |       3 |       2 |            0 |

`FinallyAgain` repeats inside `finally` and remained outside the static profile. `AwaitAgain` repeats after a joined child has finished. The analyzer identified the two candidate attempts and retained an open `await-settlement` premise. The controlled carrier made that premise true for the runtime execution. Each run had zero static false certifications and zero false refutations on this sample.

The measured candidate used continuation implementation blob `7751725350eb3b6a223e37efff47afce464528a2` and analyzer digest `6121a68f3cb5776be8a089b0323d84d2020256f0982571b1639372eb092d63a9`. One fresh Node 24 worker per analyzer took 354 ms baseline and 359 ms candidate, with peak RSS of 299,600 KiB and 300,624 KiB respectively. Each worker includes TypeScript program construction and analysis. This one paired run gives a reproduction reference.
