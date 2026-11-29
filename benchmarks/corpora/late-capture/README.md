# Returned lexical capture holdout

This separate cohort tests local constants initialized between creation of a
closure and return from its defining factory call. That closure is then
invoked during a second factory call with the opposite flag. The oracle
mounts each original component and checks the selected registration, exact
invocation and first work ticket, acknowledgment, terminal execution count,
and public result or exception.

The labels were fixed before analysis. Two pairs move the declaration
above or below closure creation. Other pairs transport the original
continuation through two named helper calls and an immutable alias, extract
it from a local data record, or use a same-named Boolean in the active
caller. A single-forward case checks the upper bound of one. The case that
returns before initialization has a genuine TDZ exception and no transfer.
Its label keeps it outside the successfully initialized comparison profile.

## Commands

Run these commands from the repository root after building the packages.

```sh
pnpm exec tsc -p benchmarks/corpora/late-capture/tsconfig.json
node benchmarks/corpora/late-capture/oracle.mjs
node benchmarks/corpora/late-capture/compare.mjs
```

The comparator runs that oracle before invoking the existing static lifecycle
evaluator against a projection of this manifest. The development and holdout
sets in the ordinary lifecycle benchmark are separate from this cohort.

For an exact baseline under the same runtime and compiler dependencies:

```sh
baseline=$(mktemp -d)
git archive 31670c5 packages/eslint-plugin-cordis tsconfig.base.json | tar -x -C "$baseline"
ln -s "$PWD/node_modules" "$baseline/node_modules"
ln -s "$PWD/packages/eslint-plugin-cordis/node_modules" \
  "$baseline/packages/eslint-plugin-cordis/node_modules"
node node_modules/typescript/bin/tsc \
  -p "$baseline/packages/eslint-plugin-cordis/tsconfig.json"
node benchmarks/corpora/late-capture/compare.mjs \
  --baseline "$baseline/packages/eslint-plugin-cordis/lib/analyzer/index.js"
```

Pass `--analyzer <entry>` to choose a separate built candidate. The comparison
prints the frozen source and manifest SHA-256, both analyzer fingerprints,
analysis time and peak process memory, and the native and static outcome per case.

## Observed comparison

| Metric                      | Baseline | Late-capture repair |
| --------------------------- | -------: | ------------------: |
| Safe cases verified         |      2/6 |                 6/6 |
| Observed violations refuted |      1/5 |                 5/5 |
| False certifications        |        0 |                   0 |
| False refutations           |        0 |                   0 |

All eight changes resolve prior unknowns. The out-of-profile TDZ case
remains unknown. The same cases and runtime receipts were observed on Node
22.23.5 and 24.22.3.

The preregistered manifest is byte-identical. Formatting the TypeScript
source preserved its full AST and native observations. The preregistered
source SHA-256 was
`2671857149ad8fc768fb84be3496924a8b681448ee613cd0844b9400ec34116e`
and the formatted source SHA-256 is
`c3fe277ac1c81bce80661db432d7c59c3164b0495584d716cb3137fe27f06515`.
