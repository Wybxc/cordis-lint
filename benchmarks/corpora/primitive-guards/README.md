# Primitive guards in ordered continuations

This separate development cohort exercises 14 original callbacks registered
through the public ordered pipeline. Its labels and behavioral matrix were
fixed before comparing the analyzers. This cohort has its own manifest and
is evaluated separately from the ordinary lifecycle corpus.

The closed cases use actual runtime type guards or closed Boolean state.
They exercise signed zero, unordered NaN, infinities, overlapping and
disjoint comparisons, lazy RHS evaluation and an own field changed after
initialization. The variant rows record reversed operand order, immutable
aliasing, use of a saved Boolean predicate and inline runtime checks.
The external-value cases distinguish one captured getter result from two
independent reads. The erased number assertion has a separate
contract-dependent label. Its comparisons are exclusive for real numbers,
and a changing `Symbol.toPrimitive` can drive both attempts.

For every row the oracle checks 23 actual ECMAScript inputs. It mounts the
same original components and authenticates the admitted owner and ticket
using the runtime trace. A duplicate has one terminal entry and a matching
refusal before acknowledgment. The oracle also checks signed-zero and NaN
behavior, exceptions, accessor counts and whether type guards prevent
coercion. Source reasoning supplies the positive labels. The runtime
samples exercise 322 controlled deployments and witness the negative
labels on their stated inputs.

## Run

From the repository root:

```sh
pnpm build
pnpm exec tsc -p benchmarks/corpora/primitive-guards/tsconfig.json
node benchmarks/corpora/primitive-guards/oracle.mjs
node benchmarks/lifecycle-accuracy.mjs \
  --manifest benchmarks/corpora/primitive-guards/manifest.json
```

For the same-runtime comparison, build the historical analyzer into a
temporary directory with the current dependency links, then pass its
entry to the existing evaluator.

```sh
baseline=$(mktemp -d)
git archive 877ea35 packages/eslint-plugin-cordis tsconfig.base.json | tar -x -C "$baseline"
ln -s "$PWD/node_modules" "$baseline/node_modules"
ln -s "$PWD/packages/eslint-plugin-cordis/node_modules" \
  "$baseline/packages/eslint-plugin-cordis/node_modules"
node node_modules/typescript/bin/tsc \
  -p "$baseline/packages/eslint-plugin-cordis/tsconfig.json"
node benchmarks/lifecycle-accuracy.mjs \
  --manifest benchmarks/corpora/primitive-guards/manifest.json \
  --baseline "$baseline/packages/eslint-plugin-cordis/lib/analyzer/index.js"
```

The baseline and the lexical-frame repair build agreed on every case.
Both verified 6 of the 8 satisfying cases. Different numeric pivots and
the captured getter snapshot remained unknown. The 5 violations and
the contract-dependent case also remained unknown. All 14 subjects were
recognized, with zero false certifications or false refutations in
this cohort.
