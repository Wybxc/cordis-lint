# Async invocation ownership holdout

Eleven independent cases distinguish actual child-scope ownership from
ordinary promise joining and late use of a retained invocation method. The
labels in the four manifests were fixed before static analysis. The ordinary
lifecycle and primitive-guard corpora remain separate.

- **Primary.** Three genuine nested variants share the same archive. Real
  SQLite data is written to a temporary FileHandle. The host requests both
  consumer and provider retirement while release is blocked. The oracle checks
  the actual file and the order from file release through the two child
  acknowledgments and parent acknowledgment to SQLite undo. The other four
  cases cover returned native work, a same-named decoy, a gated detached
  callback, and a raw microtask.
- **Helper pair.** An own-data method alias travels through a returned async
  helper and yields the same two-child drain. Its discarded counterpart
  reaches the original fork only after acknowledgment and retirement. The late
  fork is refused and no child or file is created.
- **Leading borrow.** An actual microtask catches the rejected borrow. It
  evaluates the scoped method before calling the host to report the result.
  The primary caught microtask instead evaluates an opaque host callee before
  its argument borrows the scope.
- **Eligible source.** A closed direct registration passes an aliased method
  from a plain record through a joined async helper. Its single real child
  reads SQLite and acknowledges before the parent. The narrow source
  inspection can issue a candidate for this prefix.

The benchmark reports the native outcome, static ownership finding and source
conformance eligibility separately. A recognized framework-child fact on the
outer callback describes that fork. Native observations provide the nested
drain results. A source conformance candidate identifies a checked source
prefix for a later replay.

## Run

Run these commands from the repository root after building the workspace packages.

```sh
pnpm exec tsc -p benchmarks/corpora/async-ownership/tsconfig.json
node benchmarks/corpora/async-ownership/oracle.mjs
node benchmarks/corpora/async-ownership/oracle.mjs --traces
node benchmarks/corpora/async-ownership/compare.mjs
```

Build the historical analyzer against the same TypeScript and runtime for a
matched comparison.

```sh
baseline=$(mktemp -d)
git archive 97ceae0 packages/eslint-plugin-cordis tsconfig.base.json | tar -x -C "$baseline"
ln -s "$PWD/node_modules" "$baseline/node_modules"
ln -s "$PWD/packages/eslint-plugin-cordis/node_modules" \
  "$baseline/packages/eslint-plugin-cordis/node_modules"
node node_modules/typescript/bin/tsc \
  -p "$baseline/packages/eslint-plugin-cordis/tsconfig.json"
node benchmarks/corpora/async-ownership/compare.mjs \
  --baseline "$baseline/packages/eslint-plugin-cordis/lib/analyzer/index.js"
```

Pass `--analyzer <entry>` to compare against another built candidate. The
comparator runs the independent oracle before reading analyzer verdicts and
includes the locked source and manifest digests.

## Observed comparison

| Metric                              | Baseline | Shared ownership lowering |
| ----------------------------------- | -------: | ------------------------: |
| Satisfying cases verified           |      4/6 |                       6/6 |
| Observed violations refuted         |      0/5 |                       1/5 |
| False certifications or refutations |        0 |                         0 |
| Source conformance candidates       |        0 |                         1 |

The returned helper and eligible record helper account for the two new static
ownership findings. The definite leading borrow accounts for the new
refutation. The other late cases retain their native refusal evidence.

The manifests are byte-identical to preregistration. The formatted TypeScript
fixtures preserve each source AST and native receipt. The original primary
manifest SHA-256 is `4be07d972aa7f216cc626a43b2b03edc7786e1b54d29f71b4f10cad5f27ef5d5`.
Its preregistered TypeScript SHA-256 is
`10f72aac47db05a09a8d9c278a87cc0e245967fb4f9c40a405111ea2f010be7d`.
The comparator emits the formatted digests for every suite.
