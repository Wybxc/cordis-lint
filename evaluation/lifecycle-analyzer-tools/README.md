# External analyzer fit experiment

The Cordis baseline is `f79a1c0e343cbbb45adf5b6855a52ae731161cbd`. Concrete runs use Node `24.22.3`.

## Reading a result

The labels in the probes are the test oracle. The concrete runs independently check expected counters and the Cordis invocation and child-scope receipts. Jelly and TAJS outputs are compared at the labeled call sites where available. An abstract extra edge means loss of target precision on that fixture. A concrete target missing at its delivery site means the graph did not describe that delivery. Verified requires evidence covering all relevant executions. Refuted requires a concrete violating execution.

## Jelly

Jelly 0.13.0 collects points-to facts, calls and access paths. The authors describe intentional soundness gaps and treat Node's standard library as unknown. The TypeScript resolver uses project configuration. The probe shows that the default def-use option filters local assignments. The underlying solver is flow-insensitive. [Pinned Jelly source](https://github.com/cs-au-dk/jelly/tree/62e60eb4fd5b991c5bf4cfc992f018984f560ea4), [TypeScript resolver](https://github.com/cs-au-dk/jelly/blob/62e60eb4fd5b991c5bf4cfc992f018984f560ea4/src/typescript/moduleresolver.ts)

| Probe                                                      | Concrete behavior                                                       | Jelly default                                                                                                                      |
| ---------------------------------------------------------- | ----------------------------------------------------------------------- | ---------------------------------------------------------------------------------------------------------------------------------- |
| Local variable alias, object literal access, destructuring | Each calls `resume`                                                     | Singleton target at all three sites                                                                                                |
| Imported helper returns captured object capability         | Both uses invoke the same closure and then `resume`                     | Both closure edges and its `resume` edge                                                                                           |
| Variable overwrite before call                             | Only `current`                                                          | Only `current`. Disabling def-use also includes `stale`                                                                            |
| Property overwrite before call                             | Only `current`                                                          | Both `current` and `stale`, with or without def-use                                                                                |
| Local explicit registration/dispatch model                 | Calls supplied callback                                                 | Finds the callback at the local dispatcher                                                                                         |
| Node EventEmitter                                          | `emit` runs listener once, `on` registers                               | Listener incoming edge from `on`. The actual `emit` site lacks a listener edge                                                     |
| Actual Cordis named callback and nested scope              | `runtime.bind(...).deliver` admits handler, which forks one local scope | Handler and child edges originate at `ctx.use(...).deliver` and `withScope`. Both corresponding runtime dispatch edges are missing |

Approximate interpretation produced the same observed edges on the small TS probe. Native EventEmitter had no error or warning. With the NodeNext project configuration and a complete in-tree copy of the actual Cordis package, the Cordis run analyzed 44 modules and 888 functions, with 292 warnings, no analysis errors, about 478 ms of analysis time and 148 MB reported by Jelly. These single-run diagnostics indicate the scale of this probe.

In the ordinary Cordis analyzer with the exact installed package identity, the named fixture produced 3 Verified and 8 Unknown. The arrow variant has identical concrete dispatch/local-scope receipts and adds one Verified `async-work-ownership` result for the handler. The other checks retain their original verdicts. This is a concrete coverage and composition target for shared source/contract abstractions.

### Follow-up on the callback transformation

The Cordis analyzer now evaluates directly registered ordinary function expressions
at an authenticated framework entry. The named and arrow probes each report 4
Verified and 8 Unknown, including the same conditional framework-child obligation.
The entry analysis checks parameter positions and preserves its uncertainty around
recursive self use, dynamic lexical access and unsupported aliases.
[Regression with runtime invocation receipts](../../packages/eslint-plugin-cordis/test/async-ownership.test.mjs)

## TAJS

TAJS 0.25 is archived in favor of Jelly. The authors document partial language and native models and an optional Babel transform. [Pinned TAJS source](https://github.com/cs-au-dk/TAJS/tree/3bdf55a411d6fc278fce9a6b4198b104a07a7852)

The local handwritten ES5 adaptation shares the controlled counters and identities. The Node run checks exact totals `7 / 0 / 2`. TAJS finds the aliases, field loads, local closures and explicit application-level registration/dispatch. Its identity assertions establish that both overwritten variable and overwritten field now contain `current`. It cannot establish the exact totals, representing both nonzero counters as `UIntPos`. The first exact-count assertion fails with the same abstract value under default and `-determinacy`. The successful concrete run establishes that this abstract assertion failure reflects insufficient precision on the probe.

The separate CommonJS probe, using the documented `-nodejs` mode plus an architecture-matched executable, finds both call sites into the imported closure and that closure's call to `resume`. Its exact count of two becomes `UIntPos` as well. The real EventEmitter case returns one delivery on Node, while TAJS Node mode stops at loading the builtin `events` module. The actual Cordis TypeScript input gives a parse error with the default parser.

## Gillian and JaVerT

Gillian-JS targets ECMAScript 5. An official checksum-verified LAB-2026 macOS ARM64 binary with Z3 5.4.1 ran the local field/closure/callback probe. The fixture models the immediate registration contract with local ES5 code. [Gillian source](https://github.com/GillianPlatform/Gillian/tree/9f4297c6fc9b4abb8f92d74308bb543bf392f642), [official release](https://github.com/GillianPlatform/Gillian/releases/tag/release/LAB-2026)

The positive case calls the aliased closure once on either symbolic branch. `wpst` succeeded. The mutation duplicates the same continuation call only on input zero. `wpst` returned a failing path with `#gen__0 = 0` and assertion `2 <= 1`. The independent Node control observed counts `[1, 1]` for the positive case and `[2, 1]` for the mutation at inputs 0 and 5. The modern Cordis TypeScript input produced a compile error. The symbolic result supports use as a witness comparator on a checked finite fragment with explicit host contracts.

The standalone JaVerT 2.0 repository directs users to Gillian-JS. JaVerT.Click supports symbolic event handling and asynchronous programs under its modeled browser APIs. Applying its approach to Cordis would require a source translation and new trusted contracts for Node and Cordis lifecycle behavior. [Archived JaVerT 2.0](https://github.com/javert2/JaVerT2.0/tree/df0c17b5bebe5a04c06dc60309d251a68917a89b), [JaVerT.Click paper](https://vtss.doc.ic.ac.uk/publications/Sampaio2022Trusted.pdf)

## Named ESM forwarding

The [second reproducer](esm-forward-fit.tar.gz) compares explicit forwarding
through a named barrel and a destructured own field. It includes a real
Cordis SQLite provider and a reduced identity control. In the real
provider only one of two requests creates a child. On the reduced
control the same emitted JavaScript produces two additional result
edges in Jelly, while TAJS resolves both result sites precisely.
The archive contains the source, scoring scripts and commands, with
SHA-256 `44695c5e0e3c49d4df3b1a2dcd54b06a5467c4a5dde739230cde50dac6894878`.
[Detailed interpretation](../../docs/research/lifecycle-analyzer-tool-fit.md#named-forwarding-and-same-shaped-targets)

## Reproduction

The [probe and result archive](fit-f79a1c0.tar.gz) contains the exact source
inputs, tool scripts and recorded outputs. It includes no tool distributions.
Its SHA-256 is `645e46479fbc49f57054b28c511036d0a4c1cf736cf9c2c09f419c8d80c13410`.

```sh
mkdir -p /tmp/cordis-analyzer-fit
tar -xzf evaluation/lifecycle-analyzer-tools/fit-f79a1c0.tar.gz -C /tmp/cordis-analyzer-fit
cd /tmp/cordis-analyzer-fit
mkdir -p results
```

Place the analysis tools and the probe directory under a disposable parent directory.
Build the pinned Cordis checkout and set `CORDIS_REPO` to its absolute path.
Use a physical package copy for the external analyzer so it stays inside the probe project.

```sh
mkdir -p probes/node_modules/cordis-safe
cp "$CORDIS_REPO/packages/cordis-safe/package.json" probes/node_modules/cordis-safe/
cp -R "$CORDIS_REPO/packages/cordis-safe/lib" probes/node_modules/cordis-safe/
node probes/value-flow.ts
node probes/cordis.ts
node probes/cordis-arrow.ts
node -e 'const a=require("node:assert/strict"); globalThis.TAJS_assertEquals=a.equal; require("./probes/tajs-closed.js"); require("./probes/tajs-modules.cjs");'
```

Jelly uses its official source lock. Run `npm ci --ignore-scripts` and `npm run build` from the Jelly checkout. The outputs below use a physical Cordis package copy in `probes/node_modules/cordis-safe`, so Jelly can follow dependencies within its base directory.

```sh
node jelly/lib/main.js -b probes -j results/value-flow.default.json --warnings-unsupported probes/value-flow.ts
node jelly/lib/main.js -b probes -j results/value-flow.no-def-use.json --no-def-use --warnings-unsupported probes/value-flow.ts
node jelly/lib/main.js -b probes -j results/value-flow.approx.json --approx --warnings-unsupported probes/value-flow.ts
node jelly/lib/main.js -b probes -j results/cordis.whole.json --warnings-unsupported probes/cordis.ts
python3 probes/score-jelly.py results/value-flow.default.json
python3 probes/score-jelly.py results/cordis.whole.json
```

The Cordis analyzer authenticates the installed package identity. Use a second
probe directory with the same source and a link to the runtime in the pinned checkout.
The baseline JSON records all obligations and source spans.

```sh
mkdir -p probes-baseline/node_modules
cp probes/cordis.ts probes/cordis-arrow.ts probes/tsconfig*.json probes-baseline/
ln -s "$CORDIS_REPO/packages/cordis-safe" probes-baseline/node_modules/cordis-safe
node "$CORDIS_REPO/packages/eslint-plugin-cordis/bin/cordis-lint.mjs" check --effects --project probes-baseline/tsconfig.json --format json
node "$CORDIS_REPO/packages/eslint-plugin-cordis/bin/cordis-lint.mjs" check --effects --project probes-baseline/tsconfig-arrow.json --format json
```

Clone TAJS and initialize its pinned submodules. `build-tajs.sh` uses the same source encoding and JAR classpath as the upstream Ant compile target. Used Temurin OpenJDK `8.0.512+9` image `eclipse-temurin@sha256:238468a6b1e411e775bf264e639189a938eb0e887f16a2dea027c854c616b4f1`. The local `tajs/tajs.properties` sets `node = /work/node-linux-arm64` to the Linux ARM64 Node 22.14.0 binary for this machine. Use a matching Node executable for another architecture.

```sh
docker run --rm -v "$PWD:/work" -w /work eclipse-temurin@sha256:238468a6b1e411e775bf264e639189a938eb0e887f16a2dea027c854c616b4f1 sh build-tajs.sh
docker run --rm -v "$PWD:/work" -w /work eclipse-temurin@sha256:238468a6b1e411e775bf264e639189a938eb0e887f16a2dea027c854c616b4f1 sh run-tajs.sh -callgraph ../probes/tajs-identity.js
docker run --rm -v "$PWD:/work" -w /work eclipse-temurin@sha256:238468a6b1e411e775bf264e639189a938eb0e887f16a2dea027c854c616b4f1 sh run-tajs.sh -determinacy ../probes/tajs-closed.js
docker run --rm -v "$PWD:/work" -w /work eclipse-temurin@sha256:238468a6b1e411e775bf264e639189a938eb0e887f16a2dea027c854c616b4f1 sh run-tajs.sh -nodejs -callgraph ../probes/tajs-module-graph.cjs
```

The exact-count `-determinacy` run is the expected unsuccessful proof attempt. The identity and CommonJS graph probes exit successfully under the stated configuration. Substitute `-nodejs -callgraph ../probes/tajs-native.cjs` to reproduce the missing native module.

Use the `gillian-js` binary from the LAB-2026 release and its published checksum. The macOS ARM64 archive has SHA-256 `f81b878d79720b7017dfe91d0d3be80720b7760583c5cb2ac9ad4fde4315a35d`.

```sh
node probes/verify-gillian-node.mjs
Z3_EXEC="$(command -v z3)" gillian-js wpst probes/gillian-affine-safe.js
Z3_EXEC="$(command -v z3)" gillian-js wpst probes/gillian-affine-bad.js
Z3_EXEC="$(command -v z3)" gillian-js compile probes/cordis.ts
```

The expected statuses are 0, 1, and 2 for the three Gillian commands.

## Proposed reuse

Keep Jelly as a pinned, opt-in candidate graph and precision comparison. It can suggest targets, field paths and cyclic slices to inspect. The success of def-use filtering on overwrites is evidence for modeling local SSA/definitions separately from the heap. TAJS demonstrates the additional precision available from strong updates in a verified singleton object abstraction. Require coverage evidence for lifecycle safety, with any dynamic gaps still explicit.

Use genuine Cordis definition provenance to introduce the registered activation and call phases into the shared analysis. Framework entry seeds carry an exact owner/authority origin and explicit possible execution schedules. Keep upper alias/capture/ownership facts separate from business-value precision. Derive each Verified result from the complete relevant graph or a guarded abstraction. Only report a definite semantic bug when the program can reproduce a violating source execution, including its target identity and phase. Supply an explicit unknown dependency when dynamic calls, host behavior or escaped channels can bypass the modeled graph.
