# External analyzers and Cordis lifecycle analysis

Adopt a property-directed analysis over the TypeScript program and authenticated Cordis entry points. Use Jelly as an optional source of candidate edges, TAJS as a precision comparator on reduced JavaScript fragments, and Gillian as a bounded witness comparator on explicitly modeled code. A correctness result requires coverage of its source abstraction. A semantic violation requires a realizable path to a violating outcome, including the authority's identity and the conditions for reaching the relevant callback. [Analysis goals and framework contracts](lifecycle-analysis-design.md) · [First pinned experiments](../../evaluation/lifecycle-analyzer-tools)

## Internal Jelly integration

The optional integration uses Jelly's analysis entry point and reads its
solver state in a separate worker. It connects authored scope and call
arguments directly to candidate bodies with Jelly constraints. A modelled
provider call carries the provider scope in its own formal parameter.
A resource acquisition candidate leaves the runtime's returned facade
opaque and keeps release as a distinct boundary. Existing local source
checks can refine selected entries. The candidate graph has no claim
of complete coverage.

The controlled HTTP/SQLite comparison recovered three framework targets
with the model, compared with one target from unaugmented Jelly. The
refined provider result records its two guarded source paths and keeps
the broader lifetime obligation open. The Agent comparison also
exercises an imported Node file factory and exact lease compensation.
The independent finite constraint certificate can check an externally
supplied source envelope. Establishing that an authored TypeScript
projection supplies a complete envelope remains separate.
[Reproduction and measurements](../../evaluation/jelly-lifecycle/README.md) ·
[Finite coverage certificate](../../verification/rocq/JellyCoverageCertificate.v)

## Follow-up results

These runs used Cordis commit 9996920 and Node 24.22.3 on macOS ARM64. The expected outcomes come from Node assertions and concrete Cordis receipts independently of the analyzers. The tests examine particular edges and values. A separate independently labeled corpus is needed to measure accuracy and scalability. [Cordis baseline](https://github.com/Wybxc/cordis-lint/commit/9996920c8368c5123f5f31609419f2e79e6af762) · [Independent lifecycle corpus](../../benchmarks/corpora/lifecycle)

| Question                                                            | Controlled result                                                                                                                                                                                                                                                                                                                                                                                                      | Implication                                                                                                                                         |
| ------------------------------------------------------------------- | ---------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------- | --------------------------------------------------------------------------------------------------------------------------------------------------- |
| Can Jelly connect a real dispatch to a scoped provider callback?    | The in-process HTTP route returns `probe / probe` from SQLite. Node records route call 0, provider call 1 on generation 2, and local child 2. The provider pins generations 2 and 1. Jelly has no target for the complete `runtime.bind(...).get(...)` call or an incoming runtime-delivery edge to the provider body. The provider body's only incoming edge comes from its authored `ctx.implement(...)` expression. | Model registration, invocation admission, provider capture, and child ownership explicitly. Treat the listed registration edge as a search hint.    |
| Does Jelly recover ordinary source edges?                           | Both authored `relay(execute, render)` sites point to the one relay declaration. Jelly connects `begin(body)` directly to the render callback. That relation leaves out the bound `withScope` method and its parent work.                                                                                                                                                                                              | Use the graph to seed helper and callback candidates. Establish the authority-bearing callee and work relation separately.                          |
| Does a call target set determine a captured value?                  | Jelly includes the fallback and saved closure at `prior(next)` in the guarded continuation fixture. Cordis reports a verified upper bound of zero for the cached case and an admitted-body repeat violation for the duplicate case. Independent runtime runs record zero and two attempts, respectively.                                                                                                               | Track the captured defining frame and path alongside code identity.                                                                                 |
| Does stronger context sensitivity help?                             | An ES5 factory returns two closures with opposite Booleans. Node checks both values in each ordering. TAJS default widens the second observed value to `Bool` and exits 1 in both orderings. TAJS `-determinacy` accepts both assertions in both orderings.                                                                                                                                                            | The controlled result supports testing targeted context sensitivity. It provides no direct measurement of continuation or lifecycle proof coverage. |
| Does erasing types make provider code usable by a symbolic backend? | Gillian-JS LAB-2026 exits 2 on the first ESM import after Node erases TypeScript syntax. The earlier experiment ran a handwritten ES5 closure fragment and replayed a failing bounded witness independently in Node.                                                                                                                                                                                                   | The modern fixture still requires a supported source translation and explicit external contracts.                                                   |

Jelly analyzed 45 modules and 900 functions with 293 warnings and zero analysis errors on the dispatched provider entry. Its reported analysis time was 479 ms and its memory use was 170 MB without forced GC. The OS reported 355,516,416 bytes of maximum resident memory and 0.71 s wall time. These are measurements from one run. The repository's larger fixture also exercises replacement while the old SQLite generation is held, followed by release after the child, provider, and request acknowledge. The separate run recorded 151 receipts and changed provider/storage generations from 2/1 to 5/4. The static graph experiment only dispatches one request. [Provider source](../../verification/conformance/fixtures/provider-source-http.ts) · [Replacement oracle](../../verification/conformance/provider-source-http-execution.mjs) · [Guarded closure oracle](../../verification/conformance/lexical-guarded-evidence.mjs)

## Named forwarding and same-shaped targets

A follow-up sends two requests through the same Cordis HTTP route and SQLite
provider. The provider forwards two functions through a named ESM barrel,
an own field and destructuring. The real function admits a child scope and
the decoy returns without invoking the child. The Node oracle checks both
routes, their exact provider parent links, and the presence or absence of a
child.

Jelly finds all four named forwarding calls. It gives the real and decoy
result sites the same set of four possible targets, including an extra
edge from the decoy dispatch to the child body. Both host dispatch sites
have empty target sets. In a separate identity-only control, Jelly and
TAJS read the same emitted CommonJS files. Jelly reports two correct and
two extra result edges. TAJS reports the two exact edges and passes both
value assertions. This precision result applies to the identity control.
The Cordis analyzer on the pinned baseline also leaves ownership open in
the transformed provider.

The experiment supports using external graphs for candidate discovery. A
lifecycle conclusion needs the exact function and argument association at
the analyzed use, plus the Cordis contract for admission and ownership.
The shared source analysis covers explicit named ESM declarations and local
own-field aliases. A helper returning a record with a captured authority
still calls for cross-procedure field and completion analysis.
[Exact sources, scoring and commands](../../evaluation/lifecycle-analyzer-tools/esm-forward-fit.tar.gz) ·
[Tool versions and archived experiments](../../evaluation/lifecycle-analyzer-tools) ·
[Independent authority-path evaluation](../../benchmarks/corpora/authority-paths)

## Reusable mechanisms and their premises

| Primary work                                                                                                                                        | Mechanism to reuse                                                                                                                                 | Applicability                                                                                                                                                                                                                                                                                                                                                                           |
| --------------------------------------------------------------------------------------------------------------------------------------------------- | -------------------------------------------------------------------------------------------------------------------------------------------------- | --------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------- |
| Xu and Møller, _Defensive Capability Analysis for JavaScript Libraries_, ASE 2026                                                                   | Follow capability-relevant objects and report escapes when an imprecise transfer may expose them.                                                  | Its coverage theorem assumes a protected runtime that fences designated dynamic features. Cordis needs coverage premises for its own application storage, reflection, closures, and external calls. [Paper](https://cs.au.dk/~amoeller/papers/capa/paper.pdf)                                                                                                                           |
| Nielsen, Torp, and Møller, _Modular Call Graph Construction for Security Scanning of Node.js Applications_, ISSTA 2021                              | Import modular summaries and access paths when querying a cross-package helper.                                                                    | Its empirical results concern call graph accuracy and modular reuse. Jelly incorporates later methods and documents incomplete ECMAScript and Node models. [Paper](https://cs.au.dk/~amoeller/papers/jam/paper.pdf) · [Jelly source](https://github.com/cs-au-dk/jelly/tree/62e60eb4fd5b991c5bf4cfc992f018984f560ea4)                                                                   |
| Kashyap et al., _JSAI_, PLDI 2014                                                                                                                   | Reduce a product of value, pointer, and control domains. Vary heap, path, and context sensitivity.                                                 | Its soundness is relative to its JavaScript concrete semantics. TypeScript lowering and the Cordis scheduler need their own interpretations. [Paper](https://arxiv.org/abs/1403.3996)                                                                                                                                                                                                   |
| Späth et al., _Boomerang_, ECOOP 2016                                                                                                               | Query allocation sites and aliases at a selected program point and calling context. Preserve field and flow distinctions where needed.             | The implementation and transfer functions are for Java. The query interface and experiment design transfer to lexical frames and object properties. [Paper](https://drops.dagstuhl.de/entities/document/10.4230/LIPIcs.ECOOP.2016.22)                                                                                                                                                   |
| Kellogg et al., _Lightweight and Modular Resource Leak Verification_, ESEC/FSE 2021                                                                 | Combine must-call accumulation with resource aliases, ownership transfer, and fresh obligations after field updates.                               | Method accumulation can establish a release obligation. Physical acquisition and release, failure outcomes, and eventual settlement need separate Cordis contracts. [Paper](https://homes.cs.washington.edu/~mernst/pubs/resource-leak-esecfse2021.pdf)                                                                                                                                 |
| Shadab et al., _Inference of Resource Management Specifications_, OOPSLA 2023                                                                       | Infer intended ownership, alias, and discharge specifications by fixed point, then validate them.                                                  | Its Java and C# implementations infer intended annotations even when code violates them. An inferred Cordis driver contract remains conditional. [Paper](https://manu.sridharan.net/files/OOPSLA23Inference.pdf)                                                                                                                                                                        |
| Sotiropoulos and Livshits, _Static Analysis for Asynchronous JavaScript Programs_, ECOOP 2019                                                       | Represent asynchronous data flow with a callback graph and distinguish callback order and context.                                                 | Its coverage follows its ECMAScript and asynchronous models. Cordis additionally needs admission, retirement, and acknowledgment edges with exact provider identities. [Paper](https://drops.dagstuhl.de/entities/document/10.4230/LIPIcs.ECOOP.2019.8)                                                                                                                                 |
| Odersky et al., _Keeping Track of Capabilities_                                                                                                     | Track capabilities captured by function and data values separately from their shapes.                                                              | Guarantees follow from that capture calculus and its typing rules. TypeScript structural annotations and casts supply no runtime capture fact. [Paper](https://abgruszecki.github.io/publication/capturing-types/capturing-types.pdf)                                                                                                                                                   |
| Santos et al., _JaVerT 2.0_, POPL 2019, and Lööw et al., _Compositional Symbolic Execution for Correctness and Incorrectness Reasoning_, ECOOP 2024 | Use framed state, compositional symbolic summaries and bi-abduction. Gillian supplies a parameterized memory and external specification interface. | Source translation and external specifications are premises of the conclusions. The standalone JaVerT 2.0 repository directs users to Gillian-JS. [JaVerT paper](https://web.ist.utl.pt/jose.fragoso/papers/javert2.0.pdf) · [Gillian metatheory](https://drops.dagstuhl.de/entities/document/10.4230/LIPIcs.ECOOP.2024.25) · [JaVerT repository](https://github.com/javert2/JaVerT2.0) |
| O'Hearn, _Incorrectness Logic_, POPL 2020, and Zilberstein, Saliling, and Silva, _Outcome Separation Logic_, OOPSLA 2024                            | Separate allowed upper outcomes from realized lower outcomes. Reuse local state reasoning and explicit completion labels.                          | An abstract path is a search candidate. A source witness needs feasible conditions, exact binding identity, and the host behavior at the chosen entry. [Incorrectness Logic](https://discovery.ucl.ac.uk/id/eprint/10095439/1/IL.pdf) · [Outcome Separation Logic](https://www.cs.cornell.edu/~noamz/files/pubs/osl.pdf)                                                                |

## Decision and next comparisons

- **Share demand queries across properties.** Start at the authenticated entry and ask which identities can reach the targeted use, return, store, callback, or obligation transfer. Key queries by source binding, program point, and relevant call context. Distinguish a covered finite target set from open or opaque target sets. Preserve known identity, capture, ownership, and completion when business values are unknown. The TAJS result gives a concrete control for testing defining-frame precision. [Current affine checker](../../packages/eslint-plugin-cordis/src/analyzer/effects-continuation.ts) · [Lexical frame proof](../../verification/rocq/LexicalBindingFrames.v)
- **Test the advantage of framework contracts.** TypeScript provenance identifies the registered Cordis operation and loaded module. The framework contract determines callback arguments, ownership, and completion. Compare one shared engine with and without those rules on the same independently selected activation, provider, startup, and invocation subjects. Report missing edges separately from wrong-owner edges. Keep different obligations on those shared identities, including affine uses, must-release, and host-dependent eventual settlement. [Current ownership facts](../../packages/eslint-plugin-cordis/src/analyzer/effects-async.ts) · [Provider admission proof](../../verification/rocq/ProviderForkMarks.v)
- **Use two evidence directions.** The verification projection must cover all source executions relevant to a property, including abrupt completion and open capture channels. A definite violation needs a feasible input and the same runtime authority at the witnessed attempt. A search backend can suggest that path. Use an independent replay to check its concrete realization. [Affine proof boundary](../../verification/rocq/AffineEffectSummary.v) · [Existing measurement methodology](linter-measurements.md)
- **Measure locality, composition, and contract burden.** Compare fixed labeled properties before and after helper extraction, module forwarding, record fields, factory capture, and asynchronous wrapping. Verify preservation of expected behavior, including abrupt completion and ownership. Record false certification, false refutation, detection recall, recognition coverage, unresolved contracts, wall time, and peak RSS. Keep a separate holdout and classify Unknown by graph precision, abstract value precision, missing contracts, or admitted language scope. [Independent procedure and labels](../../benchmarks/corpora/lifecycle)

The first source theorem worth pursuing is inclusion of relevant executions into the shared authority and completion abstraction. Start with initialized lexical bindings, fresh plain fields, authenticated acyclic helpers, and supported framework entry. To ignore an ordinary computation, establish that it cannot reach the relevant authority through arguments, objects, captured frames, or external callbacks and preserve its possible normal and abrupt completions. This is a premise for an upper bound. Resource contracts inferred from callers should be presented as obligations until their implementations or host models discharge them. [Guarded lowering](../../verification/rocq/PrimitiveGuardSummary.v) · [Proof applicability](linter-formal-evidence.md)

## Reproduction

Use the pinned tools from the [first fit experiment](../../evaluation/lifecycle-analyzer-tools). The runs used Jelly 0.13.0 at `62e60eb`, TAJS 0.25 at `3bdf55a`, and the official Gillian-JS LAB-2026 binary with Z3 5.4.1. The Gillian checkout was `9f4297c`. [Jelly pin](https://github.com/cs-au-dk/jelly/tree/62e60eb4fd5b991c5bf4cfc992f018984f560ea4) · [TAJS pin](https://github.com/cs-au-dk/TAJS/tree/3bdf55a411d6fc278fce9a6b4198b104a07a7852) · [Gillian release](https://github.com/GillianPlatform/Gillian/releases/tag/release/LAB-2026)

### Jelly and the real provider

Run from a disposable folder and set `CORDIS_REPO` to the built pinned checkout and `JELLY` to the built Jelly checkout. A physical runtime copy makes the package implementation available inside the analysis base directory.

```sh
mkdir -p probes/node_modules/cordis-safe results
cp "$CORDIS_REPO"/verification/conformance/fixtures/provider-source-http.ts probes/
cp "$CORDIS_REPO"/verification/conformance/fixtures/lexical-guarded-program.ts probes/
cp "$CORDIS_REPO"/packages/cordis-safe/package.json probes/node_modules/cordis-safe/
cp -R "$CORDIS_REPO"/packages/cordis-safe/lib probes/node_modules/cordis-safe/
printf '{"type":"module"}\n' > probes/package.json
printf '%s\n' '{"compilerOptions":{"module":"NodeNext","moduleResolution":"NodeNext","target":"ES2022","strict":true,"skipLibCheck":true,"noEmit":true},"files":["provider-source-http.ts","lexical-guarded-program.ts"]}' > probes/tsconfig.json
```

Save this dispatcher as `probes/provider-entry.mjs`. It calls the same Cordis method and uses SQLite's in-memory mode.

<!-- prettier-ignore -->
~~~js
import assert from 'node:assert/strict'
import { createLifecycleRuntime } from 'cordis-safe'
import { Exporter, Http, Realm, Router, SQLite, Store } from './provider-source-http.ts'

const options = { realm: Realm }
const runtime = createLifecycleRuntime({
  roots: [Router, SQLite, Store, Exporter].map((component) => ({ ...options, component })),
  traceLifecycle: true,
})
const handles = [
  runtime.install(Router, undefined, options),
  runtime.install(SQLite, { filename: ':memory:', label: 'probe', closed() {} }, options),
  runtime.install(Store, undefined, options),
  runtime.install(Exporter, undefined, options),
]
await runtime.settle()
const result = await runtime.bind(Http, options).get('/report', false)
assert.deepEqual(result, { kind: 'value', value: 'probe / probe' })
const trace = runtime.takeLifecycleTrace()
const get = (kind, condition = () => true) => trace.find((e) => e.kind === kind && condition(e))
const call = get('call')
const provider = get('provider-call', (e) => e.parent === call.call)
const scope = get('local-scope', (e) => e.parent === provider.call)
assert.ok(Number.isInteger(scope.call))
console.log(JSON.stringify([call, provider, scope]))
for (const handle of handles.reverse()) await runtime.dispose(handle)
~~~

```sh
node probes/provider-entry.mjs
/usr/bin/time -lp node "$JELLY/lib/main.js" -b probes -j results/provider-entry.jelly.json --warnings-unsupported probes/provider-entry.mjs
node "$JELLY/lib/main.js" -b probes -j results/lexical-guarded-program.jelly.json --warnings-unsupported probes/lexical-guarded-program.ts
```

Resolve edges in `call2fun` using `calls`, `functions`, and `files`. In the dispatcher graph, the nested `bind` call spans line 17, columns 22–49 and has a target. The complete route call spans columns 22–71 and has none. The provider body starts at line 48, column 27 of `provider-source-http.ts`. Its only incoming call edge starts at its authored `ctx.implement` at line 48, column 13. The calls on lines 64 and 66 target the relay at line 52. In `lexical-guarded-program.ts`, the call starting at line 99, column 28 points to the fallback and saved closure. [Direct guarded conformance](../../tests/integration/lexical-guarded-evidence.test.mjs)

### TAJS and Gillian

Save this as `probes/capture.js`, then swap the four Boolean literals to make `probes/capture-reversed.js`. Node must satisfy both assertions for each ordering.

<!-- prettier-ignore -->
~~~js
function factory(flag) {
  return function read() { return flag; };
}
var old = factory(false);
var replacement = factory(true);
TAJS_assertEquals(false, old());
TAJS_assertEquals(true, replacement());
~~~

```sh
node -e 'globalThis.TAJS_assertEquals=require("node:assert/strict").equal; require("./probes/capture.js"); require("./probes/capture-reversed.js")'
image=eclipse-temurin@sha256:238468a6b1e411e775bf264e639189a938eb0e887f16a2dea027c854c616b4f1
docker run --rm -v "$TAJS_WORK:/work:ro" -v "$PWD:/probe:ro" -w /work "$image" sh run-tajs.sh /probe/probes/capture.js
docker run --rm -v "$TAJS_WORK:/work:ro" -v "$PWD:/probe:ro" -w /work "$image" sh run-tajs.sh -determinacy /probe/probes/capture.js
```

Repeat the two TAJS commands with `capture-reversed.js`. `TAJS_WORK` is the prepared parent directory holding the pinned TAJS checkout and archived launcher. The default runs exit 1 on the second assertion. The determinacy runs exit 0. That configuration selects static determinacy context sensitivity and enables loop unrolling. This program has no loop. [TAJS strategy selection](https://github.com/cs-au-dk/TAJS/blob/3bdf55a411d6fc278fce9a6b4198b104a07a7852/src/dk/brics/tajs/analysis/Analysis.java) · [Option implementation](https://github.com/cs-au-dk/TAJS/blob/3bdf55a411d6fc278fce9a6b4198b104a07a7852/src/dk/brics/tajs/options/OptionValues.java)

```sh
node --input-type=module - <<'JS'
import { readFileSync, writeFileSync } from 'node:fs'
import { stripTypeScriptTypes } from 'node:module'

const original = readFileSync('probes/provider-source-http.ts', 'utf8')
writeFileSync('probes/provider-source-http.stripped.js', stripTypeScriptTypes(original, { mode: 'strip' }))
JS
Z3_EXEC="$(command -v z3)" gillian-js compile probes/provider-source-http.stripped.js
```

The last command exits 2 at the first ESM import. The archived ES5 inputs demonstrate the positive and violating closure cases on the same symbolic tool. [Archived probes and exact historical results](../../evaluation/lifecycle-analyzer-tools)
