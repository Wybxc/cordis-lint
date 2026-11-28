# Verification architecture

A declaration travels through the same admission check whether it comes from a JSON file,
a TypeScript plan, or an application calling the library. `cordis-safe` owns admission,
the finite program representation, and the runtime that accepts admitted plans.
The independent `eslint-plugin-cordis/analyzer` entry obtains a declaration from source
and runs that admission check.

| Boundary           | Input and output                                                                                             | Evidence carried                                                                                                                                                                        |
| ------------------ | ------------------------------------------------------------------------------------------------------------ | --------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------- |
| Source analysis    | JSON or a statically representable TypeScript declaration becomes an admission result and diagnostics.       | The analyzer reports a refusal where it can point to a rejected declaration. An unsupported source expression yields an unknown result. The CLI's strict mode fails on unknown results. |
| Admission          | `definePlan` validates a declaration and returns an opaque plan over immutable JSON and finite instructions. | `describePlan` exposes program and rank bounds, and conditions on children that matter for the extension theorems. Lint and runtime admission share the rules in `cordis-safe`.         |
| Runtime execution  | Orchestration and lifecycle actions transform fiber and binding state.                                       | `inspect` exposes the allocator, committed views and inverse stacks for replay. The host reads the contribution view through `read` and `snapshot`.                                     |
| Formal observation | The extracted model executes the same labeled actions and reports a common state projection.                 | The conformance gate compares accepted and rejected actions, enabled rules, and observable service data after every step in its traces.                                                 |

[cordis-safe](../../packages/cordis-safe)
[eslint-plugin-cordis](../../packages/eslint-plugin-cordis)

## One proof input and one gate

The [lock file](../../verification/rocq.lock.json) identifies `formal/cordis-rocq` and its revision.
The gate checks the Git index entry and the submodule's checkout, then compiles an immutable
archive of that locked commit in a temporary directory. An optional `CORDIS_ROCQ` checkout can
supply the same Git object for reproduction. The submodule remains the proof source.

[The Rocq bridge](../../verification/rocq/Extract.v) instantiates the core and extension transition
functions with the contribution service. It proves the service facts used for recovery and for the
erased bag interpretation. [The queue bridge](../../verification/rocq/QueueExtract.v) instantiates
the admission-queue calculus. The extraction build compiles both drivers from the same pinned
archive. The protocol carries interned numeric identifiers and canonicalized JSON observations.

```sh
git submodule update --init formal/cordis-rocq
pnpm install --frozen-lockfile
pnpm build
node verification/verify.mjs
```

The [runtime scenarios](../../verification/conformance/runtime.mjs) compare the core, optional,
payload, superseded, and view-scoped semantics with the public runtime. They check the complete
set of enabled lifecycle labels, including at quiet endpoints. The
[queue scenarios](../../verification/conformance/queue.mjs) compare ticket allocation,
FIFO requests, their accepted or refused operations, and the projected core state. The
public HTTP integration tests exercise managed contributions at a request boundary.

## Native executable

`node verification/build-kernel.mjs` builds the pinned reference as a native executable in the
verification build output under `verification/extraction/lib`. Its line protocol returns the locked Rocq revision and protocol
version. A process initializes one immutable component plan, then applies the extracted model's
transitions and returns snapshots. The runner uses the same kernel when comparing traces.

Compilation and extraction rely on the Rocq kernel, OCaml extraction and the target OCaml
toolchain. The declaration codec, rank and boundedness checks in `cordis-safe`, scheduling
policy, external host behavior, and numeric representation bounds belong to the engineering
boundary. The conformance gate tests the codec and implementation on finite traces. The
[theorem mapping](../guarantees/theorem-mapping.md) records each theorem's premises and the
evidence for them.
