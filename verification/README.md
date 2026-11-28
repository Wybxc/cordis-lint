# Rocq conformance and native kernel

```sh
git submodule update --init formal/cordis-rocq
pnpm install --frozen-lockfile
pnpm build
node verification/verify.mjs
node verification/build-kernel.mjs
```

The proof build uses Git, tar, Rocq 9.3 and OCaml with `ocamlopt`. The conformance gate
compares the submodule gitlink against [rocq.lock.json](rocq.lock.json) and checks the submodule's
checked-out revision. For reproduction, `CORDIS_ROCQ` can point at another checkout containing the
locked commit. Extraction always reads an archive of that commit. Each invocation builds in its
own temporary directory.

| Directory      | Contents                                                                       |
| -------------- | ------------------------------------------------------------------------------ |
| `rocq/`        | Contribution-service proofs and typed adapters for the pinned calculi          |
| `extraction/`  | Lock validation, clean-room proof compilation, and the native build            |
| `conformance/` | Line-protocol drivers and tests for the runtime's actual lifecycle transitions |

The extraction reuses the source calculi for lifecycle decisions. A `Put` uses the calculus
operation token to give even two equal contributions independent inverses. The recovery service
satisfies `Revertible` for all pairs. The confluence interpretation erases dynamic tokens and
keeps the distinction between contributed and provider-initial values. Rocq checks the
token-erasure relation for insertion and live-token withdrawal, the absence of startup reads,
preservation of the program's ranking and total-provision obligations, and permutation invariance
of the host view. The host view picks the highest priority among current dynamic entries, reports
a conflict for distinct tied values, and uses the initial declaration when a slot has no
dynamic entries.

The conformance gate compares accepted and rejected actions with the extracted semantics.
It compares the allocator, fiber state, committed views, inverse stacks, invisible bindings,
contribution identities, slot resolutions, enabled lifecycle labels, and queue state. The
fixtures cover strict LIFO, provider replacement, independently disposable reactions, equal
contributions, load diversion, partial activation failure, reset, optional dependencies, and
payload reactions. The startup tests compare quiet states of dynamic and static assembly
across different schedules. The superseded-load, view-scoped failure, and admission-queue
profiles run against their corresponding Rocq transition functions.

The native builder installs `verification/extraction/lib/cordis-rocq` or
`verification/extraction/lib/cordis-rocq.exe`, depending on the build platform. Use
`--output <path>` to place the executable elsewhere. It reports the locked revision and the
protocol version before loading a plan. A process handles one immutable plan after initialization.

The gate establishes executable conformance over its covered traces for the JavaScript runtime.
Runtime guarantees for the extracted machine inherit the conditions of their corresponding
Rocq theorems. Separately formalized extensions require a joint proof before the same guarantees
can be claimed for an arbitrary combination. The extracted implementation scans historical
allocations, so processes with sustained fiber churn need capacity measurements.
