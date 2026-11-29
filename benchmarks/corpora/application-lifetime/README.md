# Real application lifecycle evaluation

This cohort fixes seven property subjects in the existing Agent Harness and DSH Free Search migration. The manifest pins the application source bytes, each enclosing subject and its exact operation, and independent truth labels. Cases were selected and the real runtime checks passed before either analyzer was queried. The cohort measures these applications and their pinned host contracts.

## Reproduce

Build the workspace. For the full cohort, [install the exact DSH fixture dependencies and use its loopback isolation](../../../examples/dsh-free-search-settings/README.md). With those dependencies already present, the evaluation uses temporary files and profiles and needs no external network or credentials. The full run passed with Node 24.22.3 and also with Node 22.23.5 on macOS. The DSH fixture targets Node 24. Add `--agent-only` to either script for the five subjects that do not require the DSH package install.

```sh
pnpm build
node benchmarks/corpora/application-lifetime/oracle.mjs > /tmp/application-lifetime-runtime.json
baseline_dir=$(mktemp -d)
git archive 16db8d4 packages/eslint-plugin-cordis tsconfig.base.json | tar -x -C "$baseline_dir"
ln -s "$PWD/node_modules" "$baseline_dir/node_modules"
ln -s "$PWD/packages/eslint-plugin-cordis/node_modules" "$baseline_dir/packages/eslint-plugin-cordis/node_modules"
node node_modules/typescript/bin/tsc -p "$baseline_dir/packages/eslint-plugin-cordis/tsconfig.json"
node benchmarks/corpora/application-lifetime/compare.mjs \
  --baseline "$baseline_dir/packages/eslint-plugin-cordis/lib/analyzer/index.js" \
  > /tmp/application-lifetime-comparison.json
```

The comparator executes the oracle first. It matches the static obligation and runtime result to the same case ID, property, exact source line and digest. Async ownership is scored at the predeclared originating work operation. The enclosing registration is retained in the oracle report. A reported conditional verification is also listed in `verifiedConditional`. Worker times and peak memory cover full TypeScript program and analyzer execution, independent of runtime fixture and baseline build time.

### Application source profiles

Current runs report `runtime.sourceProfile.name` in the comparison and `sourceProfile.name` in the standalone oracle. The profile is `agent-file-lease-handoff`. Its `sourceSha256` map records the checked bytes for every pinned file. Two overrides cover the workspace lease. In `examples/agent-harness/domain.ts`, the factory closes the acquired FileHandle if the opening audit write throws before handoff. In `examples/agent-harness/app.ts`, the driver passes the acquired lease to the runtime, which supplies that exact value to release. The original manifest preserves its source digests, case anchors, and truth labels. Both analyzer workers use the current application sources from the same checkout.

Run the commands above in a separate checkout of commit `1b077c7bcb82f3a11bad7e3507d34b055f2ea44a` to reproduce the earlier `agent-file-pre-handoff-cleanup` profile, which overrides only `domain.ts`. Commit `36cd256f6267aa2806db5146c81d11897960cb58` reproduces the original pinned sources and includes the original oracle and comparator. Selecting an older analyzer with `--baseline` in the current checkout compares analyzer versions on the current source profile.

## What was observed

- The real Agent Harness runs the selected SQLite turn in a child scope. The child acknowledges before the parent work and parent call finish. An admitted workspace read retains its original FileHandle while the replacement's newer generation serves and releases its own file. The old file then releases exactly once before the old callback acknowledges and the owner finishes. The ordered audit's entered frames each use their continuation once. The matched native harness returns the same file and session results.
- The paired prompt ownership fixture reproduces a collision with native Cordis. A failed mode's observer survives and is notified after the mode is disposed. The managed mode's corresponding staged notification token is undone before notification selection. The native witness is a report-grounded fixture using the pinned Cordis engine, with the failing scenario asserted in the frozen source.
- The real DSH test writes a new language through authenticated loopback HTTP and runs the published `cache_search` query against its SQLite cache. The same provider generation serves a held English turn and a fresh Chinese turn in different drafts. Each turn joins its three operations on one exact lease. The old query and final schema read occur after the fresh lease closes and before the old lease and host call acknowledge. Eventual completion depends on the external host operations and on the test hold barrier.
- The DSH tool-scope reaction uses published Scope and Tools services. It withdraws each exact restriction while its subject scope remains live, including replacement while closing both ends. The independently owned peer and global tool views remain intact.

The runtime witnesses support these concrete executions. The source labels additionally rely on the documented application paths and pinned host semantics. In particular, the DSH condition that an invocation is admitted and its selected work is owned does not establish that arbitrary backend operations will settle.

## Reference results

Frozen manifest SHA-256 `26b892d71a92a302d1ad3c80032fb54a803d9cf38336522d6c08bb5c55f40771`. This pre-repair comparison used analyzer digest `fbea58ab2fd3e9e37e2e8bf472be89324606637ca3737522d7675d68383a8326` with Node 24.22.3 and TypeScript 5.9.3.

| Truth     | Analyzer                    | Verified | Refuted | Unknown | Unrecognized |
| --------- | --------------------------- | -------: | ------: | ------: | -----------: |
| Satisfies | `16db8d4`                   |        2 |       0 |       1 |            3 |
| Satisfies | Publication ownership stage |        3 |       0 |       1 |            2 |
| Violates  | Both, each                  |        0 |       0 |       0 |            1 |

The new result is the admitted-invocation conditional verification at [the DSH publication operation](../../../examples/dsh-free-search-settings/fixture/managed-tools.ts#L71). The original Agent Harness workspace-tool site and DSH reaction-release site remain Unrecognized. The managed prompt rollback remains Unknown and the native prompt violation is still Unrecognized by the effects analyzer. The comparison records conditional claims separately from unconditional verification. It does not treat an oracle witness as a static detection.

## Native prompt rollback corroboration

The optional native audit reports `CL4004` as an Unknown source candidate. The comparison keeps it in `nativeRollback` alongside the two native profiles. The original effects-only matrix and its independently labeled rows remain unchanged. At baseline `16db8d4` the native audit did not recognize the case. The newer audit's candidate matches the same source ranges and guarded path in the recorded native execution. It remains Unknown at source level.

The oracle runs the frozen prompt fixture in a fresh Node process with a local Inspector session. It verifies the loaded fixture and pinned Cordis script bytes. The breakpoints and side-effect-checked reads observe the failed row's insertion, the occupied host registration inside the native effect, the corresponding caught collision, and completion of awaited disposal. The failed row's exact late enrollment site is exercised by successful control rows and is absent during the failed activation. The original failed row still receives a notification from the Set's dispatch loop after disposal. The eager control returns its disposer before the same collision, changes that row's Set membership from present to absent during rollback, and produces no failed-row notification. The managed positive control still supplies its own undo and selection receipts separately.

`nativeRollback` records corroboration only when the candidate's insertion, intervening effect, host call, late enrollment, stable guard, and exact repaired deletion match the frozen source and the observed sites. The discharged premises apply to this deployment and execution. The fixture evidence does not establish that all host registrations throw or that every other application leaks on every input.

## FileHandle work and attached reaction identity

This pre-repair comparison used Git baseline `4bc0481` and the original application hashes in the manifest. `agent-file-tool` matches the reported helper at `app.ts:160:11`, the nested resource operation at `app.ts:162:32`, and the enclosing authored registration at `app.ts:159:17`. The ordinary effects comparison scores the successful admitted resource case. It also retains the analyzer's `conditional-on-success` and `admitted-invocation` fields. The application fixture supplies the actual handler result and the physical file-open/file-close observations. The static ownership result relies on the framework contract and leaves filesystem close success and eventual completion as driver premises.

The two selected workspace handler calls use different registrations and generations on the same registry and declared resource. The old workspace file is acquired before old owner retirement. The green invocation reads, releases, closes its scope, and acknowledges before the held blue invocation resumes its read. The blue lease then releases exactly once before its scope acknowledges and its owner finishes. The native comparator produces the same business outputs and physical I/O log.

The DSH `reactionSource` comparison uses the successful authored `runtime.react` operation at `scoped-reactions.mjs:102`. A passive local Inspector observer records the synchronous application frames and actual runtime tuple when the managed engine emits an attachment. All three calls are bound to this source site, their own authored callers, and their exact recorded endpoint generations. The subject-first, owner-first, and simultaneous-disposal paths each withdraw the exact restriction before either endpoint's cleanup. The existing tests also exercise two simultaneously live scopes, same-slot replacement, a stale handle, and refused attachment after retirement starts. The original `dsh-scope-withdrawal` row still measures the release callback at lines 50 and 55. A conditional result for the attachment operation appears only in `reactionSource`; the release row retains its own static scope-lifetime verdict. The endpoint liveness and native disposer behavior are witnessed in this fixture.

The Node 22 and Node 24 comparisons agreed on this stage. The `4bc0481` effects baseline verified 3 of the 6 satisfying rows. The new analyzer verifies 4, with `agent-file-tool` the only change. The previously recorded native rollback finding is unchanged, and the sole violating row is still Unrecognized in effects mode. The separate DSH source query changes from Unrecognized to a corroborated conditional candidate across all three recorded call paths. Swapping in another live subject or another successful authored caller for the same attachment fails the benchmark checks.

## Managed staged rollback

This pre-repair comparison used baseline `f4533c0` for the managed prompt collision. The same frozen fixture runs both the native and managed paths. The passive observer verifies the exact loaded Cordis Safe runtime bytes, then associates the source registration at line 68 with the emitted managed ownership tuple. It observes the acquisition at line 71 and the actual driver at line 72 entering the occupied host registration. That driver gets no resource token. The same generation's second effect ends unsuccessfully, faults, and never publishes. Cleanup claims and undoes its exact staged registration before the failed instance is removed.

The later broadcast selects two live registrations from different successful generations in the same provider. Both execute and acknowledge. At their own retirement, each reverses its resource before its registry token. The benchmark reruns its receipt checks with two separate alterations. Selecting the failed token is rejected. Substituting a surviving owner's token for the failed token's undo is also rejected. These controls alter in-memory receipt copies only.

The new `managedRollback` result matches the source analyzer's `staged-rollback` claim at the exact authored activation, registration, acquisition, driver and driver body. It corroborates the three premises in this execution: the registration was admitted, the acquisition driver threw, and the failed episode completed cleanup. Baseline `f4533c0` has no such narrow claim. The broader frozen `managed-effects` case remains Unknown and the ordinary effects matrix is unchanged. The proof does not predict when the host throws or establish general driver cleanup progress.
