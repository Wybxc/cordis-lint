# Native recovery analysis evaluation

This benchmark evaluates source-based native recovery candidates against
the independent [route recovery cohort](corpora/recovery/README.md). It uses
the four frozen cases and executes their runtime oracles before analyzing
the same source anchors. The lifecycle accuracy corpus has its own runner
and denominator.

```sh
pnpm build
npm --prefix examples/dsh-free-search-settings/fixture ci --ignore-scripts --legacy-peer-deps
node benchmarks/recovery-accuracy.mjs
node benchmarks/recovery-accuracy.mjs --baseline /path/to/baseline/lib/analyzer/index.js
node benchmarks/recovery-accuracy.mjs --report-only
```

Use Node 24. The published DSH host requires the isolation support described
in its [fixture README](../examples/dsh-free-search-settings/README.md).
`--analyzer` accepts a different compiled analyzer entry. Each analyzer runs
in a fresh child for each unique source. Temporary TypeScript project files
point at the installed JavaScript or repository source directly. The
benchmark records source and manifest hashes and the analyzer build hash.
Trial timing includes constructing and analyzing each TypeScript project.
Peak RSS comes from the corresponding child process.

## Evidence and scoring

A source candidate has a matched native recovery obligation or CL4003 at the
exact guard anchor. An oracle-backed detection additionally requires the
finding and its conditional obligation to agree with the specific skipped
route registration. It then joins independently checked host observations
from the corresponding scenario. The native analysis receives source inputs alone
and retains its conditional result.

The published DSH comparison checks the exact source digest before running.
The additional opt-in observation checks the same Cordis context, the same
published apply callback before and after dependency replacement, and the
changed committed provider. It associates the original guard warning with
the same plugin UID and context. HTTP observes success, withdrawal, and a
settled missing route. The frozen report oracle supplies the matching
same-context and replaced-provider assertions for the C2 reproduction.
These observations are specific to each pinned scenario.

The managed cases serve as negative controls for reporting a native source
candidate at their anchors. Their runtime success appears in the oracle
results. Managed-code certification is outside this evaluation.
`--report-only` explicitly skips the two published cases. The JSON reports
by stratum. The two negative schedules share a recovery mechanism, so recall
describes this cohort and cannot estimate general plugin defect prevalence.

## First comparison

On the fixed cohort, the analyzer at `7722691` had zero oracle-backed detections
among the two native failures. The context-guard analysis detects the published
DSH failure. It reports the guard at line 1546 and the skipped webServer/settings
setup at line 2445. At this revision, the C2 fixture's dynamic import of Cordis left its
entry unrecognized. Both builds in this comparison reported zero native candidates at the
two managed controls.

The TypeScript program reports Unknown for the DSH deployment property. The
matched source obligation and the independent host receipt support the
oracle-backed detection for that one schedule. The comparison records one
timing and memory sample per project. These samples do not estimate a
performance trend.
[Machine-readable comparison](corpora/recovery/accuracy-comparison.json)

## Finite Node loader comparison

The unchanged C2 fixture gets its Cordis `Context` from a file URL selected
by `createRequire.resolve`. Its source obligation now identifies the guard
at line 339 and the skipped cleanup registration at line 343. To count the
detection, the evaluator checks the resolver anchor, selected runtime
entry, declaration path, Cordis version, and entry digest against the host
selected independently by Node. It also runs the frozen C2 HTTP assertions.
A missing or mismatched loader receipt leaves the result at source-candidate.

The baseline at `8f2918e` detected one of the two native failures. Both
failures are observed and linked to source in the new comparison. Neither
engine emits a native candidate at the two managed controls. This is a
four-case cohort with two related failure mechanisms.
[Loader comparison](corpora/recovery/loader-comparison.json)
