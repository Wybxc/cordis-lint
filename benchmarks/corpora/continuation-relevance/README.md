# Continuation relevance evaluation

This separate challenge cohort tests whether ordered middleware **attempts** to use its continuation at most once. The inputs, labels and metamorphic relations were fixed before running either analyzer. The source and labels remain separate from the prior lifecycle corpora. The nine-branch tariff fixture deliberately exercises the proposed control-flow merge, so its results describe this targeted sample.

From the repository root, with workspace dependencies installed and the TypeScript packages built, run:

```sh
pnpm build
node benchmarks/corpora/continuation-relevance/oracle.mjs
node benchmarks/corpora/continuation-relevance/compare.mjs > /tmp/continuation-relevance.json
```

The comparison first runs the independent oracle and aborts on any mismatch. It then builds baseline `9996920` from the local Git object in a temporary directory and uses the current analyzer build as the candidate. Both use the same installed TypeScript and Cordis runtime. Pass `--baseline /path/to/lib/analyzer/index.js` for an already built baseline, `--analyzer /path/to/lib/analyzer/index.js` for a different candidate, or `--samples N` to change the default three workers per version. The static report counts Verified, Refuted, Unknown and Unrecognized separately. It records analyzer-reported Unknown reasons, open witness premises and independently labeled external contract cases. The worker timing includes construction of the TypeScript program and analysis. Peak RSS is the whole worker's high-water mark. Corpus execution and baseline build time are outside those measurements.

## Ground truth

The oracle executes the real ordered Cordis dispatcher with two owned middleware registrations. Each execution checks the exact selected screen registration, its owner and call, the advance and optional refusal tuple before acknowledgment, and the carrier's shipment log. The throwing tariff input produces neither advance nor shipment. The duplicate paths produce one shipment and a second attempted continuation use refused by the runtime. The configurable policy runs with two ordinary host implementations, one that invokes its supplied callback once and one that invokes it twice. It contributes a contract-dependent row.

The fixtures cover a returned closure, record property and destructured aliases, an imported generic helper, an imported async wrapper, and tariff computation using Node's cryptographic hash. TypeScript analysis may treat the tariff calculation as opaque. The helper receives a frozen shipment row and has no continuation authority. `escaped-tariff` deliberately passes the exact authority inside a callback. `tariff-chain` repeats nine business guards and preserves the same normal or abrupt result as `tariff-once`. `tariff-repeat` requires a feasible non-throwing input to reach its repeated attempt. `repeat-before-tariff` attempts the repeat before reaching any tariff branch.

Satisfaction labels rely on inspecting these finite authored paths and their included helper bodies. The concrete runs check the observations listed in the manifest. They provide reachability witnesses for negative rows and representative executions for positive rows. The runtime check enforces one successful forward per frame. Its refusal still witnesses a source attempt that violates the benchmarked property.

The frozen manifest SHA-256 is `c3b67acdbca8b27a6b2c7b5b7d2612e4c6504bcfd77b5e746336ae93ae9f8e17`. The report records that digest and the TypeScript input digests. Node 22.23.5 and 24.22.3 each ran 50 executions, with 24 single attempts, 22 repeated attempts and four abrupt exits before any attempt.

## Reference measurement

Node 24.22.3 and TypeScript 5.9.3 with three isolated workers per version on the development machine. The coalescing-stage analyzer digest is `7617d26e4fdab494c03774e9f193a68abd394aed8a3e9e170090ff881186c3de`.

| Truth              | Version                             | Verified | Refuted | Unknown | Unrecognized |
| ------------------ | ----------------------------------- | -------: | ------: | ------: | -----------: |
| Satisfies          | Baseline                            |        5 |       0 |       3 |            0 |
| Satisfies          | Candidate                           |        6 |       0 |       2 |            0 |
| Violates           | Baseline                            |        0 |       2 |       6 |            0 |
| Violates           | Candidate                           |        0 |       2 |       6 |            0 |
| Contract-dependent | Baseline and coalescing stage, each |        0 |       0 |       1 |            0 |

`tariff-chain` changed from Unknown to Verified. `tariff-repeat` remained Unknown and gained an abstract two-attempt candidate with open callee, evaluation and branch premises. The observed violation recall stayed at 2/8 and there were zero false certifications and false refutations in both runs. The median worker time was 330 ms for the baseline and 335 ms for the candidate. Median peak RSS was 307,056 KiB and 305,472 KiB respectively. These timings describe this run on this project.

A second run after synchronous returned-closure support (analyzer digest `6121a68f3cb5776be8a089b0323d84d2020256f0982571b1639372eb092d63a9`) certified 7/8 satisfying rows and refuted 3/8 violating rows. `closure-once` and `closure-twice` provided the additional changes. The authority-bearing record and external tariff callback remained Unknown. Those inputs were already available while the returned-closure implementation was developed.
