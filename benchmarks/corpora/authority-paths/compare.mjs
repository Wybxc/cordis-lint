import assert from 'node:assert/strict'
import { execFileSync } from 'node:child_process'
import { fileURLToPath } from 'node:url'
import { resolve } from 'node:path'
import { parseArgs } from 'node:util'

const root = fileURLToPath(new URL('../../../', import.meta.url))
const here = (name) => fileURLToPath(new URL(name, import.meta.url))
const { values } = parseArgs({
  options: {
    analyzer: { type: 'string' },
    baseline: { type: 'string' },
    samples: { type: 'string', default: '3' },
  },
})
const samples = Number(values.samples)
assert.ok(Number.isSafeInteger(samples) && samples >= 1 && samples <= 20, 'Expected 1–20 measurements.')
const candidate = values.analyzer
  ? resolve(values.analyzer)
  : resolve(root, 'packages/eslint-plugin-cordis/lib/analyzer/index.js')
const baseline = values.baseline && resolve(values.baseline)

function node(args) {
  return JSON.parse(
    execFileSync(process.execPath, args, {
      cwd: root,
      encoding: 'utf8',
      timeout: 120_000,
      maxBuffer: 16 * 1024 * 1024,
    }),
  )
}

// Establish all expected behavior before importing or running either analyzer.
const runtime = node([here('oracle.mjs')])
const reports = { candidate: [], ...(baseline && { baseline: [] }) }
const programs = [...(baseline ? [['baseline', baseline]] : []), ['candidate', candidate]]
for (let sample = 0; sample < samples; sample++) {
  for (const [key, analyzer] of sample % 2 ? [...programs].reverse() : programs) {
    const report = node([
      'benchmarks/lifecycle-accuracy.mjs',
      '--manifest',
      here('manifest.json'),
      '--split',
      'holdout',
      '--analyzer',
      analyzer,
    ])
    assert.equal(report.manifestDigest, runtime.artifacts['manifest.json'])
    assert.deepEqual(
      report.candidate.cases.map(({ id, truth, file, line, sourceDigest }) => ({
        id,
        truth,
        file,
        line,
        sourceDigest,
      })),
      runtime.results.map(({ id, truth, file, line }) => ({
        id,
        truth,
        file,
        line,
        sourceDigest: runtime.artifacts['programs.ts'],
      })),
    )
    reports[key].push(report.candidate)
  }
}
function median(data) {
  const sorted = [...data].sort((a, b) => a - b)
  return (sorted[Math.floor((sorted.length - 1) / 2)] + sorted[Math.ceil((sorted.length - 1) / 2)]) / 2
}
function describe(runs) {
  const [first] = runs
  const workers = runs.map((report) => {
    assert.deepEqual(report.cases, first.cases)
    assert.equal(report.analyzerDigest, first.analyzerDigest)
    assert.equal(report.projects.length, 1)
    const { project, typescript, ms, peakRssKb } = report.projects[0]
    return { project, typescript, ms, peakRssKiB: peakRssKb }
  })
  const uncertain = first.cases.flatMap(({ id, verdict, truth, evidence }) => {
    if (verdict === 'unrecognized') return [{ id, verdict, reason: 'no-matching-obligation' }]
    if (verdict !== 'unknown') return []
    const openPremises = evidence?.continuationCandidate?.openPremises
    return [
      {
        id,
        verdict,
        reason:
          truth === 'contract-dependent'
            ? 'external-host-policy'
            : (evidence?.unknownReason ?? 'source-analysis-inconclusive'),
        ...(openPremises?.length && { openPremises }),
      },
    ]
  })
  return {
    ...first,
    uncertain,
    measurements: {
      medianMs: median(workers.map(({ ms }) => ms)),
      medianPeakRssKiB: median(workers.map(({ peakRssKiB }) => peakRssKiB)),
      workers,
    },
  }
}
const analysis = Object.fromEntries(Object.entries(reports).map(([key, runs]) => [key, describe(runs)]))
const changes = analysis.baseline?.cases.flatMap(({ id, verdict }, index) => {
  const next = analysis.candidate.cases[index].verdict
  return next === verdict ? [] : [{ id, baseline: verdict, candidate: next }]
})
process.stdout.write(
  JSON.stringify({ schema: 1, runtime, analysis, ...(changes && { changes }) }, null, 2) + '\n',
)
