import assert from 'node:assert/strict'
import { execFileSync } from 'node:child_process'
import { mkdtempSync, readFileSync, rmSync, symlinkSync } from 'node:fs'
import { tmpdir } from 'node:os'
import { join, resolve } from 'node:path'
import { fileURLToPath } from 'node:url'
import { parseArgs } from 'node:util'

const root = fileURLToPath(new URL('../../../', import.meta.url))
const analyzerPackage = 'packages/eslint-plugin-cordis'
const analyzerEntry = `${analyzerPackage}/lib/analyzer/index.js`
const frozenBaseline = '9996920'
const manifest = new URL('manifest.json', import.meta.url)
const { values } = parseArgs({
  options: {
    analyzer: { type: 'string', default: join(root, analyzerEntry) },
    baseline: { type: 'string' },
    samples: { type: 'string', default: '3' },
  },
})
const samples = Number(values.samples)
assert.ok(Number.isSafeInteger(samples) && samples >= 1 && samples <= 20, 'Expected 1–20 samples')

function exec(file, args, options = {}) {
  return execFileSync(file, args, {
    cwd: root,
    stderr: 'inherit',
    maxBuffer: 32 * 1024 * 1024,
    timeout: 120_000,
    ...options,
  })
}

function node(args) {
  return exec(process.execPath, args, { encoding: 'utf8' })
}

function buildBaseline(scratch) {
  const archive = exec('git', ['archive', frozenBaseline, analyzerPackage, 'tsconfig.base.json'])
  exec('tar', ['-x', '-C', scratch], { input: archive })
  symlinkSync(join(root, 'node_modules'), join(scratch, 'node_modules'), 'dir')
  symlinkSync(
    join(root, analyzerPackage, 'node_modules'),
    join(scratch, analyzerPackage, 'node_modules'),
    'dir',
  )
  node(['node_modules/typescript/bin/tsc', '-p', join(scratch, analyzerPackage, 'tsconfig.json')])
  return join(scratch, analyzerEntry)
}

function compareOnce(analyzer) {
  return JSON.parse(
    node([
      'benchmarks/lifecycle-accuracy.mjs',
      '--manifest',
      fileURLToPath(manifest),
      '--split',
      'holdout',
      '--analyzer',
      analyzer,
    ]),
  )
}

function median(values) {
  const ordered = [...values].sort((a, b) => a - b)
  const middle = Math.floor(ordered.length / 2)
  return ordered.length % 2 ? ordered[middle] : (ordered[middle - 1] + ordered[middle]) / 2
}

function measurements(trials, runtime) {
  for (const { manifestDigest, candidate } of trials) {
    assert.equal(manifestDigest, runtime.digests['manifest.json'])
    assert.deepEqual(
      candidate.cases.map(({ id, truth, sourceDigest }) => ({ id, truth, sourceDigest })),
      runtime.observations.map(({ id, truth }) => ({
        id,
        truth,
        sourceDigest: runtime.digests['programs.ts'],
      })),
    )
    assert.deepEqual(candidate.cases, trials[0].candidate.cases, 'Classification changed between runs')
    assert.equal(
      candidate.analyzerDigest,
      trials[0].candidate.analyzerDigest,
      'Analyzer changed during benchmark',
    )
    assert.equal(candidate.projects.length, 1)
  }
  const classification = trials[0].candidate
  const project = classification.projects[0].project
  const typescript = classification.projects[0].typescript
  const workers = trials.map(({ candidate }) => {
    assert.equal(candidate.projects[0].typescript, typescript)
    const { ms, peakRssKb } = candidate.projects[0]
    return { ms, peakRssKiB: peakRssKb }
  })
  const open = classification.cases.flatMap(({ id, truth, verdict, evidence }) => {
    if (verdict !== 'unknown') return []
    const reported = evidence?.unknownReason ? { reportedReason: evidence.unknownReason } : {}
    if (truth === 'contract-dependent') return [{ id, reason: 'external-host-contract', ...reported }]
    const premises = evidence?.continuationCandidate?.openPremises
    if (premises?.length) return [{ id, reason: 'open-path-premises', premises, ...reported }]
    return [{ id, reason: 'source-analysis-inconclusive', ...reported }]
  })
  return {
    ...classification,
    projects: [{ project, typescript }],
    open,
    measurements: {
      scope: 'one fresh analyzer worker with TypeScript program and source analysis',
      medianMs: median(workers.map(({ ms }) => ms)),
      medianPeakRssKiB: median(workers.map(({ peakRssKiB }) => peakRssKiB)),
      workers,
    },
  }
}

// Execute the assertions in a process without the analyzer before importing any analyzer worker.
const runtime = JSON.parse(node([fileURLToPath(new URL('oracle.mjs', import.meta.url))]))
const definitions = JSON.parse(readFileSync(manifest, 'utf8'))
assert.equal(runtime.observations.length, definitions.cases.length)
const scratch =
  values.baseline === undefined ? mkdtempSync(join(tmpdir(), 'cordis-relevance-')) : undefined
try {
  const baselineEntry = scratch ? buildBaseline(scratch) : resolve(values.baseline)
  const candidateEntry = resolve(values.analyzer)
  const baselineTrials = []
  const candidateTrials = []
  for (let sample = 0; sample < samples; sample++) {
    const runBaseline = () => baselineTrials.push(compareOnce(baselineEntry))
    const runCandidate = () => candidateTrials.push(compareOnce(candidateEntry))
    for (const run of sample % 2 ? [runCandidate, runBaseline] : [runBaseline, runCandidate]) run()
  }
  const baseline = measurements(baselineTrials, runtime)
  const candidate = measurements(candidateTrials, runtime)
  assert.equal(baseline.projects[0].typescript, candidate.projects[0].typescript)
  const changes = baseline.cases.flatMap(({ id, verdict }, index) => {
    const changed = candidate.cases[index].verdict
    return changed === verdict ? [] : [{ id, baseline: verdict, candidate: changed }]
  })
  process.stdout.write(
    JSON.stringify(
      {
        schema: 1,
        baselineRevision: scratch ? frozenBaseline : null,
        runtime,
        baseline,
        candidate,
        changes,
      },
      null,
      2,
    ) + '\n',
  )
} finally {
  if (scratch) rmSync(scratch, { recursive: true, force: true })
}
