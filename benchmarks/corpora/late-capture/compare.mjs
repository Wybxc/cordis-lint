import assert from 'node:assert/strict'
import { execFileSync } from 'node:child_process'
import { createHash } from 'node:crypto'
import { mkdtempSync, readFileSync, rmSync, writeFileSync } from 'node:fs'
import { tmpdir } from 'node:os'
import { join, resolve } from 'node:path'
import { fileURLToPath } from 'node:url'
import { parseArgs } from 'node:util'

const root = fileURLToPath(new URL('../../../', import.meta.url))
const relative = 'benchmarks/corpora/late-capture/'
const { values } = parseArgs({
  options: { analyzer: { type: 'string' }, baseline: { type: 'string' } },
})
const hash = (data) => createHash('sha256').update(data).digest('hex')
const manifest = readFileSync(new URL('manifest.json', import.meta.url))
const source = readFileSync(new URL('programs.ts', import.meta.url))
const manifestDigest = hash(manifest)
const sourceDigest = hash(source)
assert.equal(manifestDigest, 'ae0070c715f7d83fbfafbcb2abcdb7b88f6d6089d6014a0480a0369723da6662')
assert.equal(sourceDigest, 'c3fe277ac1c81bce80661db432d7c59c3164b0495584d716cb3137fe27f06515')
const labels = JSON.parse(manifest)
assert.equal(labels.schema, 1)
const cases = labels.cases.map(({ id, group, anchor, truth }) => ({
  id,
  group,
  split: 'holdout',
  file: relative + 'programs.ts',
  project: relative + 'tsconfig.json',
  anchor: { text: anchor.replace(')=>{', ') => {') },
  property: labels.property,
  phase: 'handler',
  truth: truth === 'out-of-profile' ? 'out-of-scope' : truth,
  rationale:
    'The fixed old flag, initialization position, and requested transfer count define the behavior of the captured binding.',
  oracle: {
    kind: 'actual-ordered-deployment',
    detail:
      'oracle.mjs mounts the original component and observes ordered attempts, acknowledgment and terminal execution.',
  },
  ...(id === 'late-zero' ? { variantOf: 'early-zero' } : {}),
  ...(id === 'late-repeat' ? { variantOf: 'early-repeat' } : {}),
}))

const child = (args) =>
  JSON.parse(
    execFileSync(process.execPath, args, {
      cwd: root,
      encoding: 'utf8',
      maxBuffer: 2 * 1024 * 1024,
      timeout: 120_000,
    }),
  )

const native = child([fileURLToPath(new URL('oracle.mjs', import.meta.url))])
assert.deepEqual(
  native.observations.map(({ id, truth }) => [id, truth]),
  labels.cases.map(({ id, truth }) => [id, truth]),
)
const temporary = mkdtempSync(join(tmpdir(), 'cordis-late-capture-eval-'))
try {
  const manifestPath = join(temporary, 'manifest.json')
  writeFileSync(manifestPath, JSON.stringify({ schema: 1, cases }))
  const report = child([
    'benchmarks/lifecycle-accuracy.mjs',
    '--split',
    'holdout',
    '--manifest',
    manifestPath,
    ...(values.analyzer ? ['--analyzer', resolve(values.analyzer)] : []),
    ...(values.baseline ? ['--baseline', resolve(values.baseline)] : []),
  ])
  const { baseline, candidate } = report
  if (baseline) assert.equal(baseline.projects[0].typescript, candidate.projects[0].typescript)
  const metrics = (run) => ({
    analyzerDigest: run.analyzerDigest,
    verified: run.overall.matrix.satisfies.verified,
    satisfying: cases.filter(({ truth }) => truth === 'satisfies').length,
    refuted: run.overall.matrix.violates.refuted,
    violating: cases.filter(({ truth }) => truth === 'violates').length,
    falseCertifications: run.overall.falseCertifications,
    falseRefutations: run.overall.falseRefutations,
    analysisMs: run.projects[0].ms,
    peakRssKb: run.projects[0].peakRssKb,
  })
  const rows = candidate.cases.map((row, index) => {
    assert.equal(row.sourceDigest, sourceDigest)
    assert.equal(row.id, native.observations[index].id)
    if (baseline) assert.equal(row.id, baseline.cases[index].id)
    return {
      id: row.id,
      truth: native.observations[index].truth,
      observedAttempts: native.observations[index].attempts.length,
      ...(baseline && { baseline: baseline.cases[index].verdict }),
      candidate: row.verdict,
      ...(row.evidence?.continuationUpperBound !== undefined && {
        continuationUpperBound: row.evidence.continuationUpperBound,
      }),
    }
  })
  process.stdout.write(
    JSON.stringify(
      {
        schema: 1,
        split: labels.split,
        node: report.node,
        typescript: candidate.projects[0].typescript,
        manifestDigest,
        sourceDigest,
        ...(baseline && { baseline: metrics(baseline) }),
        candidate: metrics(candidate),
        cases: rows,
      },
      null,
      2,
    ) + '\n',
  )
} finally {
  rmSync(temporary, { recursive: true, force: true })
}
