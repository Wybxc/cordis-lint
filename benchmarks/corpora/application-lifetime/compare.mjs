import assert from 'node:assert/strict'
import { execFileSync } from 'node:child_process'
import { createHash } from 'node:crypto'
import { mkdtempSync, readFileSync, rmSync, writeFileSync } from 'node:fs'
import { tmpdir } from 'node:os'
import { join, resolve } from 'node:path'
import { fileURLToPath } from 'node:url'
import { parseArgs } from 'node:util'
import { evaluateManagedRollback } from './prompt-managed-match.mjs'
import { evaluateNativePrompt } from './prompt-native-match.mjs'
import { evaluateDshReaction } from './reaction-source-match.mjs'
import { fileWork } from './source-anchor.mjs'

const root = fileURLToPath(new URL('../../../', import.meta.url))
const { values } = parseArgs({
  options: {
    baseline: { type: 'string' },
    analyzer: { type: 'string' },
    'agent-only': { type: 'boolean' },
  },
})
function node(args) {
  return execFileSync(process.execPath, args, {
    cwd: root,
    encoding: 'utf8',
    timeout: 120_000,
    maxBuffer: 16 * 1024 * 1024,
  })
}

const runtime = JSON.parse(
  node([
    fileURLToPath(new URL('oracle.mjs', import.meta.url)),
    ...(values['agent-only'] ? ['--agent-only'] : []),
  ]),
)
const digest = (bytes) => createHash('sha256').update(bytes).digest('hex')
const manifestBytes = readFileSync(new URL('manifest.json', import.meta.url))
assert.equal(digest(manifestBytes), runtime.manifestDigest)
const manifest = JSON.parse(manifestBytes)
const { sourceSha256 } = runtime.sourceProfile
assert.deepEqual(Object.keys(sourceSha256).sort(), Object.keys(manifest.sourceSha256).sort())
function assertProfileSources() {
  for (const [file, expected] of Object.entries(sourceSha256)) {
    const actual = digest(readFileSync(resolve(root, file)))
    assert.equal(actual, expected, 'Comparison source changed since runtime observation: ' + file)
  }
}
const observed = new Map(runtime.observations.map((row) => [row.id, row]))
const cases = manifest.cases
  .filter(({ id }) => observed.has(id))
  .map((row) => ({
    ...row,
    // Async ownership is expressed at the originating work site, while the runtime subject
    // also carries the enclosing registration. Both byte-exact sites preceded analysis.
    ...(row.property === 'async-work-ownership' && {
      anchor: { text: row.id === 'agent-file-tool' ? fileWork.wrapper : row.subject },
    }),
  }))
assert.equal(cases.length, observed.size)
const scratch = mkdtempSync(join(tmpdir(), 'cordis-application-lifetime-'))
try {
  const path = join(scratch, 'evaluation.json')
  assertProfileSources()
  writeFileSync(path, JSON.stringify({ ...manifest, sourceSha256, cases }))
  const report = JSON.parse(
    node([
      'benchmarks/lifecycle-accuracy.mjs',
      '--manifest',
      path,
      '--split',
      'holdout',
      ...(values.baseline ? ['--baseline', resolve(values.baseline)] : []),
      ...(values.analyzer ? ['--analyzer', resolve(values.analyzer)] : []),
    ]),
  )
  for (const result of [report.baseline, report.candidate].filter(Boolean)) {
    for (const [index, row] of result.cases.entries()) {
      const actual = observed.get(row.id)
      assert.equal(row.id, cases[index].id)
      assert.equal(row.truth, actual.truth)
      assert.equal(row.file, actual.file)
      assert.equal(row.sourceDigest, actual.sourceDigest)
      if (row.id === 'agent-file-tool') {
        const { enclosing, wrapper, work } = actual.observed
        assert.equal(enclosing.line, actual.line)
        assert.equal(work.line, actual.subjectLine)
        assert.equal(row.line, wrapper.line)
        if (row.verdict === 'verified') {
          assert.equal(row.conditionalOn, 'admitted-invocation')
          assert.equal(row.evidence.kind, 'async-work-ownership')
          assert.equal(row.evidence.ownership, 'framework-resource')
          assert.equal(row.evidence.admission, 'conditional-on-success')
          const sameSite = (site, expected) =>
            ['file', 'line', 'column'].every((part) => site[part] === expected[part])
          assert.ok(
            sameSite(row.evidence.site, work),
            'The verified site must be the exact admitted acquire.',
          )
          assert.ok(
            row.evidence.helpers.some((site) => sameSite(site, wrapper)),
            'Expected the actual joined wrapper.',
          )
        }
      } else {
        assert.equal(
          row.line,
          row.property === 'async-work-ownership' ? actual.subjectLine : actual.line,
        )
      }
    }
    result.verifiedConditional = result.cases
      .filter(({ verdict, conditionalOn }) => verdict === 'verified' && conditionalOn)
      .map(({ id, conditionalOn }) => ({ id, conditionalOn }))
  }
  const defaultAnalyzer = resolve(root, 'packages/eslint-plugin-cordis/lib/analyzer/index.js')
  const candidate = values.analyzer ?? defaultAnalyzer
  const row = cases.find(({ id }) => id === 'native-prompt-rollback')
  const native = (analyzer) => evaluateNativePrompt(root, resolve(analyzer), row, observed.get(row.id))
  const nativeRollback = {
    case: row.id,
    ...(values.baseline && { baseline: await native(values.baseline) }),
    candidate: await native(candidate),
  }
  const managed = cases.find(({ id }) => id === 'managed-prompt-rollback')
  const evaluateManaged = (analyzer) =>
    evaluateManagedRollback(root, resolve(analyzer), managed, observed.get(managed.id))
  const managedRollback = {
    case: managed.id,
    ...(values.baseline && { baseline: await evaluateManaged(values.baseline) }),
    candidate: await evaluateManaged(candidate),
  }
  const dsh = cases.find(({ id }) => id === 'dsh-scope-withdrawal')
  const evaluateReaction = (analyzer) =>
    evaluateDshReaction(root, resolve(analyzer), dsh, observed.get(dsh.id))
  const reactionSource = dsh && {
    case: dsh.id,
    ...(values.baseline && { baseline: await evaluateReaction(values.baseline) }),
    candidate: await evaluateReaction(candidate),
  }
  assertProfileSources()
  process.stdout.write(
    JSON.stringify(
      {
        runtime,
        static: report,
        nativeRollback,
        managedRollback,
        ...(reactionSource && { reactionSource }),
      },
      null,
      2,
    ) + '\n',
  )
} finally {
  rmSync(scratch, { recursive: true, force: true })
}
