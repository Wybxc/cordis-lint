import assert from 'node:assert/strict'
import { execFileSync } from 'node:child_process'
import { mkdtempSync, readFileSync, rmSync, writeFileSync } from 'node:fs'
import { tmpdir } from 'node:os'
import { join, resolve } from 'node:path'
import { fileURLToPath } from 'node:url'
import { parseArgs } from 'node:util'
import { evaluateNativePrompt } from './prompt-native-match.mjs'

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
const manifest = JSON.parse(readFileSync(new URL('manifest.json', import.meta.url), 'utf8'))
const observed = new Map(runtime.observations.map((row) => [row.id, row]))
const cases = manifest.cases
  .filter(({ id }) => observed.has(id))
  .map((row) => ({
    ...row,
    // Async ownership is expressed at the originating work site, while the runtime subject
    // also carries the enclosing registration. Both byte-exact sites preceded analysis.
    ...(row.property === 'async-work-ownership' && { anchor: { text: row.subject } }),
  }))
assert.equal(cases.length, observed.size)
const scratch = mkdtempSync(join(tmpdir(), 'cordis-application-lifetime-'))
try {
  const path = join(scratch, 'evaluation.json')
  writeFileSync(path, JSON.stringify({ ...manifest, cases }))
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
      assert.equal(row.line, row.property === 'async-work-ownership' ? actual.subjectLine : actual.line)
    }
    result.verifiedConditional = result.cases
      .filter(({ verdict, conditionalOn }) => verdict === 'verified' && conditionalOn)
      .map(({ id, conditionalOn }) => ({ id, conditionalOn }))
  }
  const row = cases.find(({ id }) => id === 'native-prompt-rollback')
  const native = (analyzer) => evaluateNativePrompt(root, resolve(analyzer), row, observed.get(row.id))
  const nativeRollback = {
    case: row.id,
    ...(values.baseline && { baseline: await native(values.baseline) }),
    candidate: await native(
      values.analyzer ?? resolve(root, 'packages/eslint-plugin-cordis/lib/analyzer/index.js'),
    ),
  }
  process.stdout.write(JSON.stringify({ runtime, static: report, nativeRollback }, null, 2) + '\n')
} finally {
  rmSync(scratch, { recursive: true, force: true })
}
