import assert from 'node:assert/strict'
import { execFileSync } from 'node:child_process'
import { readFileSync } from 'node:fs'
import { resolve } from 'node:path'
import { fileURLToPath } from 'node:url'
import { test } from 'node:test'
import { evaluateNativePrompt } from '../../benchmarks/corpora/application-lifetime/prompt-native-match.mjs'

const root = fileURLToPath(new URL('../../', import.meta.url))
const corpus = new URL('../../benchmarks/corpora/application-lifetime/', import.meta.url)

test('native prompt rollback has an Unknown source candidate and a same-path observed witness', async () => {
  const manifest = JSON.parse(readFileSync(new URL('manifest.json', corpus), 'utf8'))
  const row = manifest.cases.find(({ id }) => id === 'native-prompt-rollback')
  const runtime = JSON.parse(
    execFileSync(process.execPath, [fileURLToPath(new URL('oracle.mjs', corpus)), '--agent-only'], {
      cwd: root,
      timeout: 20_000,
      encoding: 'utf8',
    }),
  )
  const observed = runtime.observations.find(({ id }) => id === row.id)
  assert.equal(observed.truth, 'violates')
  const { late, repaired } = observed.observed.receipt
  assert.equal(late.chronology.at(-1).kind, 'notified')
  assert.ok(repaired.absent.some(({ kind, matchedHits }) => kind === 'notified' && matchedHits === 0))
  assert.equal(repaired.chronology.find(({ kind }) => kind === 'release-return').value.present, false)
  const analyzer = resolve(root, 'packages/eslint-plugin-cordis/lib/analyzer/index.js')
  const matched = await evaluateNativePrompt(root, analyzer, row, observed)
  assert.equal(matched.status, 'corroborated')
  assert.equal(matched.code, 'CL4004')
  assert.equal(matched.sourceVerdict, 'unknown')
  assert.equal(matched.ranges.insertion.line, observed.subjectLine)

  const altered = structuredClone(observed)
  const enrolled = altered.observed.receipt.late.absent.find(
    ({ kind }) => kind === 'late-enrollment-call',
  )
  enrolled.at = matched.ranges.interruption
  await assert.rejects(evaluateNativePrompt(root, analyzer, row, altered), assert.AssertionError)
})
