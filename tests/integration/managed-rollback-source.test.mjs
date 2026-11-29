import assert from 'node:assert/strict'
import { execFileSync } from 'node:child_process'
import { readFileSync } from 'node:fs'
import { resolve } from 'node:path'
import { fileURLToPath } from 'node:url'
import { test } from 'node:test'
import { evaluateManagedRollback } from '../../benchmarks/corpora/application-lifetime/prompt-managed-match.mjs'

const root = fileURLToPath(new URL('../../', import.meta.url))
const corpus = new URL('../../benchmarks/corpora/application-lifetime/', import.meta.url)

test('managed rollback corroborates its source conditions with exact runtime receipts', async () => {
  const manifest = JSON.parse(readFileSync(new URL('manifest.json', corpus), 'utf8'))
  const row = manifest.cases.find(({ id }) => id === 'managed-prompt-rollback')
  const runtime = JSON.parse(
    execFileSync(process.execPath, [fileURLToPath(new URL('oracle.mjs', corpus)), '--agent-only'], {
      cwd: root,
      timeout: 20_000,
      encoding: 'utf8',
    }),
  )
  const observed = runtime.observations.find(({ id }) => id === row.id)
  assert.equal(observed.truth, 'satisfies')
  const analyzer = resolve(root, 'packages/eslint-plugin-cordis/lib/analyzer/index.js')
  const matched = await evaluateManagedRollback(root, analyzer, row, observed)
  assert.equal(matched.status, 'corroborated-conditional')
  assert.equal(matched.conditionalOn, 'activation-driver-failure')
  assert.equal(matched.sites.registration.line, observed.subjectLine)

  const altered = structuredClone(observed)
  const { failed, selection } = altered.observed
  failed.undo.token = selection.survivors[0].registration.token
  await assert.rejects(evaluateManagedRollback(root, analyzer, row, altered), assert.AssertionError)
})
