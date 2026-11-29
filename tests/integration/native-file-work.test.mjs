import assert from 'node:assert/strict'
import { execFileSync } from 'node:child_process'
import { fileURLToPath } from 'node:url'
import { test } from 'node:test'

test('file completion evidence discriminates physical work in real selected handlers', () => {
  const root = fileURLToPath(new URL('../../', import.meta.url))
  const script = fileURLToPath(
    new URL('../../benchmarks/corpora/native-file-work/compare.mjs', import.meta.url),
  )
  const report = JSON.parse(
    execFileSync(process.execPath, [script], {
      cwd: root,
      encoding: 'utf8',
      timeout: 20_000,
    }),
  )
  assert.equal(report.runtime.results.length, 9)
  const rows = Object.fromEntries(
    report.static.candidate.cases.map((row) => [row.id.split('/').at(-1), row]),
  )
  for (const id of ['direct-drop', 'record-unrelated', 'reexport-drop']) {
    assert.equal(rows[id].verdict, 'refuted')
    const { evidence } = rows[id]
    assert.equal(evidence.operation, 'node:fs/promises.open')
    assert.equal(evidence.completion, 'detached')
    assert.equal(evidence.assumption, 'standard-node-file-intrinsics')
  }
  assert.equal(rows['record-unrelated'].evidence.promiseAssumption, 'standard-promise-intrinsics')
  for (const id of ['forward-return', 'record-return']) {
    assert.equal(rows[id].verdict, 'verified')
    assert.equal(rows[id].evidence.completion, 'joined')
  }
  assert.equal(rows['same-name-decoy'].verdict, 'unrecognized')
  assert.equal(rows['external-handoff'].verdict, 'unknown')
  assert.equal(rows['external-handoff'].evidence.completion, 'unresolved')
  assert.equal(rows['managed-drop'].evidence.ownership, 'framework-resource')
  assert.equal(rows['split-release'].truth, 'out-of-scope')
})
