import assert from 'node:assert/strict'
import { execFileSync } from 'node:child_process'
import { realpathSync } from 'node:fs'
import { resolve } from 'node:path'
import test from 'node:test'
import { fileURLToPath } from 'node:url'
import { analyzeProject } from '../../packages/eslint-plugin-cordis/lib/analyzer/index.js'

const root = fileURLToPath(new URL('../../', import.meta.url))
const oracle = resolve(root, 'benchmarks/corpora/application-lifetime/oracle.mjs')

test('the workspace acquisition has a joined source owner and distinct old and fresh file receipts', () => {
  const { observations } = JSON.parse(
    execFileSync(process.execPath, [oracle, '--agent-only'], {
      cwd: root,
      timeout: 20_000,
      encoding: 'utf8',
    }),
  )
  const row = observations.find(({ id }) => id === 'agent-file-tool')
  assert.equal(row.truth, 'satisfies')
  const { wrapper, work, heldFile, freshFile, physical } = row.observed
  const report = analyzeProject(resolve(root, 'examples/agent-harness/tsconfig.json'), {
    mode: 'effects',
  })
  const source = realpathSync(resolve(root, row.file))
  const facts = report.obligations.filter(
    ({ kind, evidence }) =>
      kind === 'direct-effects' &&
      evidence.kind === 'async-work-ownership' &&
      evidence.ownership === 'framework-resource' &&
      realpathSync(evidence.site.file) === source,
  )
  assert.equal(facts.length, 1)
  const [fact] = facts
  assert.equal(fact.phase, 'handler')
  assert.equal(fact.verdict, 'verified')
  assert.equal(fact.conditionalOn, 'admitted-invocation')
  assert.equal(fact.evidence.admission, 'conditional-on-success')
  assert.equal(fact.evidence.helpers.length, 1)
  for (const [site, observed] of [
    [fact.evidence.site, work],
    [fact.evidence.helpers[0], wrapper],
  ]) {
    assert.equal(realpathSync(site.file), realpathSync(resolve(root, observed.file)))
    assert.deepEqual([site.line, site.column], [observed.line, observed.column])
  }
  assert.notEqual(heldFile.call.call, freshFile.call.call)
  assert.equal(heldFile.released.action.ticket, freshFile.released.action.ticket)
  for (const frame of [heldFile, freshFile]) {
    assert.equal(frame.released.call, frame.call.call)
    assert.equal(frame.acknowledged.call, frame.call.call)
  }
  assert.ok(freshFile.offsets.at(-1) < heldFile.offsets.at(-1))
  assert.deepEqual(physical, [
    'open:review:reader-blue',
    'open:fresh:reader-green',
    'close:fresh:reader-green',
    'close:review:reader-blue',
  ])
})
