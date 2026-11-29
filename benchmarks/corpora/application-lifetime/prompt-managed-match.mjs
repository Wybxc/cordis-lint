import assert from 'node:assert/strict'
import { createHash } from 'node:crypto'
import { readFileSync, realpathSync } from 'node:fs'
import { resolve } from 'node:path'
import { pathToFileURL } from 'node:url'

const premises = Object.freeze({
  'registration-admitted':
    'The authored registration is reached and its exact token is owned by the failed generation.',
  'acquisition-driver-threw':
    'The authored managed driver reaches the occupied host site, its effect ends unsuccessfully, and the same activation faults.',
  'failed-episode-cleaned':
    'The failed generation claims and undoes the exact token before cleanup finishes. Later dispatch selects distinct surviving owners.',
})

export function matchManagedRollback(obligation, observed, filename, source) {
  assert.equal(observed.id, 'managed-prompt-rollback')
  assert.equal(createHash('sha256').update(source).digest('hex'), observed.sourceDigest)
  const { sourceDigest, sites, failed, selection, mutations } = observed.observed
  assert.equal(sourceDigest, observed.sourceDigest)
  assert.equal(sites.activation.line, observed.line)
  assert.equal(sites.registration.line, observed.subjectLine)
  if (!obligation) return { status: 'unrecognized' }
  assert.equal(obligation.kind, 'direct-effects')
  assert.equal(obligation.phase, 'activation')
  assert.equal(obligation.check, 'staged-rollback')
  assert.equal(obligation.verdict, 'verified')
  assert.equal(obligation.conditionalOn, 'activation-driver-failure')
  const { evidence } = obligation
  assert.equal(evidence.kind, 'managed-staged-rollback')
  assert.deepEqual(evidence.premises, Object.keys(premises))
  function matchAt(actual, site) {
    assert.equal(realpathSync(actual.file), filename)
    assert.equal(actual.line, site.line)
    assert.equal(actual.column, site.column)
  }
  matchAt(obligation, sites.registration)
  for (const [name, site] of Object.entries(sites)) matchAt(evidence[name], site)

  const { losing, claim, undo, runtimeFault } = failed
  assert.deepEqual(failed.enrollment.receipt.value, losing)
  assert.equal(losing.generation, runtimeFault.value.generation)
  assert.equal(failed.effects.at(-1).successful, false)
  for (const compensation of [claim, undo]) {
    assert.equal(compensation.generation, losing.generation)
    assert.equal(compensation.token, losing.token)
  }
  assert.ok(
    failed.indices.every((index, position) => !position || index > failed.indices[position - 1]),
  )
  assert.ok(!selection.selected.registrations.includes(losing.token))
  assert.deepEqual(
    selection.selected.registrations,
    selection.survivors.map(({ registration }) => registration.token),
  )
  assert.ok(mutations.length >= 2 && mutations.every(({ rejected }) => rejected === true))
  return {
    status: 'corroborated-conditional',
    claim: obligation.check,
    verdict: obligation.verdict,
    conditionalOn: obligation.conditionalOn,
    sites,
    dischargedForThisRun: premises,
  }
}

export async function evaluateManagedRollback(root, analyzer, row, observed) {
  const { analyzeProject } = await import(pathToFileURL(analyzer))
  const project = resolve(root, row.project)
  const report = analyzeProject(project, { mode: 'effects' })
  const filename = realpathSync(resolve(root, row.file))
  const obligations = report.obligations.filter(
    (obligation) => obligation.check === 'staged-rollback' && obligation.file === filename,
  )
  assert.ok(
    obligations.length <= 1,
    'Expected at most one staged-rollback claim in the frozen application.',
  )
  return matchManagedRollback(obligations[0], observed, filename, readFileSync(filename, 'utf8'))
}
