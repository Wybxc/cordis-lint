import assert from 'node:assert/strict'
import { test } from 'node:test'
import { runPromptPublicationEvidence } from '../../examples/agent-harness/prompt-publication-evidence.ts'

test('prompt publication rejects stale drafts in one source generation and drains the admitted HTTP view', async () => {
  const { dynamic, staticAssembly } = await runPromptPublicationEvidence()
  const { reactiveTrace: events, checkpoints, failures } = dynamic
  const watches = events.filter(({ kind }) => kind === 'watch')
  assert.equal(watches.length, 1)
  assert.equal(watches[0].provider, dynamic.provider)

  const ABA = events.slice(checkpoints.heldA.reactive, checkpoints.latestPublished.reactive)
  const revisions = events
    .slice(checkpoints.heldBaseline.reactive, checkpoints.latestPublished.reactive)
    .filter(({ kind }) => kind === 'revision')
  assert.equal(revisions.length, 3)
  assert.deepEqual(revisions[0].tokens, revisions[2].tokens)
  assert.notDeepEqual(revisions[0].tokens, revisions[1].tokens)
  assert.ok(ABA.some(({ kind, revision }) => kind === 'publish' && revision === revisions[2].revision))
  assert.ok(
    events
      .slice(checkpoints.latestPublished.reactive, checkpoints.staleCompensated.reactive)
      .every(({ kind }) => kind !== 'publish'),
  )
  assert.equal(checkpoints.ownerClosing.reactive, checkpoints.afterRetiredInput.reactive)
  assert.ok(
    events
      .slice(checkpoints.ownerClosing.reactive)
      .every(({ kind }) => kind !== 'attempt' && kind !== 'call' && kind !== 'publish'),
  )
  const currentFault = failures.find(({ at }) => at === checkpoints.currentFailure.reactive)?.reports
  assert.equal(currentFault?.length, 1)
  assert.match(String(currentFault[0].error), /duplicate/i)
  assert.deepEqual(failures.find(({ at }) => at === checkpoints.recovered.reactive)?.reports, [])
  assert.deepEqual(dynamic.fresh, staticAssembly.fresh)
})
