import assert from 'node:assert/strict'
import { test } from 'node:test'
import {
  runPromptBatchPublicationEvidence,
  runPromptPublicationEvidence,
} from '../../examples/agent-harness/prompt-publication-evidence.ts'

test('prompt publication rejects stale drafts in one source generation and drains the admitted HTTP view', async () => {
  const { dynamic, staticAssembly } = await runPromptPublicationEvidence()
  const { reactiveTrace: events, checkpoints, failures } = dynamic
  const watches = events.filter(({ kind }) => kind === 'watch')
  assert.equal(watches.length, 1)
  assert.equal(watches[0].provider, dynamic.provider)

  const { chronologicalTrace: history } = dynamic
  const derivation = history.find(
    ({ kind, event }) => kind === 'lifecycle' && event.kind === 'provide' && event.derive,
  ).event.derive
  const adjacent = history.slice(
    checkpoints.heldBaseline.chronological,
    checkpoints.adjacentWithdrawn.chronological,
  )
  const addition = adjacent.find(
    ({ kind, event }) => kind === 'lifecycle' && event.kind === 'own' && event.data,
  ).event
  assert.deepEqual(addition.binding, [derivation.service, derivation.provider])
  assert.notEqual(addition.data.position, derivation.position)
  assert.equal(addition.data.value, JSON.stringify('B'))
  assert.ok(
    adjacent.some(
      ({ kind, action, generations }) =>
        kind === 'visibility-cut' && action === 'close' && generations.includes(addition.generation),
    ),
  )
  assert.ok(
    adjacent.every(
      ({ kind, event }) =>
        kind !== 'reactive' || !['revision', 'attempt', 'publish'].includes(event.kind),
    ),
  )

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

test('one nested close withdraws both prompt contributors in a single observed revision', async () => {
  const { managed } = await runPromptBatchPublicationEvidence()
  const { chronologicalTrace: history, beforeClose, afterClose } = managed
  const derivation = history.find(
    ({ kind, event }) => kind === 'lifecycle' && event.kind === 'provide' && event.derive,
  ).event.derive
  const observation = history.slice(beforeClose.chronological, afterClose.chronological)
  const cuts = observation.filter(({ kind, action }) => kind === 'visibility-cut' && action === 'close')
  assert.equal(cuts.length, 1)
  assert.equal(new Set(cuts[0].generations).size, 2)

  const removed = history
    .slice(0, beforeClose.chronological)
    .flatMap(({ kind, event }) =>
      kind === 'lifecycle' &&
      event.kind === 'own' &&
      cuts[0].generations.includes(event.generation) &&
      event.data?.position === derivation.position &&
      event.binding[0] === derivation.service &&
      event.binding[1] === derivation.provider
        ? [event.token]
        : [],
    )
  assert.equal(removed.length, 2)
  const initial = managed.reactiveTrace.find(({ kind }) => kind === 'watch')
  assert.ok(removed.every((token) => initial.tokens.includes(token)))
  const updates = observation.filter(
    ({ kind, event }) => kind === 'reactive' && event.kind === 'revision',
  )
  assert.equal(updates.length, 1)
  assert.deepEqual(
    updates[0].event.tokens,
    initial.tokens.filter((token) => !removed.includes(token)),
  )
  const cut = observation.indexOf(cuts[0])
  const update = observation.indexOf(updates[0])
  const done = observation.findIndex(({ kind }, index) => index > cut && kind === 'visibility-end')
  assert.ok(cut < update && update < done)
  assert.deepEqual(managed.resources.attempts, ['B', 'baseline'])
})
