import assert from 'node:assert/strict'
import { test } from 'node:test'
import { runGroupedSettlementEvidence } from '../../examples/agent-harness/grouped-settlement-evidence.ts'

test('current HTTP readiness, retired draft drainage, and owner retirement have distinct boundaries', async () => {
  const { checkpoints, chronologicalTrace } = await runGroupedSettlementEvidence()
  const enrolled = chronologicalTrace.find(
    ({ kind, event }) => kind === 'reactive' && event.kind === 'watch-group',
  )
  assert.ok(enrolled)
  const { watch, owner } = enrolled.event
  const eventsBefore = (point) =>
    chronologicalTrace
      .slice(0, checkpoints[point])
      .flatMap(({ kind, event }) => (kind === 'reactive' && event.watch === watch ? [event] : []))
  const leaseWord = (events, draft) =>
    events
      .filter((event) => event.kind === 'lease' && event.draft === draft)
      .map(({ ticket, action }) => `${ticket}:${action}`)
  const cleanup = ['1:claim', '1:released', '0:claim', '0:released']

  const serving = eventsBefore('activeObsolete')
  const active = serving.findLast(({ kind }) => kind === 'publish')
  assert.ok(active)
  const superseded = serving.find(({ kind, draft }) => kind === 'attempt' && draft === active.draft - 1)
  assert.ok(superseded)
  assert.equal(leaseWord(serving, superseded.draft).at(-1), '1:start')
  assert.ok(serving.some(({ kind, draft }) => kind === 'retire' && draft === 0))

  const afterDrain = eventsBefore('retiredDrainedWhileServing')
  for (const draft of [0, superseded.draft]) {
    assert.deepEqual(leaseWord(afterDrain, draft).slice(-4), cleanup)
    assert.ok(afterDrain.some((event) => event.kind === 'finish' && event.draft === draft))
  }
  const currentCall = afterDrain.findLast(
    ({ kind, draft }) => kind === 'call' && draft === active.draft,
  )
  assert.ok(currentCall)
  assert.ok(
    !afterDrain.some(
      ({ kind, draft, call }) => kind === 'ack' && draft === active.draft && call === currentCall.call,
    ),
  )
  assert.ok(leaseWord(afterDrain, active.draft).every((action) => !action.endsWith(':claim')))

  const awaitingLease = eventsBefore('ownerOnlyObsolete')
  const finalDraft = awaitingLease.findLast(({ kind }) => kind === 'attempt')
  assert.ok(finalDraft)
  assert.deepEqual(leaseWord(awaitingLease, active.draft).slice(-4), cleanup)
  assert.equal(leaseWord(awaitingLease, finalDraft.draft).at(-1), '1:start')

  const final = eventsBefore('ownerFinished')
  assert.deepEqual(leaseWord(final, finalDraft.draft).slice(-5), ['1:acquired', ...cleanup])
  assert.ok(final.some(({ kind, draft }) => kind === 'finish' && draft === finalDraft.draft))
  assert.ok(
    chronologicalTrace
      .slice(checkpoints.ownerOnlyObsolete, checkpoints.ownerFinished)
      .some(
        ({ kind, event }) =>
          kind === 'lifecycle' && event.kind === 'finish' && event.generation === owner,
      ),
  )
})
