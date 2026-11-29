import assert from 'node:assert/strict'
import { test } from 'node:test'
import * as cordisSafe from 'cordis-safe'
import { runPendingReactionEvidence } from '../../verification/conformance/reaction-pending-evidence.mjs'
import { runPendingSameSlotEvidence } from '../../verification/conformance/reaction-restart-evidence.mjs'

test('the active pump can remove an unbegun reaction or begin it after an earlier root', async () => {
  const { closed, started } = await runPendingReactionEvidence(cordisSafe)
  assert.equal(closed.waiting.phase, 'waiting')
  assert.equal(closed.beginAt, -1)
  assert.ok(closed.attachAt < closed.subjectCloseAt && closed.subjectCloseAt < closed.removeAt)
  assert.ok(closed.removeAt < closed.subjectCleanAt)
  assert.ok(closed.removalInChronology < closed.cleanupQueued)

  assert.equal(started.waiting.phase, 'waiting')
  assert.ok(started.attachAt < started.unrelatedBeginAt && started.unrelatedReady < started.beginAt)
  const { service, subject } = started.attachment
  assert.deepEqual(started.trace[started.beginAt].view, [[service, subject]])
  assert.notEqual(started.peerGeneration, subject)
})

test('a same-slot restart fences the old subject while a live peer serves SQLite reads', async () => {
  const { checkpoints } = await runPendingSameSlotEvidence(cordisSafe)
  assert.ok(checkpoints.close < checkpoints.overlapBegin && checkpoints.overlapBegin < checkpoints.ack)
  assert.ok(checkpoints.finish < checkpoints.rebegin)
})
