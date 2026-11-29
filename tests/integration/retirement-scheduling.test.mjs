import assert from 'node:assert/strict'
import { test } from 'node:test'
import * as api from 'cordis-safe'
import {
  runRetirementSchedulingEvidence,
  runRoutingCleanupQueueEvidence,
} from '../../verification/conformance/retirement-scheduling-evidence.mjs'
import { runLiveRetirementBarrierEvidence } from '../../verification/conformance/live-retirement-barrier-evidence.mjs'
import { runReentrantCleanupIntakeEvidence } from '../../verification/conformance/reentrant-cleanup-intake.mjs'
import { runReentrantRetirementWaitersEvidence } from '../../verification/conformance/reentrant-retirement-waiters-evidence.mjs'

test('ready retirement work proceeds while independent startup and releases are held', async () => {
  const { trace, generations } = await runRetirementSchedulingEvidence(api)
  const queued = trace.filter(({ kind }) => kind === 'cleanup-queued')
  for (const generation of Object.values(generations)) {
    assert.equal(queued.filter((receipt) => receipt.generation === generation).length, 1)
  }
})

test('projector reentry can queue cleanup and overlapping releases retain FIFO starts', async () => {
  await runRoutingCleanupQueueEvidence(api)
})

test('drainRetired completes while a current publication still serves a request', async () => {
  await runLiveRetirementBarrierEvidence(api)
})

test('reentered retirement intake queues ready work before the pump ends', async () => {
  await runReentrantCleanupIntakeEvidence(api)
})

for (const wait of ['settle', 'drainRetired']) {
  test(`reentrant ${wait} waits for retirement requested during resolution of a prior waiter`, async () => {
    await runReentrantRetirementWaitersEvidence(api, wait)
  })
}
