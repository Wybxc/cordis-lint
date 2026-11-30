import assert from 'node:assert/strict'
import { test } from 'node:test'
import { runPrimeMemoryWorkerEvidence } from './compare.mjs'

test(
  'published Prime Memory data survives a managed startup failure and retry',
  { timeout: 15_000 },
  async () => {
    const { business, nativeFailure, managedFailure } = await runPrimeMemoryWorkerEvidence()
    assert.equal(business.size, 1)
    assert.equal(business.patched, true)
    assert.deepEqual(business.before.metadata, { cue: 'before' })
    assert.deepEqual(business.after.metadata, { cue: 'after' })
    assert.equal(business.before.content, business.after.content)
    assert.equal(nativeFailure.code, managedFailure.code)
    assert.ok(nativeFailure.liveAfterFailure > 0)
    assert.equal(managedFailure.acquiredWorker, managedFailure.exitedWorker)
    assert.ok(managedFailure.physicalExit <= managedFailure.released)
  },
)
