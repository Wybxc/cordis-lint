import assert from 'node:assert/strict'
import { test } from 'node:test'
import * as api from 'cordis-safe'
import { runRetirementSchedulingEvidence } from '../../verification/conformance/retirement-scheduling-evidence.mjs'

test('ready retirement work proceeds while independent startup and releases are held', async () => {
  const { trace, generations } = await runRetirementSchedulingEvidence(api)
  const queued = trace.filter(({ kind }) => kind === 'cleanup-queued')
  for (const generation of Object.values(generations)) {
    assert.equal(queued.filter((receipt) => receipt.generation === generation).length, 1)
  }
})
