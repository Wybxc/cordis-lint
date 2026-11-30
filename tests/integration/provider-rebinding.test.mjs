import assert from 'node:assert/strict'
import { test } from 'node:test'
import * as api from 'cordis-safe'
import { runProviderRebindingEvidence } from '../../verification/conformance/provider-rebinding.mjs'

test('qualified provider rebinding preserves entered HTTP calls and their SQLite generation', async () => {
  const { checkpoints, trace } = await runProviderRebindingEvidence(api)
  assert.equal(trace.length, checkpoints.finished)
})
