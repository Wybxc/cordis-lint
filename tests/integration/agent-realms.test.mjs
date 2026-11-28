import assert from 'node:assert/strict'
import { test } from 'node:test'
import { runAgentRealmEvidence } from '../../examples/agent-harness/realm-evidence.ts'

test(
  'late Alpha tools never enter Beta and both harnesses retain one shared Model generation',
  { timeout: 20_000 },
  async () => {
    const evidence = await runAgentRealmEvidence()
    assert.equal(evidence.managed.modelCalls.length, 11)
    assert.deepEqual(evidence.managed.rows, evidence.native.rows)
  },
)
