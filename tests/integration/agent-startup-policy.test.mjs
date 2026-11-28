import assert from 'node:assert/strict'
import { test } from 'node:test'
import { runAgentStartupPolicyEvidence } from '../../examples/agent-harness/policy-startup-evidence.ts'

test(
  'startup seals SQLite policy, compensates an obsolete index, and preserves an admitted tool',
  { timeout: 20_000 },
  async () => {
    const evidence = await runAgentStartupPolicyEvidence()
    assert.equal(evidence.trace.filter(({ kind }) => kind === 'snapshot-read').length, 3)
    assert.deepEqual(evidence.managed.outcomes, evidence.native.outcomes)
  },
)
