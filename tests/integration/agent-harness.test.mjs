import assert from 'node:assert/strict'
import { test } from 'node:test'
import { runAgentHarnessEvidence } from '../../examples/agent-harness/acceptance.ts'

test(
  'managed and native Agent Harnesses complete the same SQLite, policy, tool and reload workflow',
  { timeout: 20_000 },
  async () => {
    const evidence = await runAgentHarnessEvidence()
    assert.ok(evidence.trace.length > 0)
    assert.deepEqual(evidence.managedActions, evidence.nativeActions)
  },
)
