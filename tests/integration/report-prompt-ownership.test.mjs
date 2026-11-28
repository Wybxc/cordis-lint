import { test } from 'node:test'
import { runPromptOwnershipEvidence } from '../../examples/agent-harness/prompt-ownership-evidence.mjs'

test('dsh prompt failure withdraws the owned notification and keeps stable section names', async () => {
  await runPromptOwnershipEvidence()
})
