import { test } from 'node:test'
import { runManagedUpdaterEvidence } from '../../examples/dsh-windows-mcp/fixture/managed-evidence.mjs'

test(
  'a late mirror or a cancelled worker cannot start an unowned installation',
  { timeout: 20_000 },
  async () => {
    await runManagedUpdaterEvidence()
  },
)
