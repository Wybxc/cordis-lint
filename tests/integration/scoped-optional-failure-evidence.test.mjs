import { test } from 'node:test'
import * as api from 'cordis-safe'
import {
  runScopedOptionalFailureEvidence,
  runScopedOptionalSupersededFailureEvidence,
} from '../../verification/conformance/scoped-optional-failure-evidence.mjs'

test('optional failure retries only on captured-view change and rolls back every draft', async () => {
  await runScopedOptionalFailureEvidence(api)
})

test(
  'optional publication diverts a late startup refusal but records rejection in the current view',
  { timeout: 15_000 },
  async () => {
    await runScopedOptionalSupersededFailureEvidence(api)
  },
)
