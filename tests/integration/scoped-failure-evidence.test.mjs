import { test } from 'node:test'
import * as api from 'cordis-safe'
import {
  runScopedFailureEvidence,
  runScopedPendingFailureRestartEvidence,
  runScopedSupersededFailureEvidence,
} from '../../verification/conformance/scoped-failure-evidence.mjs'

test('scoped failure rolls back both staged exports and retries on a changed view or explicit restart', async () => {
  await runScopedFailureEvidence(api)
})

test(
  'superseded startup compensates its prepared lease and saves the current driver failure',
  { timeout: 15_000 },
  async () => {
    await runScopedSupersededFailureEvidence(api)
  },
)

test(
  'restart during failed cleanup waits for the old lease before the same-view activation',
  { timeout: 15_000 },
  async () => {
    await runScopedPendingFailureRestartEvidence(api)
  },
)
