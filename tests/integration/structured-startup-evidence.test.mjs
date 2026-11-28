import { test } from 'node:test'
import * as api from 'cordis-safe'
import {
  runLeaseFreeStructuredStartupEvidence,
  runMixedStructuredStartupEvidence,
  runStructuredStartupEvidence,
} from '../../verification/conformance/structured-startup-evidence.mjs'

test(
  'structured startup builds SQLite, index and dispatch before switching both HTTP routes',
  { timeout: 25_000 },
  async () => {
    await runStructuredStartupEvidence(api)
  },
)

test('legacy drivers and scoped startup tasks share FIFO admission and reverse cleanup', async () => {
  await runMixedStructuredStartupEvidence(api)
})

test('resource-free startup scopes still require complete provision before publishing', async () => {
  await runLeaseFreeStructuredStartupEvidence(api)
})
