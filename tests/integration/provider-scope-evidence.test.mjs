import { test } from 'node:test'
import * as api from 'cordis-safe'
import { runProviderScopeEvidence } from '../../verification/conformance/provider-scope-evidence.mjs'

test(
  'provider invocation uses its captured SQLite and logger bindings through reload and cancellation',
  { timeout: 25_000 },
  async () => {
    await runProviderScopeEvidence(api)
  },
)
