import { test } from 'node:test'
import * as api from 'cordis-safe'
import { runLocalScopeEvidence } from '../../verification/conformance/local-scope-evidence.mjs'

test(
  'structured HTTP export scopes join detached children and compensate cancelled file acquisitions',
  { timeout: 25_000 },
  async () => {
    await runLocalScopeEvidence(api)
  },
)
