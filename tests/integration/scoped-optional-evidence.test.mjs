import { test } from 'node:test'
import * as api from 'cordis-safe'
import {
  runScopedOptionalChildEvidence,
  runScopedOptionalEvidence,
} from '../../verification/conformance/scoped-optional-evidence.mjs'

test(
  'HTTP search rebinds optional providers and preserves a held request’s captured index',
  { timeout: 20_000 },
  async () => {
    await runScopedOptionalEvidence(api)
  },
)

test('a spawned search page inherits its parent’s optional global selection and private workspace', async () => {
  await runScopedOptionalChildEvidence(api)
})
