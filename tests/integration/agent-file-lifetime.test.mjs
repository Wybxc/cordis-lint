import assert from 'node:assert/strict'
import test from 'node:test'
import { fileURLToPath } from 'node:url'
import { analyzeProject } from '../../packages/eslint-plugin-cordis/lib/analyzer/index.js'
import {
  assertAgentFileSourceClaim,
  checkAgentFileLifetimeMutants,
  runAgentFileLifetimeEvidence,
  validateAgentFileLifetime,
} from '../../verification/conformance/agent-file-lifetime.mjs'

const project = fileURLToPath(new URL('../../examples/agent-harness/tsconfig.json', import.meta.url))

test(
  'the Agent closes the exact native file before refusal or release, at the selected call and ticket',
  { timeout: 25000 },
  () => {
    const observed = runAgentFileLifetimeEvidence()
    const validated = validateAgentFileLifetime(observed)
    const source = assertAgentFileSourceClaim(validated, analyzeProject(project, { mode: 'effects' }))
    assert.equal(source.conditionalOn, 'native-file-opened')
    assert.deepEqual(checkAgentFileLifetimeMutants(observed, validated), [
      'wrong physical handle',
      'different FileHandle with the same file identity',
      'wrong managed lease receiver',
      'wrong resource ticket',
      'release before physical fulfillment',
    ])
    assert.match(validated.profileDigest, /^[0-9a-f]{64}$/)
  },
)
