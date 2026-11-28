import { test } from 'node:test'
import * as api from 'cordis-safe'
import { runStartupIntersection } from '../../verification/conformance/startup-intersection.mjs'

test('subtree retirement waits for real late startup compensation', { timeout: 15_000 }, async () => {
  await runStartupIntersection(api)
})
