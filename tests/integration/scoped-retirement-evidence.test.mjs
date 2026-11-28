import { test } from 'node:test'
import * as api from 'cordis-safe'
import {
  runScopedCutEvidence,
  runScopedUnbegunChildEvidence,
} from '../../verification/conformance/scoped-cut-evidence.mjs'
import { runScopedRetirementEvidence } from '../../verification/conformance/scoped-retirement-evidence.mjs'

test('scoped retirement respects root reuse, in-flight holds, and nested cleanup order', async () => {
  await runScopedRetirementEvidence(api)
})

test('fallback during retirement settles to the same public results as fresh assembly', async () => {
  await runScopedCutEvidence(api)
})

test('parent retirement removes a child that has not begun activation', async () => {
  await runScopedUnbegunChildEvidence(api)
})
