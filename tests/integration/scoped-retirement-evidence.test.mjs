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

test('a retired child stops serving before the old parent generation drains', async () => {
  await runScopedCutEvidence(api)
})

test('parent retirement removes a child that has not begun activation', async () => {
  await runScopedUnbegunChildEvidence(api)
})
