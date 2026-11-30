import { test } from 'node:test'
import * as api from 'cordis-safe'
import {
  runInheritedChoiceEvidence,
  runOptionalInheritedBegin,
  runScopedBeginEvidence,
} from '../../verification/conformance/scoped-begin-evidence.mjs'

test('duplicate scoped deployments rebind inherited services and keep private ancestry', async () => {
  await runScopedBeginEvidence(api)
})

test('reentrant retirement prevents a child from beginning with a stale inherited optional', async () => {
  await runOptionalInheritedBegin(api)
})

test('a live fallback is inherited only after the parent rebuilds', async () => {
  await runOptionalInheritedBegin(api, { withFallback: true })
})

test('ordinary children inherit genuine absence, a unique winner, and absence during a tie', async () => {
  await runInheritedChoiceEvidence(api)
})
