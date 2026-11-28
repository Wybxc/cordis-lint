import { test } from 'node:test'
import * as api from 'cordis-safe'
import {
  runOptionalInheritedBegin,
  runScopedBeginEvidence,
} from '../../verification/conformance/scoped-begin-evidence.mjs'

test('duplicate scoped deployments rebind inherited services and keep private ancestry', async () => {
  await runScopedBeginEvidence(api)
})

test('reentrant retirement permits an absent inherited optional dependency', async () => {
  await runOptionalInheritedBegin(api)
})
