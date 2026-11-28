import { test } from 'node:test'
import * as api from 'cordis-safe'
import {
  runNativeOrderedContinuationEvidence,
  runOrderedContinuationEvidence,
} from '../../verification/conformance/ordered-continuation-evidence.mjs'

test(
  'native Cordis withdraws an audit middleware but closes SQLite ahead of held continuations',
  { timeout: 15_000 },
  async () => {
    await runNativeOrderedContinuationEvidence()
  },
)

test(
  'ordered HTTP middleware holds the exact SQLite lease across either next-retirement ordering',
  { timeout: 15_000 },
  async () => {
    await runOrderedContinuationEvidence(api)
  },
)
