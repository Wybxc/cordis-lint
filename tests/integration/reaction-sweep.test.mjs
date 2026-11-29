import { test } from 'node:test'
import * as api from 'cordis-safe'
import {
  runReactionMicrotaskReentryEvidence,
  runReactionSweepEvidence,
} from '../../verification/conformance/reaction-sweep-evidence.mjs'

test('optional-view sweep withdraws nested reactions before unrelated retirement reenters from the abort notification', async () => {
  await runReactionSweepEvidence(api)
})

test('host Microtask init reentry cannot split the watched reaction visibility cut', async () => {
  await runReactionMicrotaskReentryEvidence(api)
})
