import { test } from 'node:test'
import * as api from '../lib/index.js'
import { runReentrantPendingReactionEvidence } from '../../../verification/conformance/reaction-pending-evidence.mjs'

for (const variant of ['owner ancestor', 'subject', 'unrelated work']) {
  test(`pending nested reaction rechecks its captures after reentrant retirement of ${variant}`, () =>
    runReentrantPendingReactionEvidence(api, variant))
}
