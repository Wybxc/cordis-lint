import { test } from 'node:test'
import * as api from 'cordis-safe'
import { runPublicationCutEvidence } from '../../verification/conformance/publication-cut-evidence.mjs'

for (const throughRelay of [false, true]) {
  const path = throughRelay ? 'transitive' : 'direct'
  test(
    `publication closes ${path} stale bindings before cancellation can reenter`,
    { timeout: 5_000 },
    async () => {
      await runPublicationCutEvidence(api, { throughRelay })
    },
  )
}
