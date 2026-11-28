import assert from 'node:assert/strict'
import { test } from 'node:test'
import { runCatalogAssemblyEvidence } from '../../examples/agent-harness/catalog-assembly-evidence.mjs'

test(
  'late catalog admission agrees with fresh assembly after the old SQLite lease drains',
  { timeout: 20_000 },
  async () => {
    const { dynamic, staticAssembly } = await runCatalogAssemblyEvidence()
    assert.ok(dynamic.beforeExtension <= dynamic.admission)
    assert.ok(dynamic.admission < dynamic.afterExtension)
    assert.deepEqual(dynamic.observations, staticAssembly.observations)
    assert.deepEqual(dynamic.rootManifest, staticAssembly.rootManifest)
  },
)
