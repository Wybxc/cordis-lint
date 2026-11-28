import assert from 'node:assert/strict'
import { test } from 'node:test'
import {
  runCatalogAssemblyEvidence,
  runOptionalCatalogAssemblyEvidence,
} from '../../examples/agent-harness/catalog-assembly-evidence.mjs'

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

test(
  'a late catalog export rebuilds the optional parent and inherited reader after the old HTTP call drains',
  { timeout: 20_000 },
  async () => {
    const { dynamic, staticAssembly, nativeDynamic } = await runOptionalCatalogAssemblyEvidence()
    const { absent, present } = dynamic.optionalCaptures
    assert.equal(dynamic.trace[dynamic.staleOptionalCut - 1].kind, 'publish')
    assert.equal(dynamic.trace[dynamic.staleOptionalCut].kind, 'close')
    assert.ok(dynamic.staleOptionalCut < dynamic.repairedOptionalCut)
    assert.equal(absent.search, undefined)
    assert.ok(present.search)
    assert.deepEqual(present.parent.view.at(-1), present.search)
    assert.deepEqual(present.child.view.at(-1), present.search)
    assert.deepEqual(dynamic.optionalChange.oldResponse, nativeDynamic.optionalChange.oldResponse)
    assert.equal(dynamic.optionalChange.oldResponse.body.selected, false)
    assert.equal(dynamic.observations.index.body.selected, true)
    assert.deepEqual(dynamic.observations, staticAssembly.observations)
    assert.deepEqual(dynamic.rootManifest, staticAssembly.rootManifest)
  },
)
