import assert from 'node:assert/strict'
import { test } from 'node:test'
import { prepareSealedSourceCatalog } from '../../verification/conformance/sealed-source-catalog.mjs'
import {
  runSealedSourceCatalogEvidence,
  sealedSourceFixture as sources,
} from '../../verification/conformance/sealed-source-evidence.mjs'

test('a sealed source catalog supplies unbegun rows from the analysed emit and rejects altered bytes before import', async () => {
  const { dynamic, staticAssembly, manifest } = await runSealedSourceCatalogEvidence()
  assert.ok(manifest.digests['app/entry.js'])
  assert.ok(manifest.digests['app/defs.js'])
  assert.ok(manifest.digests['runtime/lib/index.js'])
  assert.ok(
    dynamic.beforeExtension < dynamic.afterExtension && dynamic.afterExtension < dynamic.settled,
  )
  const declaredBefore = new Set(
    dynamic.trace
      .slice(0, dynamic.beforeExtension)
      .filter(({ kind }) => kind === 'declare')
      .map(({ component }) => component),
  )
  assert.equal(
    dynamic.sourceRows.filter(({ component, observed }) => declaredBefore.has(component) && !observed)
      .length,
    1,
  )
  assert.ok(staticAssembly.trace.slice(staticAssembly.settled).some(({ kind }) => kind === 'finish'))
})

test('sealed source preparation refuses unsupported module initialization and imports', async () => {
  await assert.rejects(
    () =>
      prepareSealedSourceCatalog({
        entry: 'entry.ts',
        files: { ...sources, 'entry.ts': `${sources['entry.ts']}\nObject.freeze([])` },
      }),
    /Unsupported module initialization/,
  )
  await assert.rejects(
    () =>
      prepareSealedSourceCatalog({
        entry: 'entry.ts',
        files: {
          ...sources,
          'entry.ts': `${sources['entry.ts']}\nconst extra = () => import('./defs.js')`,
        },
      }),
    /Dynamic or ambient module access/,
  )
  await assert.rejects(
    () =>
      prepareSealedSourceCatalog({
        entry: 'entry.ts',
        files: { ...sources, 'entry.ts': sources['entry.ts'].replaceAll('./defs.js', './missing.js') },
      }),
    /Missing pinned source import/,
  )
})
