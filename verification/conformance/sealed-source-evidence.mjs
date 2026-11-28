import assert from 'node:assert/strict'
import { prepareSealedSourceCatalog, withSealedSourceCatalog } from './sealed-source-catalog.mjs'

export const sealedSourceFixture = Object.freeze({
  'defs.ts': `
import { defineComponent, defineRealm, defineService, local } from 'cordis-safe'
export const Realm = defineRealm('workspace')
export const Local = defineService('same display', {})
export const First = defineService('same display', {})
export const Second = defineService('same display', {})
export const OldOutput = defineService('same display', {})
export const Child = defineComponent({ name:'same display', requires:[local(Local)], provides:[Local] }, ctx => ctx.provide(Local))
export const Branch = defineComponent({ name:'same display', provides:[Local], children:[Child] }, ctx => {
  ctx.provide(Local)
  ctx.spawn(Child, undefined)
})
export const OldDormant = defineComponent({ name:'same display', exports:[OldOutput] }, ctx => ctx.provide(OldOutput))
export const Dormant = defineComponent({ name:'same display', exports:[First,Second] }, ctx => {
  ctx.provide(First)
  ctx.provide(Second)
})`,
  'entry.ts': `
import { Branch, Dormant, OldDormant, Realm } from './defs.js'
export { Branch, Dormant, OldDormant, Realm } from './defs.js'
export const roots = Object.freeze([
  Object.freeze({realm:Realm, component:Branch}),
  Object.freeze({realm:Realm, component:OldDormant}),
  Object.freeze({realm:Realm, component:Dormant}),
])`,
})

/** Provides real old/final histories for the independent raw and static Scoped gates. */
export async function runSealedSourceCatalogEvidence() {
  const artifact = await prepareSealedSourceCatalog({ entry: 'entry.ts', files: sealedSourceFixture })
  const { dynamic, staticAssembly } = await withSealedSourceCatalog(
    artifact,
    async ({ entry, createRuntime, observe, checkpoint }) => {
      assert.throws(() => observe({}), /runtime issued/)
      const histories = []
      for (const late of [true, false]) {
        const roots = late ? entry.roots.slice(0, 2) : [...entry.roots].reverse()
        const runtime = createRuntime({ roots })
        const route = { realm: entry.Realm, instance: 1 }
        const handle = runtime.install(entry.Branch, undefined, route)
        let beforeExtension
        let afterExtension
        let settled
        try {
          if (late) {
            beforeExtension = checkpoint(runtime)
            const probe = { kind: 'placement', realm: entry.Realm, component: entry.Dormant }
            assert.equal(runtime.lifecycleTraceIdentity(probe), undefined)
            runtime.admit({ realm: entry.Realm, roots: [entry.Dormant] })
            afterExtension = checkpoint(runtime)
            assert.notEqual(runtime.lifecycleTraceIdentity(probe), undefined)
            await runtime.restart(handle)
          }
          await runtime.settle()
          settled = checkpoint(runtime)
        } finally {
          await runtime.dispose(handle)
        }
        const history = observe(runtime)
        const dormant = history.sourceRows.filter(({ observed }) => !observed)
        assert.deepEqual(dormant.map(({ body }) => body.length).sort(), [1, 2])
        assert.ok(dormant.every(({ body }) => body.every((step) => step.startsWith('p:'))))
        assert.deepEqual(
          history.trace.filter(({ kind }) => kind === 'begin').map(({ view }) => view.length),
          late ? [0, 1, 0, 1] : [0, 1],
        )
        histories.push({ ...history, beforeExtension, afterExtension, settled })
      }
      return { dynamic: histories[0], staticAssembly: histories[1] }
    },
  )
  assert.notDeepEqual(dynamic.anchors.components, staticAssembly.anchors.components)
  assert.deepEqual(
    Object.values(dynamic.anchors.components).sort(),
    Object.values(staticAssembly.anchors.components).sort(),
  )
  const expected = artifact.modules['app/defs.js']
  const changed = expected.replace(
    /ctx\.provide\(First\);\s*ctx\.provide\(Second\);/,
    'ctx.provide(Second); ctx.provide(First);',
  )
  assert.notEqual(changed, expected)
  await assert.rejects(
    () =>
      withSealedSourceCatalog(artifact, () => assert.fail('executed altered modules'), {
        ...artifact.modules,
        'app/defs.js': changed,
      }),
    /emitted bytes differ for app\/defs\.js/,
  )
  await assert.rejects(
    () =>
      withSealedSourceCatalog({ ...artifact }, () =>
        assert.fail('accepted a caller-supplied artifact'),
      ),
    /compiler-issued artifact/,
  )
  return { dynamic, staticAssembly, manifest: artifact.manifest }
}
