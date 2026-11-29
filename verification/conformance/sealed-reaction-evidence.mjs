import assert from 'node:assert/strict'
import { prepareSealedSourceCatalog, withSealedSourceCatalog } from './sealed-source-catalog.mjs'

export const sealedReactionFixture = Object.freeze({
  'defs.ts': `
import { defineComponent, defineRealm, defineService, local } from 'cordis-safe'
export const Realm = defineRealm('isolated reactions')
export const Subject = defineService('agent scope', {})
export const Branch = defineService('plugin branch', {})
export const Status = defineService('plugin status', {})
export const DormantOutput = defineService('dormant output', {})
export const Agent = defineComponent({ name: 'agent', exports: [Subject] }, ctx => ctx.provide(Subject))
export const Child = defineComponent({ name: 'branch child', requires: [Subject, local(Branch)] }, ctx => {})
export const Effect = defineComponent({
  name: 'effect', requires: [Subject], provides: [Branch], children: [Child],
}, ctx => {
  ctx.provide(Branch)
  ctx.spawn(Child, undefined)
})
export const Dormant = defineComponent({
  name: 'dormant reaction', requires: [Subject], exports: [DormantOutput],
}, ctx => ctx.provide(DormantOutput))
export const Plugin = defineComponent({
  name: 'plugin',
  provides: [Status],
  reactions: [
    { component: Dormant, subject: Subject },
    { component: Effect, subject: Subject },
  ],
}, ctx => ctx.provide(Status))
`,
  'entry.ts': `
import { Agent, Plugin, Realm } from './defs.js'
export { Agent, Child, Dormant, Effect, Plugin, Realm, Subject } from './defs.js'
export const roots = Object.freeze([
  Object.freeze({ realm: Realm, component: Agent }),
  Object.freeze({ realm: Realm, component: Plugin }),
])
`,
})

/** Runs sealed literal reactions and returns the exact history for joint replay. */
export async function runSealedReactionEvidence() {
  const artifact = await prepareSealedSourceCatalog({
    entry: 'entry.ts',
    files: sealedReactionFixture,
    profile: 'reactions',
  })
  const evidence = await withSealedSourceCatalog(
    artifact,
    async ({ entry, createRuntime, installRoot, attachReaction, observe }) => {
      const runtime = createRuntime({ roots: entry.roots, traceRetirementScheduling: true })
      const plugin = installRoot(runtime, entry.Plugin, 10)
      const peer = installRoot(runtime, entry.Agent, 20)
      // Equal exports coexist. Select the second installed handler explicitly.
      const subject = installRoot(runtime, entry.Agent, 21)
      const rootAt = (slot) =>
        runtime.inspect().instances.find(({ scope }) => scope.length === 1 && scope[0][1] === slot)
      const { generation: peerGeneration } = rootAt(20)
      const { generation: firstGeneration } = rootAt(21)
      assert.notEqual(peerGeneration, firstGeneration)
      const captured = () =>
        runtime
          .inspect()
          .instances.filter(({ component }) => component === 'effect' || component === 'branch child')
      let replacement
      try {
        attachReaction(runtime, plugin, entry.Effect, subject)
        await runtime.settle()
        const first = captured()
        assert.equal(first.length, 2)
        assert.ok(
          first.every(({ dependencies }) =>
            dependencies.some(
              ({ service, generation }) => service === 'agent scope' && generation === firstGeneration,
            ),
          ),
        )
        await runtime.dispose(subject)
        assert.deepEqual(captured(), [])
        assert.equal(rootAt(10).phase, 'active')
        assert.equal(rootAt(20).generation, peerGeneration)
        assert.throws(
          () => attachReaction(runtime, plugin, entry.Effect, subject),
          /active sealed root handle/,
        )

        replacement = installRoot(runtime, entry.Agent, 21)
        const newGeneration = rootAt(21).generation
        assert.notEqual(newGeneration, firstGeneration)
        attachReaction(runtime, plugin, entry.Effect, replacement)
        await runtime.settle()
        const second = captured()
        assert.equal(second.length, 2)
        assert.ok(
          second.every(({ dependencies }) =>
            dependencies.some(
              ({ service, generation }) => service === 'agent scope' && generation === newGeneration,
            ),
          ),
        )
        await runtime.dispose(plugin)
        assert.deepEqual(captured(), [])
        assert.equal(rootAt(21).generation, newGeneration)
        assert.equal(rootAt(20).generation, peerGeneration)
      } finally {
        await Promise.all([
          runtime.dispose(plugin),
          runtime.dispose(peer),
          runtime.dispose(subject),
          replacement && runtime.dispose(replacement),
        ])
      }
      assert.deepEqual(runtime.inspect(), { instances: [], cleanupFailures: [] })
      const report = observe(runtime)
      const { trace, attachments, sourceRows } = report
      const chronology = runtime.takeChronologicalTrace()
      assert.deepEqual(
        chronology.filter(({ kind }) => kind === 'lifecycle').map(({ event }) => event),
        trace,
      )
      assert.equal(attachments.length, 2)
      assert.equal(attachments[0].event.subject, firstGeneration)
      assert.notEqual(attachments[1].event.subject, firstGeneration)
      assert.ok(attachments.every(({ event, begins }) => event.edge === 1 && begins.length === 1))
      const dormant = sourceRows.filter(({ observed }) => !observed)
      assert.equal(dormant.length, 1)
      assert.match(dormant[0].body[0], /^p:/)
      const [first] = attachments
      const begin = trace[first.begins[0]]
      const probes = [
        {
          index: first.at,
          event: { ...first.event, edge: 0 },
          reason: 'use a different sealed declaration edge for the effect',
        },
        {
          index: first.at,
          event: {
            kind: 'spawn',
            generation: first.event.owner,
            component: first.event.component,
            instance: first.event.instance,
            slot: 0,
          },
          reason: 'treat a host attachment as the owner’s ordinary startup spawn',
        },
        {
          index: first.begins[0],
          event: { ...begin, view: [[first.event.service, peerGeneration]] },
          reason: 'replace the attached subject capture with an equal-priority peer',
        },
      ]
      return { ...report, chronology, probes, peerGeneration }
    },
  )
  return { ...evidence, manifest: artifact.manifest }
}
