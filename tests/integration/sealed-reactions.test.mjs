import assert from 'node:assert/strict'
import { test } from 'node:test'
import {
  runSealedPendingReactionEvidence,
  runSealedReactionEvidence,
  sealedReactionFixture,
} from '../../verification/conformance/sealed-reaction-evidence.mjs'
import {
  prepareSealedSourceCatalog,
  withSealedSourceCatalog,
} from '../../verification/conformance/sealed-source-catalog.mjs'

import { observeUnbegunRemoval } from '../../verification/conformance/source-catalog-observation.mjs'

const request = { entry: 'entry.ts', files: sealedReactionFixture, profile: 'reactions' }

test('sealed source distinguishes literal reactions, exact root generations and startup spawns', async () => {
  const { trace, chronology, attachments, manifest, sourceRows } = await runSealedReactionEvidence()
  assert.equal(manifest.profile, 'reactions')
  const declaration = sourceRows.find(({ declaration }) => declaration.reactions).declaration
  assert.equal(declaration.children.length, 0)
  assert.equal(declaration.reactions.length, 2)
  const [dormant, selected] = declaration.reactions
  assert.ok(sourceRows.some(({ component, observed }) => component === dormant.component && !observed))
  for (const { at, begins, event } of attachments) {
    assert.equal(event, trace[at])
    assert.notEqual(event.subject, event.owner)
    assert.equal(event.component, selected.component)
    const begin = trace[begins[0]]
    assert.deepEqual(begin.view, [[event.service, event.subject]])
    assert.ok(trace.some(({ kind, generation }) => kind === 'spawn' && generation === begin.generation))
    assert.ok(
      chronology.some(
        (entry) =>
          entry.kind === 'lifecycle' &&
          entry.event.instance === event.instance &&
          entry.event.kind === 'attach-reaction',
      ),
    )
  }
  const [first, second] = attachments
  assert.ok(
    trace.some(
      ({ kind, generation, generations }) =>
        kind === 'close' &&
        generation === first.event.subject &&
        generations.includes(trace[first.begins[0]].generation),
    ),
  )
  assert.ok(
    trace.some(
      ({ kind, generation, generations }) =>
        kind === 'close' &&
        generation === second.event.owner &&
        generations.includes(trace[second.begins[0]].generation),
    ),
  )
})

test('the legacy seal refuses reactions and dormant owners must have structural bodies', async () => {
  await assert.rejects(
    () => prepareSealedSourceCatalog({ ...request, profile: 'structural' }),
    /Declared reactions require the separate sealed reaction profile/,
  )
  const defs = sealedReactionFixture['defs.ts'].replace(
    'ctx => ctx.provide(DormantOutput)',
    'ctx => { ctx.has(Subject); ctx.provide(DormantOutput) }',
  )
  assert.notEqual(defs, sealedReactionFixture['defs.ts'])
  await assert.rejects(
    () =>
      prepareSealedSourceCatalog({ ...request, files: { ...sealedReactionFixture, 'defs.ts': defs } }),
    /exactly its sealed structural operations/,
  )
})

test('source observation requires the independently anchored host input for each real attachment', async () => {
  const artifact = await prepareSealedSourceCatalog(request)
  const emitted = artifact.modules['app/defs.js']
  const reordered = emitted.replace(
    /({ component: Dormant, subject: Subject },)(\s*)({ component: Effect, subject: Subject },)/,
    '$3$2$1',
  )
  assert.notEqual(reordered, emitted)
  await assert.rejects(
    () =>
      withSealedSourceCatalog(artifact, () => assert.fail('loaded changed reaction order'), {
        ...artifact.modules,
        'app/defs.js': reordered,
      }),
    /emitted bytes differ for app\/defs\.js/,
  )
  await withSealedSourceCatalog(artifact, async ({ entry, createRuntime, installRoot, observe }) => {
    const runtime = createRuntime({ roots: entry.roots })
    const owner = installRoot(runtime, entry.Plugin, 1)
    const provider = installRoot(runtime, entry.Agent, 2)
    try {
      // A legitimate native host command lacks the sealed-input checkpoint here.
      runtime.react(owner, entry.Effect, provider, undefined)
      await runtime.settle()
      assert.throws(
        () => observe(runtime),
        /observed host attachment of the exact endpoint generations/,
      )
    } finally {
      await Promise.all([runtime.dispose(owner), runtime.dispose(provider)])
    }
  })
})

test('sealed pending reaction needs exact endpoint Close and a later physical child Remove', async () => {
  for (const endpoint of ['owner', 'subject']) {
    const { trace, attachments, endpointClean } = await runSealedPendingReactionEvidence(endpoint)
    const [attachment] = attachments
    const { event, retirement } = attachment
    assert.equal(retirement.endpoint, endpoint)
    assert.equal(retirement.generation, event[endpoint])
    assert.ok(attachment.at < retirement.at && retirement.at < retirement.close)
    assert.ok(retirement.close < retirement.remove && retirement.remove < endpointClean)
    assert.throws(
      () => observeUnbegunRemoval(trace.slice(0, retirement.remove), attachment, retirement),
      /one physical child Remove/,
    )
    const removal = trace[retirement.remove]
    const early = trace.toSpliced(retirement.remove, 1).toSpliced(retirement.close, 0, removal)
    assert.throws(
      () => observeUnbegunRemoval(early, attachment, retirement),
      /one physical child Remove after the exact endpoint Close/,
    )
    const alternateGeneration = event[endpoint === 'owner' ? 'subject' : 'owner']
    assert.throws(
      () =>
        observeUnbegunRemoval(trace, attachment, { ...retirement, generation: alternateGeneration }),
      /independently anchored attachment endpoint/,
    )
    const wrongClose = trace.toSpliced(retirement.close, 1, {
      ...trace[retirement.close],
      generation: alternateGeneration,
      generations: [alternateGeneration],
    })
    assert.throws(
      () => observeUnbegunRemoval(wrongClose, attachment, retirement),
      /physical Close of the exact requested endpoint/,
    )
    const forgedBegin = trace.toSpliced(retirement.remove, 0, {
      kind: 'begin',
      instance: event.instance,
    })
    assert.throws(() => observeUnbegunRemoval(forgedBegin, attachment, retirement), /must never begin/)
  }
})
