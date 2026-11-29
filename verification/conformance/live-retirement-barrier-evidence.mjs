import assert from 'node:assert/strict'
import { wireChronological } from './chronological-managed.mjs'
import {
  createPublicationFixture,
  newPublication,
  oldPublication,
} from './publication-lease-evidence.mjs'

export async function runLiveRetirementBarrierEvidence(api) {
  const rig = createPublicationFixture(api, { traceRetirementScheduling: true })
  const { runtime, actions } = rig
  const oldGate = rig.pause()
  const currentGate = rig.pause()
  const releaseGate = rig.pause()
  const Worker = api.defineComponent({ name: 'independent slow cleanup' }, (ctx) => {
    ctx.acquire({
      acquire: () => 1,
      async release() {
        releaseGate.entered.resolve()
        await releaseGate.resume.promise
      },
    })
  })
  let onProject
  const Probe = api.defineService('drain route', {
    get: api.callback({
      key(path) {
        onProject?.()
        return path
      },
    }),
  })
  const ProbeOwner = api.defineComponent({ name: 'drain route owner', exports: [Probe] }, (ctx) => {
    ctx.provide(Probe)
    ctx.use(Probe).get('/barrier', () => 'serving')
  })
  const realm = api.defineRealm('retire worker')
  runtime.admit({ realm, roots: [Worker, ProbeOwner] })
  const worker = runtime.install(Worker, undefined, { realm })
  const probeOwner = runtime.install(ProbeOwner, undefined, { realm })
  const generation = runtime
    .inspect()
    .instances.find(({ component }) => component === 'independent slow cleanup')?.generation
  assert.ok(Number.isSafeInteger(generation))
  const trace = []
  const collect = () => trace.push(...runtime.takeChronologicalTrace())
  let old, current, workerDisposal, drain, atObsolete
  try {
    await runtime.settle()
    old = rig.run({ mode: 'publication', pause: oldGate })
    assert.deepEqual((await oldGate.entered.promise).summary, oldPublication.summary)
    rig.update()
    await runtime.settle()
    current = rig.run({ mode: 'publication', pause: currentGate })
    assert.deepEqual((await currentGate.entered.promise).summary, newPublication.summary)
    workerDisposal = runtime.dispose(worker)
    let drained = false
    drain = runtime.drainRetired().then(() => {
      drained = true
    })
    await releaseGate.entered.promise
    collect()
    assert.equal(drained, false)
    assert.equal(
      trace.some(({ kind }) => kind === 'retirement-drained'),
      false,
    )
    releaseGate.resume.resolve()
    await workerDisposal
    atObsolete = collect()
    assert.equal(drained, false)
    assert.equal(
      trace.some(({ kind }) => kind === 'retirement-drained'),
      false,
    )

    oldGate.resume.resolve()
    assert.deepEqual(await old, { kind: 'value', value: oldPublication })
    await drain
    assert.equal(drained, true)
    assert.deepEqual(actions, ['open:0', 'open:1', 'close:0'])
    const first = collect()
    assert.equal(trace.filter(({ kind }) => kind === 'retirement-drained').length, 1)
    let projectedBarrier
    onProject = () => {
      projectedBarrier = runtime.drainRetired()
    }
    assert.deepEqual(await runtime.bind(Probe, { realm }).get('/barrier', null), {
      kind: 'value',
      value: 'serving',
    })
    assert.ok(projectedBarrier)
    await projectedBarrier
    collect()
    assert.equal(trace.filter(({ kind }) => kind === 'retirement-drained').length, 2)
    const projectorTrace = trace.slice(first)
    const route = projectorTrace.findIndex(
      ({ kind, event }) => kind === 'lifecycle' && event.kind === 'route',
    )
    const observed = projectorTrace.findIndex(({ kind }) => kind === 'retirement-drained')
    const selection = projectorTrace.findIndex(
      ({ kind, event }) => kind === 'lifecycle' && event.kind === 'select',
    )
    assert.ok(route >= 0 && observed > route && selection > observed)
    assert.equal(
      trace.some(({ kind, draft }) => kind === 'publication-close' && draft === 1),
      false,
    )

    currentGate.resume.resolve()
    assert.deepEqual(await current, { kind: 'value', value: newPublication })
  } finally {
    for (const gate of [oldGate, currentGate, releaseGate]) gate.resume.resolve()
    await Promise.allSettled([old, current, workerDisposal, drain])
    await runtime.dispose(worker)
    await runtime.dispose(probeOwner)
    await rig.close()
  }
  collect()
  assert.deepEqual(runtime.inspect(), { instances: [], cleanupFailures: [] })
  return { trace, generation, atObsolete }
}

export function verifyLiveRetirementBarrier(replay, { trace, generation, atObsolete }) {
  const tape = [...trace.map(wireChronological), 'joint-complete']
  const liveDrain = tape.indexOf('retirement-drained')
  const queue = tape.indexOf('cleanup-queued ' + generation)
  const projectedDrain = tape.lastIndexOf('retirement-drained')
  const selectedFromProjector = tape.findIndex(
    (word, index) => index > projectedDrain && word.startsWith('select '),
  )
  assert.ok(projectedDrain > liveDrain && selectedFromProjector > projectedDrain)
  const register = tape.findIndex((word) => word.startsWith('reactive watch-group '))
  const afterRegister = tape.indexOf('visibility-end', register) + 1
  assert.ok(
    register > 0 &&
      afterRegister > register &&
      queue > afterRegister &&
      atObsolete > queue &&
      liveDrain > atObsolete,
  )
  const cases = [
    ['queued', queue + 1, 'retirement-drained'],
    ['obsolete still held', atObsolete, 'retirement-drained'],
    ['unstarted current revision', afterRegister, 'retirement-drained'],
    ['locked route', selectedFromProjector + 1, 'retirement-drained'],
    ['strict completion with held current publication', liveDrain, 'joint-complete'],
  ]
  function check(words, refused = [], note = 'actual barrier trace') {
    const rows = replay(words.join('\n') + '\n')
      .trimEnd()
      .split('\n')
      .map(JSON.parse)
    assert.equal(rows.length, words.length)
    assert.deepEqual(
      rows.flatMap(({ accepted }, index) => (accepted ? [] : [index])),
      refused,
      note,
    )
  }
  check(tape)
  for (const [note, at, forged] of cases) {
    check([...tape.slice(0, at), forged, ...tape.slice(at)], [at], note)
  }
  return { receipts: trace.length, barriers: 2, probes: cases.length }
}
