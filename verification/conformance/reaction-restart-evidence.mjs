import assert from 'node:assert/strict'
import { createHook } from 'node:async_hooks'
import { DatabaseSync } from 'node:sqlite'
import { setImmediate as turn } from 'node:timers/promises'

export async function runPendingSameSlotEvidence(api) {
  const { callback, createLifecycleRuntime, defineComponent, defineService, operation, select } = api
  const Policy = defineService('SQLite policy', { read: operation() })
  const Read = select(Policy, { invoke: ['read'] })
  const Routes = defineService('plugin route', { read: callback() })
  const Trigger = defineComponent({ name: 'cleanup trigger' }, () => {})
  const audit = []
  let nextRevision = 0
  const Provider = defineComponent({ name: 'subject provider', exports: [Policy] }, (ctx) => {
    const revision = ++nextRevision
    const db = ctx.acquire({
      acquire() {
        const db = new DatabaseSync(':memory:')
        db.exec('CREATE TABLE policy (revision INTEGER)')
        db.prepare('INSERT INTO policy VALUES (?)').run(revision)
        audit.push(['open', revision])
        return db
      },
      release(db) {
        db.close()
        audit.push(['close', revision])
      },
    })
    ctx.provide(Policy, {
      read: () => db.prepare('SELECT revision FROM policy').get().revision,
    })
  })
  const Effect = defineComponent(
    { name: 'attached endpoint', requires: [Read], exports: [Routes] },
    (ctx, name) => {
      audit.push(['begin', name])
      ctx.provide(Routes)
      ctx.use(Routes).read(async (gate, scope) => {
        const reader = scope.use(Read)
        const before = reader.read()
        if (!gate) return [before, reader.read()]
        gate.entered.resolve(before)
        await gate.resume.promise
        return [before, reader.read()]
      })
    },
  )
  const Owner = defineComponent(
    { name: 'plugin', reactions: [{ component: Effect, subject: Read }] },
    () => {},
  )
  const runtime = createLifecycleRuntime({
    roots: [Owner, Provider, Trigger],
    traceRetirementScheduling: true,
  })
  const slot = 21
  const plugin = runtime.install(Owner, undefined)
  const subject = runtime.install(Provider, undefined, { instance: slot })
  const standbySlot = 22
  const standby = runtime.install(Provider, undefined, { instance: standbySlot })
  const trigger = runtime.install(Trigger, undefined)
  const root = () =>
    runtime.inspect().instances.find(({ scope }) => scope.length === 1 && scope[0][1] === slot)
  const first = root()
  const live = runtime.react(plugin, Effect, subject, 'live')
  const gate = {
    entered: Promise.withResolvers(),
    resume: Promise.withResolvers(),
  }
  const onHold = runtime.bind(Routes).read(gate)
  assert.equal(await gate.entered.promise, 1)
  let armed = true,
    error,
    waiting,
    pending,
    restart,
    priorLive,
    overlap,
    newLive
  const hook = createHook({
    init(_id, kind) {
      if (!armed || kind !== 'PROMISE') return
      armed = false
      try {
        pending = runtime.react(plugin, Effect, subject, 'pending old')
        waiting = runtime
          .inspect()
          .instances.find(
            ({ component, phase }) => component === 'attached endpoint' && phase === 'waiting',
          )
        restart = runtime.restart(subject)
        priorLive = root()
      } catch (caught) {
        error = caught
      }
    },
  })
  try {
    hook.enable()
    try {
      runtime.requestDispose(trigger)
    } finally {
      hook.disable()
    }
    assert.ifError(error)
    assert.ok(pending && restart && waiting)
    assert.equal(waiting.generation, undefined)
    assert.equal(priorLive.generation, first.generation)
    assert.equal(priorLive.phase, 'draining')
    assert.throws(() => runtime.react(plugin, Effect, subject, 'invalid'), /two live endpoint/)
    assert.deepEqual(await runtime.bind(Routes).read(undefined), {
      kind: 'absent',
    })
    overlap = runtime.react(plugin, Effect, standby, 'overlap')
    assert.deepEqual(await runtime.bind(Routes).read(undefined), { kind: 'value', value: [2, 2] })
    await turn()
    assert.deepEqual(audit, [
      ['open', 1],
      ['open', 2],
      ['begin', 'live'],
      ['begin', 'overlap'],
    ])
    assert.ok(!runtime.inspect().instances.some(({ instance }) => instance === waiting.instance))
    assert.equal(root().generation, first.generation)
    gate.resume.resolve()
    assert.deepEqual(await onHold, { kind: 'value', value: [1, 1] })
    await restart
    assert.equal(root().instance, first.instance)
    assert.notEqual(root().generation, first.generation)
    assert.deepEqual(audit, [
      ['open', 1],
      ['open', 2],
      ['begin', 'live'],
      ['begin', 'overlap'],
      ['close', 1],
      ['open', 3],
    ])
    await runtime.dispose(overlap)
    newLive = runtime.react(plugin, Effect, subject, 'new')
    assert.deepEqual(await runtime.bind(Routes).read(undefined), {
      kind: 'value',
      value: [3, 3],
    })
  } finally {
    hook.disable()
    gate.resume.resolve()
    await Promise.allSettled([onHold, restart])
    await Promise.all(
      [newLive, overlap, pending, live, trigger, subject, plugin]
        .filter(Boolean)
        .map((h) => runtime.dispose(h)),
    )
    await runtime.dispose(standby)
  }
  assert.deepEqual(runtime.inspect(), { instances: [], cleanupFailures: [] })
  assert.deepEqual(audit, [
    ['open', 1],
    ['open', 2],
    ['begin', 'live'],
    ['begin', 'overlap'],
    ['close', 1],
    ['open', 3],
    ['begin', 'new'],
    ['close', 3],
    ['close', 2],
  ])
  const trace = runtime.takeLifecycleTrace()
  const chronology = runtime.takeChronologicalTrace()
  const attaches = trace.filter(({ kind }) => kind === 'attach-reaction')
  const old = attaches.find((a) => a.instance === waiting.instance)
  const attach = trace.indexOf(old)
  const close = trace.findIndex(
    ({ kind, generations }) => kind === 'close' && generations.includes(old.subject),
  )
  const remove = trace.findIndex(({ kind, instance }) => kind === 'remove' && instance === old.instance)
  const oldCall = trace.find(({ kind }) => kind === 'call')
  const ack = trace.findIndex(({ kind, call }) => kind === 'ack' && call === oldCall.call)
  const clean = trace.findIndex(
    ({ kind, generation }) => kind === 'clean' && generation === old.subject,
  )
  const finish = trace.findIndex(
    ({ kind, generation }) => kind === 'finish' && generation === old.subject,
  )
  const rebegin = trace.findLastIndex(
    ({ kind, instance }) => kind === 'begin' && instance === first.instance,
  )
  assert.ok(
    attach < close &&
      close < remove &&
      remove < ack &&
      ack < clean &&
      clean < finish &&
      finish < rebegin,
  )
  assert.ok(!trace.some(({ kind, instance }) => kind === 'begin' && instance === old.instance))
  assert.equal(attaches.length, 4)
  assert.equal(attaches[0].subject, old.subject)
  assert.equal(attaches[3].subject, trace[rebegin].generation)
  assert.notEqual(attaches[2].subject, old.subject)
  const overlapBegin = trace.findIndex(
    ({ kind, instance }) => kind === 'begin' && instance === attaches[2].instance,
  )
  assert.ok(close < overlapBegin && overlapBegin < ack)
  const pendingRemove = chronology.findIndex(
    ({ event }) => event?.kind === 'remove' && event.instance === old.instance,
  )
  const acknowledgement = chronology.findIndex(
    ({ event }) => event?.kind === 'ack' && event.call === oldCall.call,
  )
  const begunRemove = chronology.findIndex(
    ({ event }) => event?.kind === 'remove' && event.instance === attaches[0].instance,
  )
  const newAttach = trace.indexOf(attaches[3])
  const fresh =
    Math.max(
      ...trace
        .slice(0, remove)
        .flatMap(({ kind, generation }) => (kind === 'begin' ? [generation] : [])),
    ) + 1
  assert.ok(pendingRemove >= 0 && pendingRemove < acknowledgement && acknowledgement < begunRemove)
  assert.equal(chronology[begunRemove - 1].event.kind, 'finish')
  return {
    trace,
    chronology,
    attaches,
    checkpoints: { attach, close, remove, overlapBegin, ack, clean, finish, rebegin },
    probes: [
      {
        index: remove,
        event: {
          kind: 'begin',
          instance: old.instance,
          generation: fresh,
          view: [[old.service, old.subject]],
        },
        reason: 'begin the withdrawn sibling',
      },
      {
        index: ack,
        event: { kind: 'clean', generation: old.subject },
        reason: 'clean the old subject before acknowledging its admitted reader',
      },
      {
        index: newAttach,
        event: { ...attaches[3], subject: old.subject },
        reason: 'attach a fresh child to the old generation of the same handle',
      },
    ],
    chronologicalProbes: [
      {
        index: pendingRemove,
        event: { kind: 'retirement-pump-end' },
        reason: 'claim a completed pump while unwanted unbegun removal remains enabled',
      },
      {
        index: begunRemove,
        event: { kind: 'retirement-pump-end' },
        reason: 'claim a completed pump between child Finish and physical removal',
      },
      {
        index: acknowledgement,
        event: { kind: 'retirement-drained' },
        reason: 'claim retirement drained while an admitted old request remains open',
      },
    ],
  }
}
