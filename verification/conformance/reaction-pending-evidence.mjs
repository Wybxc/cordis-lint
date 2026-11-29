import assert from 'node:assert/strict'
import { createHook } from 'node:async_hooks'
import { DatabaseSync } from 'node:sqlite'

async function runPendingReaction(api, closeBeforeBegin) {
  const { createLifecycleRuntime, defineComponent, defineService, priorityRegister, select } = api
  const Policy = defineService('pending reaction policy', { rule: priorityRegister() })
  const Subject = select(Policy, { activate: ['rule'] })
  const Trigger = defineComponent({ name: 'cleanup trigger' }, () => {})
  const Unrelated = defineComponent({ name: 'earlier unrelated root' }, () => {
    audit.push('unrelated begins')
  })
  const Provider = defineComponent({ name: 'subject provider', exports: [Policy] }, (ctx, name) => {
    ctx.acquire({
      acquire: () => name,
      release: (value) => void audit.push('release ' + value),
    })
    ctx.provide(Policy)
  })
  const Effect = defineComponent({ name: 'queued effect', requires: [Subject] }, (ctx) => {
    audit.push('effect begins')
    ctx.use(Subject).rule('workspace', { value: 'restricted' })
  })
  const Owner = defineComponent(
    { name: 'attachment owner', reactions: [{ component: Effect, subject: Subject }] },
    () => {},
  )
  const audit = []
  const runtime = createLifecycleRuntime({
    roots: [Owner, Provider, Trigger, Unrelated],
    traceRetirementScheduling: true,
  })
  const owner = runtime.install(Owner, undefined)
  const subject = runtime.install(Provider, 'selected subject')
  const peer = runtime.install(Provider, 'equal-priority peer')
  const trigger = runtime.install(Trigger, undefined)
  const [ownerRow, subjectRow, peerRow] = runtime.inspect().instances
  assert.ok([ownerRow, subjectRow, peerRow].every(({ phase }) => phase === 'active'))
  let armed = true
  let effect
  let unrelated
  let waiting
  let waitingUnrelated
  let hookError
  const inspectNamed = (name) => runtime.inspect().instances.find(({ component }) => component === name)
  const hook = createHook({
    init(_id, kind) {
      if (!armed || kind !== 'PROMISE') return
      armed = false
      try {
        if (!closeBeforeBegin) {
          unrelated = runtime.install(Unrelated, undefined)
          waitingUnrelated = inspectNamed('earlier unrelated root')
        }
        effect = runtime.react(owner, Effect, subject, undefined)
        waiting = inspectNamed('queued effect')
        if (closeBeforeBegin) runtime.requestDispose(subject)
      } catch (error) {
        hookError = error
      }
    },
  })
  try {
    // Cleanup scheduling creates a Promise in the active pump. Commands issued
    // by its native init hook add real rows but cannot run a nested pump.
    hook.enable()
    try {
      runtime.requestDispose(trigger)
    } finally {
      hook.disable()
    }
    assert.ifError(hookError)
    assert.ok(effect)
    assert.equal(waiting.phase, 'waiting')
    assert.equal(waiting.generation, undefined)
    assert.equal(waiting.parent, ownerRow.instance)
    assert.deepEqual(waiting.dependencies, [])
    assert.equal(waiting.scope[0][0], 'reaction')
    if (closeBeforeBegin) {
      await runtime.dispose(subject)
      await runtime.dispose(effect)
      assert.deepEqual(audit, ['release selected subject'])
      assert.equal(inspectNamed('queued effect'), undefined)
      assert.ok(
        runtime
          .inspect()
          .instances.some(
            ({ instance, phase }) => instance === ownerRow.instance && phase === 'active',
          ),
      )
    } else {
      assert.ok(unrelated)
      assert.equal(waitingUnrelated.phase, 'waiting')
      assert.equal(waitingUnrelated.generation, undefined)
      await runtime.settle()
      assert.deepEqual(audit, ['unrelated begins', 'effect begins'])
      const episode = inspectNamed('queued effect')
      assert.equal(episode.phase, 'active')
      assert.deepEqual(episode.dependencies, [
        { service: 'pending reaction policy', generation: subjectRow.generation },
      ])
      assert.ok(
        runtime
          .inspect()
          .instances.filter(
            ({ instance, phase }) =>
              [ownerRow.instance, subjectRow.instance, peerRow.instance].includes(instance) &&
              phase === 'active',
          ).length === 3,
      )
    }
  } finally {
    hook.disable()
    await Promise.all(
      [effect, unrelated, trigger, subject, peer, owner]
        .filter(Boolean)
        .map((handle) => runtime.dispose(handle)),
    )
  }
  assert.deepEqual(runtime.inspect(), { instances: [], cleanupFailures: [] })
  assert.equal(audit.filter((entry) => entry === 'release selected subject').length, 1)
  assert.equal(audit.filter((entry) => entry === 'release equal-priority peer').length, 1)
  const trace = runtime.takeLifecycleTrace()
  const chronology = runtime.takeChronologicalTrace()
  // Chronology retains the exact payload in addition to the raw ownership receipt.
  const expectedLifecycle = trace.map((event) =>
    event.kind === 'own' && event.resource === 'data'
      ? { ...event, data: { position: 0, priority: 0, value: JSON.stringify('restricted') } }
      : event,
  )
  assert.deepEqual(
    chronology.filter(({ kind }) => kind === 'lifecycle').map(({ event }) => event),
    expectedLifecycle,
  )
  const attachAt = trace.findIndex(({ kind }) => kind === 'attach-reaction')
  const attachment = trace[attachAt]
  assert.equal(attachment.instance, waiting.instance)
  assert.equal(attachment.owner, ownerRow.generation)
  assert.equal(attachment.subject, subjectRow.generation)
  assert.notEqual(attachment.subject, peerRow.generation)
  assert.equal(trace.filter(({ kind }) => kind === 'attach-reaction').length, 1)
  const beginAt = trace.findIndex(
    ({ kind, instance }) => kind === 'begin' && instance === attachment.instance,
  )
  const removeAt = trace.findIndex(
    ({ kind, instance }) => kind === 'remove' && instance === attachment.instance,
  )
  const subjectCloseAt = trace.findIndex(
    ({ kind, generation }) => kind === 'close' && generation === attachment.subject,
  )
  const subjectCleanAt = trace.findIndex(
    ({ kind, generation }) => kind === 'clean' && generation === attachment.subject,
  )
  const result = {
    trace,
    chronology,
    audit,
    attachment,
    attachAt,
    waiting,
    removeAt,
    subjectCloseAt,
    subjectCleanAt,
    peerGeneration: peerRow.generation,
  }
  if (closeBeforeBegin) {
    assert.ok(attachAt < subjectCloseAt && subjectCloseAt < removeAt && removeAt < subjectCleanAt)
    assert.equal(beginAt, -1)
    assert.deepEqual(trace[subjectCloseAt].generations, [attachment.subject])
    const removalInChronology = chronology.findIndex(
      ({ kind, event }) =>
        kind === 'lifecycle' && event.kind === 'remove' && event.instance === attachment.instance,
    )
    const cleanupQueued = chronology.findIndex(
      ({ kind, generation }) => kind === 'cleanup-queued' && generation === attachment.subject,
    )
    assert.ok(removalInChronology >= 0 && removalInChronology < cleanupQueued)
    const freshGeneration =
      Math.max(
        ...trace
          .slice(0, removeAt)
          .flatMap(({ kind, generation }) => (kind === 'begin' ? [generation] : [])),
      ) + 1
    return {
      ...result,
      beginAt,
      removalInChronology,
      cleanupQueued,
      probes: [
        {
          index: removeAt,
          event: { kind: 'clean', generation: attachment.subject },
          reason: 'clean the closing subject before removing its unbegun attachment',
        },
        {
          index: removeAt,
          event: {
            kind: 'begin',
            instance: attachment.instance,
            generation: freshGeneration,
            view: [[attachment.service, attachment.subject]],
          },
          reason: 'begin the attachment after its exact subject requests retirement',
        },
      ],
    }
  }
  const unrelatedBeginAt = trace.findIndex(
    ({ kind, instance }) => kind === 'begin' && instance === waitingUnrelated.instance,
  )
  const unrelatedReady = trace.findIndex(
    ({ kind, generation }) => kind === 'publish' && generation === trace[unrelatedBeginAt].generation,
  )
  assert.ok(
    attachAt < unrelatedBeginAt && unrelatedBeginAt < unrelatedReady && unrelatedReady < beginAt,
  )
  assert.deepEqual(trace[beginAt].view, [[attachment.service, attachment.subject]])
  return {
    ...result,
    beginAt,
    unrelatedBeginAt,
    unrelatedReady,
    probes: [
      {
        index: beginAt,
        event: { ...trace[beginAt], view: [[attachment.service, peerRow.generation]] },
        reason: 'begin the waiting attachment with the other equal-priority generation',
      },
    ],
  }
}

export async function runPendingReactionEvidence(api) {
  const closed = await runPendingReaction(api, true)
  const started = await runPendingReaction(api, false)
  return { closed, started }
}

/** Model native-host reentry after the active pump has already swept stale views. */
export async function runReentrantPendingReactionEvidence(api, variant) {
  const { createLifecycleRuntime, defineComponent, defineService, select } = api
  const Gate = defineService('settings', {})
  const First = defineService('outer subject', {})
  const Second = defineService('inner subject', {})
  const OuterSubject = select(First, {})
  const InnerSubject = select(Second, {})
  const Provider = defineComponent({ name: 'gate', exports: [Gate] }, (ctx) => ctx.provide(Gate))
  const Agent = defineComponent({ name: 'first agent', exports: [First] }, (ctx) => ctx.provide(First))
  const Target = defineComponent(
    { name: 'subject', exports: [Second], ...(variant === 'subject' && { optional: [Gate] }) },
    (ctx) => ctx.provide(Second),
  )
  const audit = []
  const Inner = defineComponent({ name: 'inner', requires: [InnerSubject] }, (ctx) => {
    ctx.acquire({
      acquire() {
        const db = new DatabaseSync(':memory:')
        audit.push(db.prepare('SELECT 42 AS result').get().result)
        return db
      },
      release(db) {
        db.close()
        audit.push('released')
      },
    })
  })
  const Outer = defineComponent(
    {
      name: 'outer',
      requires: [OuterSubject],
      reactions: [{ component: Inner, subject: InnerSubject }],
    },
    () => {},
  )
  const Plugin = defineComponent(
    {
      name: 'plugin',
      ...(variant === 'owner ancestor' && { requires: [Gate] }),
      reactions: [{ component: Outer, subject: OuterSubject }],
    },
    () => {},
  )
  const Trigger = defineComponent({ name: 'independent retirement' }, () => {})
  const runtime = createLifecycleRuntime({
    roots: [Provider, Agent, Target, Plugin, Trigger],
    traceRetirementScheduling: true,
  })
  const gate = runtime.install(Provider, undefined)
  const agent = runtime.install(Agent, undefined)
  const target = runtime.install(Target, undefined)
  const owner = runtime.install(Plugin, undefined)
  const trigger = runtime.install(Trigger, undefined)
  const outer = runtime.react(owner, Outer, agent, undefined)
  let inner, before, after, hookError
  let armed = true
  const hook = createHook({
    init(_id, kind) {
      if (!armed || kind !== 'PROMISE') return
      armed = false
      try {
        inner = runtime.react(outer, Inner, target, undefined)
        before = runtime.inspect().instances
        runtime.requestDispose(gate)
        after = runtime.inspect().instances
      } catch (error) {
        hookError = error
      }
    },
  })
  try {
    hook.enable()
    try {
      // Scheduling this unrelated cleanup creates the native promise while
      // the current pump is past its stale-view sweep.
      runtime.requestDispose(trigger)
    } finally {
      hook.disable()
    }
    assert.ifError(hookError)
    assert.ok(inner)
    assert.equal(before.find(({ component }) => component === 'inner')?.phase, 'waiting')
    assert.equal(after.find(({ component }) => component === 'inner')?.phase, 'waiting')
    assert.equal(after.find(({ component }) => component === 'gate')?.phase, 'draining')
    for (const name of ['subject', 'plugin', 'outer']) {
      assert.equal(after.find(({ component }) => component === name)?.phase, 'active')
    }
    await runtime.settle()
    assert.deepEqual(audit, variant === 'unrelated work' ? [42] : [])
  } finally {
    hook.disable()
    for (const handle of [inner, outer, trigger, owner, target, agent, gate].filter(Boolean)) {
      await runtime.dispose(handle)
    }
  }
  assert.deepEqual(runtime.inspect(), { instances: [], cleanupFailures: [] })
  const trace = runtime.takeLifecycleTrace()
  const chronology = runtime.takeChronologicalTrace()
  const attachment = chronology.findLast(({ event }) => event?.kind === 'attach-reaction')?.event
  assert.ok(attachment)
  const begin = chronology.findIndex(
    ({ event }) => event?.kind === 'begin' && event.instance === attachment.instance,
  )
  if (variant === 'unrelated work') {
    assert.ok(begin >= 0)
    assert.deepEqual(audit, [42, 'released'])
  } else {
    assert.equal(begin, -1)
    const endpoint = variant === 'subject' ? attachment.subject : attachment.owner
    const endpointClose = chronology.findIndex(
      ({ event }) => event?.kind === 'close' && event.generations.includes(endpoint),
    )
    const removed = chronology.findIndex(
      ({ event }) => event?.kind === 'remove' && event.instance === attachment.instance,
    )
    const clean = chronology.findIndex(
      ({ event }) => event?.kind === 'clean' && event.generation === endpoint,
    )
    assert.ok(endpointClose >= 0 && endpointClose < removed && removed < clean)
    assert.deepEqual(audit, [])
  }
  let probe
  if (variant !== 'unrelated work') {
    const attachAt = chronology.findIndex(({ event }) => event === attachment)
    const index = chronology.findIndex(
      ({ kind, mode }, at) => at > attachAt && kind === 'close-origin' && mode === 'sweep',
    )
    assert.ok(attachAt >= 0 && index > attachAt)
    const rawIndex = chronology.slice(0, index).filter(({ kind }) => kind === 'lifecycle').length
    const generation =
      Math.max(
        ...trace.slice(0, rawIndex).flatMap((row) => (row.kind === 'begin' ? [row.generation] : [])),
      ) + 1
    probe = {
      index,
      rawIndex,
      event: {
        kind: 'begin',
        instance: attachment.instance,
        generation,
        view: [[attachment.service, attachment.subject]],
      },
    }
  }
  return { trace, chronology, probe }
}
