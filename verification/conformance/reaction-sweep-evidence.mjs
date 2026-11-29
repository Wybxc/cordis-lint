import assert from 'node:assert/strict'
import { verifyReactionChronology } from './reaction-replay-evidence.mjs'
import { createHook } from 'node:async_hooks'

const absent = { kind: 'value', value: { kind: 'absent' } }
const value = (value) => ({ kind: 'value', value: { kind: 'value', value } })
const lifecycle = (event) => ({ kind: 'lifecycle', event })
const end = { kind: 'visibility-end' }
const origin = { kind: 'close-origin', mode: 'sweep' }
const locate = (trace, predicate, label) => {
  const index = trace.findIndex(predicate)
  assert.ok(index >= 0, `Missing ${label}`)
  return index
}
const isCut = (action, generation) => (row) =>
  row.kind === 'visibility-cut' && row.action === action && row.generations[0] === generation

function requestCut(trace, instance, generation) {
  const index = locate(
    trace,
    ({ event }) => event?.kind === 'request' && event.instance === instance,
    'reentrant unrelated request',
  )
  assert.deepEqual(trace.slice(index, index + 4), [
    lifecycle({ kind: 'request', instance, action: 'dispose' }),
    lifecycle({ kind: 'close', generation, generations: [generation] }),
    { kind: 'visibility-cut', action: 'close', generations: [generation] },
    end,
  ])
  return index
}

export async function runReactionSweepEvidence(api) {
  const { callback, createLifecycleRuntime, defineComponent, defineService, priorityRegister, select } =
    api
  const Gate = defineService('optional selection', {})
  const Policies = defineService('agent policies', { policy: priorityRegister() })
  const Subject = select(Policies, { activate: ['policy'] })
  const PortA = defineService('agent A reads', { read: callback() })
  const PortB = defineService('agent B reads', { read: callback() })
  const entered = Promise.withResolvers()
  const release = Promise.withResolvers()
  const releases = []
  const captures = { owner: [], peer: [] }
  let notify
  const agent = (name, port) =>
    defineComponent({ name, exports: [Policies, port] }, (ctx) => {
      ctx.provide(Policies)
      ctx.provide(port)
      ctx.use(port).read((key, scope) => scope.use(Policies).policy(key))
    })
  const First = agent('agent A', PortA)
  const Second = agent('agent B', PortB)
  const Flag = defineComponent({ name: 'equal gate provider', exports: [Gate] }, (ctx) =>
    ctx.provide(Gate),
  )
  const Lexical = defineComponent({ name: 'lexical child', requires: [Subject] }, (ctx) => {
    ctx.use(Subject).policy('lexical', { value: 'lexical' })
  })
  const Nested = defineComponent({ name: 'nested reaction', requires: [Subject] }, (ctx) => {
    ctx.use(Subject).policy('nested', { value: 'nested' })
  })
  const Reaction = defineComponent(
    {
      name: 'outer reaction',
      requires: [Subject],
      children: [Lexical],
      reactions: [{ component: Nested, subject: Subject }],
    },
    (ctx) => {
      const listener = () => notify?.()
      ctx.acquire({
        acquire() {
          ctx.signal.addEventListener('abort', listener, { once: true })
          return listener
        },
        async release(owned) {
          ctx.signal.removeEventListener('abort', owned)
          entered.resolve()
          await release.promise
          releases.push('reaction')
        },
      })
      ctx.use(Subject).policy('outer', { value: 'outer' })
      ctx.spawn(Lexical, undefined)
    },
  )
  const Owner = defineComponent(
    {
      name: 'optional owner',
      optional: [Gate],
      reactions: [{ component: Reaction, subject: Subject }],
    },
    (ctx) => {
      captures.owner.push(ctx.has(Gate))
      ctx.acquire({ acquire: () => undefined, release: () => void releases.push('owner') })
    },
  )
  const Peer = defineComponent({ name: 'optional peer', optional: [Gate] }, (ctx) => {
    captures.peer.push(ctx.has(Gate))
  })
  const Bystander = defineComponent({ name: 'unrelated retiree' }, (ctx) => {
    ctx.acquire({ acquire: () => undefined, release: () => void releases.push('unrelated') })
  })
  const runtime = createLifecycleRuntime({
    roots: [First, Second, Flag, Owner, Peer, Bystander],
    traceRetirementScheduling: true,
  })
  const readA = runtime.bind(PortA).read
  const readB = runtime.bind(PortB).read
  const first = runtime.install(First, undefined)
  const second = runtime.install(Second, undefined)
  const flag = runtime.install(Flag, undefined)
  const owner = runtime.install(Owner, undefined)
  const peer = runtime.install(Peer, undefined)
  const bystander = runtime.install(Bystander, undefined)
  const reaction = runtime.react(owner, Reaction, first, undefined)
  const nested = runtime.react(reaction, Nested, second, undefined)
  const row = (name) => runtime.inspect().instances.find(({ component }) => component === name)
  const expired = [
    'optional owner',
    'outer reaction',
    'lexical child',
    'nested reaction',
    'optional peer',
  ].map(row)
  const [oldOwner, oldReaction, oldLexical, oldNested, oldPeer] = expired
  const unrelated = row('unrelated retiree')
  const subjects = [row('agent A'), row('agent B')]
  let observed, tie, trigger
  try {
    assert.deepEqual(captures, { owner: [true], peer: [true] })
    assert.deepEqual(await readA('lexical'), value('lexical'))
    assert.deepEqual(await readA('nested'), absent)
    assert.deepEqual(await readB('nested'), value('nested'))
    notify = () => {
      const before = runtime.inspect().instances
      const reads = [readA('outer'), readA('lexical'), readB('nested')]
      let denial
      try {
        runtime.react(owner, Reaction, first, undefined)
      } catch (error) {
        denial = error
      }
      runtime.requestDispose(bystander)
      observed = { before, reads, denial, after: runtime.inspect().instances }
    }
    // A second provider at the same priority invalidates the captured optional winner.
    tie = runtime.install(Flag, undefined, { instance: 20 })
    trigger = runtime.inspect().instances.find(({ scope }) => scope[0][1] === 20)
    assert.ok(observed)
    assert.match(observed.denial?.message ?? '', /Invoke intersection reactions from the host/)
    const phase = (rows, generation) => rows.find((entry) => entry.generation === generation)?.phase
    for (const { generation } of expired) assert.equal(phase(observed.before, generation), 'draining')
    for (const { generation } of subjects) assert.equal(phase(observed.before, generation), 'active')
    assert.equal(phase(observed.before, unrelated.generation), 'active')
    assert.equal(phase(observed.after, unrelated.generation), 'draining')
    assert.deepEqual(await Promise.all(observed.reads), [absent, absent, absent])
    await entered.promise
    await runtime.dispose(bystander)
    assert.ok(releases.includes('unrelated'))
    assert.ok(!releases.includes('reaction') && !releases.includes('owner'))
    release.resolve()
    await runtime.settle()
    assert.deepEqual(captures, { owner: [true, false], peer: [true, false] })
    assert.equal(row('optional owner').instance, oldOwner.instance)
    assert.notEqual(row('optional owner').generation, oldOwner.generation)
    assert.equal(row('optional peer').instance, oldPeer.instance)
    assert.notEqual(row('optional peer').generation, oldPeer.generation)
    assert.ok(
      !runtime
        .inspect()
        .instances.some(({ instance }) =>
          [oldReaction, oldLexical, oldNested].some((old) => old.instance === instance),
        ),
    )
  } finally {
    notify = undefined
    release.resolve()
    for (const handle of [nested, reaction, owner, peer, bystander, first, second, tie, flag].filter(
      Boolean,
    ))
      await runtime.dispose(handle)
  }
  assert.deepEqual(runtime.inspect(), { instances: [], cleanupFailures: [] })
  const trace = runtime.takeChronologicalTrace()
  const triggerCut = locate(trace, isCut('publish', trigger.generation), 'optional tie publication cut')
  const sweepOrigin = triggerCut + 2
  const ownerClose = sweepOrigin + 1
  const peerClose = ownerClose + 1
  const cut = peerClose + 1
  const cutEnd = cut + 1
  assert.deepEqual(trace.slice(triggerCut + 1, cutEnd + 1), [
    end,
    origin,
    lifecycle({
      kind: 'close',
      generation: oldOwner.generation,
      generations: [oldOwner, oldReaction, oldLexical, oldNested].map(({ generation }) => generation),
    }),
    lifecycle({ kind: 'close', generation: oldPeer.generation, generations: [oldPeer.generation] }),
    {
      kind: 'visibility-cut',
      action: 'close',
      generations: expired.map(({ generation }) => generation),
    },
    end,
  ])
  const unrelatedRequest = requestCut(trace, unrelated.instance, unrelated.generation)
  assert.ok(cutEnd < unrelatedRequest)
  assert.equal(
    trace.slice(cutEnd + 1, unrelatedRequest).filter(({ event }) => event?.kind === 'route').length,
    3,
  )
  const removal = locate(
    trace,
    ({ event }) => event?.kind === 'remove' && event.instance === unrelated.instance,
    'unrelated removal',
  )
  const retired = locate(
    trace,
    ({ event }) => event?.kind === 'finish' && event.generation === oldReaction.generation,
    'held reaction release',
  )
  assert.ok(removal < retired)
  return {
    trace,
    triggerCut,
    sweepOrigin,
    ownerClose,
    peerClose,
    cut,
    cutEnd,
    unrelatedRequest,
    expired,
    unrelated,
    subjects,
  }
}

export async function runReactionMicrotaskReentryEvidence(api) {
  const {
    createLifecycleRuntime,
    defineComponent,
    defineService,
    operation,
    priorityRegister,
    select,
  } = api
  const Flag = defineService('optional flag', {})
  const SubjectProtocol = defineService('reaction subject', {})
  const Subject = select(SubjectProtocol, {})
  const Bucket = defineService('stable bucket', { value: priorityRegister() })
  const Derived = defineService('derived output', { read: operation() })
  const entered = Promise.withResolvers()
  const aborted = Promise.withResolvers()
  const release = Promise.withResolvers()
  const SubjectOwner = defineComponent({ name: 'agent', exports: [SubjectProtocol] }, (ctx) =>
    ctx.provide(SubjectProtocol),
  )
  const BucketOwner = defineComponent({ name: 'bucket', exports: [Bucket] }, (ctx) =>
    ctx.provide(Bucket),
  )
  const Effect = defineComponent(
    { name: 'watched attachment', requires: [Subject, Bucket], provides: [Derived] },
    (ctx) => {
      ctx.derive({ service: Bucket, member: 'value', keys: [] }, Derived, async (_, scope) => {
        scope.signal.addEventListener('abort', () => aborted.resolve(), { once: true })
        entered.resolve()
        await release.promise
        return { read: () => 'late' }
      })
    },
  )
  const Owner = defineComponent(
    {
      name: 'owner',
      requires: [Bucket],
      optional: [Flag],
      reactions: [{ component: Effect, subject: Subject }],
    },
    () => {},
  )
  const Bystander = defineComponent({ name: 'unrelated' }, () => {})
  const FlagOwner = defineComponent({ name: 'flag', exports: [Flag] }, (ctx) => ctx.provide(Flag))
  const runtime = createLifecycleRuntime({
    roots: [SubjectOwner, BucketOwner, Owner, Bystander, FlagOwner],
    traceRetirementScheduling: true,
  })
  const subject = runtime.install(SubjectOwner, undefined)
  const bucket = runtime.install(BucketOwner, undefined)
  const owner = runtime.install(Owner, undefined)
  const bystander = runtime.install(Bystander, undefined)
  const effect = runtime.react(owner, Effect, subject, undefined)
  const [, , ownerRow, unrelated, effectRow] = runtime.inspect().instances
  let armed = true
  let hookError
  let flag
  // With the draft already running, its cancellation is the first native
  // microtask submitted by the optional-view sweep.
  const hook = createHook({
    init(_id, type) {
      if (!armed || type !== 'Microtask') return
      armed = false
      try {
        runtime.requestDispose(bystander)
      } catch (error) {
        hookError = error
      }
    },
  })
  try {
    await entered.promise
    hook.enable()
    try {
      flag = runtime.install(FlagOwner, undefined)
    } finally {
      hook.disable()
    }
    assert.ifError(hookError)
    assert.equal(armed, false)
    await aborted.promise
    await runtime.dispose(bystander)
    assert.equal(
      runtime.inspect().instances.find(({ instance }) => instance === effectRow.instance)?.phase,
      'draining',
    )
  } finally {
    hook.disable()
    release.resolve()
    for (const handle of [effect, bystander, owner, subject, bucket, flag].filter(Boolean))
      await runtime.dispose(handle)
  }
  assert.deepEqual(runtime.inspect(), { instances: [], cleanupFailures: [] })
  const trace = runtime.takeChronologicalTrace()
  const cut = locate(trace, isCut('close', ownerRow.generation), 'watched reaction withdrawal cut')
  const [sweep, close] = trace.slice(cut - 2, cut)
  assert.deepEqual(sweep, origin)
  assert.deepEqual(
    close,
    lifecycle({
      kind: 'close',
      generation: ownerRow.generation,
      generations: [ownerRow.generation, effectRow.generation],
    }),
  )
  assert.deepEqual(trace[cut].generations, [ownerRow.generation, effectRow.generation])
  const watched = trace.find(({ event, kind }) => kind === 'reactive' && event.kind === 'watch')
  assert.deepEqual(trace[cut + 1], {
    kind: 'reactive',
    event: { kind: 'close', watch: watched.event.watch },
  })
  assert.deepEqual(trace[cut + 2], end)
  const unrelatedRequest = requestCut(trace, unrelated.instance, unrelated.generation)
  assert.equal(unrelatedRequest, cut + 3)
  const finished = locate(
    trace,
    ({ kind, event }) =>
      kind === 'reactive' && event.kind === 'finish' && event.watch === watched.event.watch,
    'retired draft finish',
  )
  const unrelatedRemoved = locate(
    trace,
    ({ event }) => event?.kind === 'remove' && event.instance === unrelated.instance,
    'independent removal',
  )
  assert.ok(unrelatedRemoved < finished)
  return {
    trace,
    sweepOrigin: cut - 2,
    cut,
    cutEnd: cut + 2,
    unrelatedRequest,
    unrelated,
    owner: ownerRow,
    effect: effectRow,
  }
}

export async function verifyReactionSweepReplay(api, replay) {
  const sweep = await runReactionSweepEvidence(api)
  const reentry = await runReactionMicrotaskReentryEvidence(api)
  const { trace, ownerClose, peerClose, cut, cutEnd } = sweep
  const { event: owner } = trace[ownerClose]
  const variants = [
    [trace, ownerClose, trace[peerClose]],
    [
      trace,
      ownerClose,
      {
        kind: 'lifecycle',
        event: { ...owner, generations: owner.generations.slice(0, -1) },
      },
    ],
    [trace, cut, { ...trace[cut], generations: trace[cut].generations.slice(0, -1) }],
    [trace, cutEnd + 1, { kind: 'cleanup-queued', generation: owner.generation }],
    [trace, cutEnd + 1, { kind: 'retirement-drained' }],
    [reentry.trace, reentry.cutEnd, reentry.trace[reentry.unrelatedRequest]],
  ]
  for (const [original, index, foreign] of variants) {
    const changed = [...original]
    changed.splice(index, 0, foreign)
    verifyReactionChronology(replay, changed, index)
  }
  const sweepReceipts = verifyReactionChronology(replay, trace)
  const reentryReceipts = verifyReactionChronology(replay, reentry.trace)
  return { sweepReceipts, reentryReceipts, rejected: variants.length }
}
