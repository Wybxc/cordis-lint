import assert from 'node:assert/strict'
import { test } from 'node:test'
import { setImmediate as afterTurn } from 'node:timers/promises'
import * as api from 'cordis-safe'
import {
  createPublicationFixture,
  newPublication as fresh,
  oldPublication as old,
} from '../../verification/conformance/publication-lease-evidence.mjs'

function fixture(context, options) {
  const publication = createPublicationFixture(api, options)
  context.after(() => publication.close())
  return publication
}

const value = (result) => ({ kind: 'value', value: result })
const calls = (trace) => trace.filter(({ kind }) => kind === 'call' || kind === 'ack')

function assertAckBeforeRelease(trace, held) {
  const ack = trace.findIndex(
    ({ kind, draft, call }) => kind === 'ack' && draft === held.draft && call === held.call,
  )
  const claim = trace.findIndex(
    ({ kind, draft, action }) => kind === 'lease' && draft === held.draft && action === 'claim',
  )
  assert.ok(ack >= 0 && claim > ack)
}

function assertChronologicalLease(runtime, held) {
  const chronology = runtime.takeChronologicalTrace()
  const openedAt = chronology.findIndex(
    (item) =>
      item.kind === 'publication-open' &&
      item.watch === held.watch &&
      item.draft === held.draft &&
      item.lease === held.call,
  )
  assert.ok(openedAt >= 0)
  const opened = chronology[openedAt]
  const declaration = chronology.find(
    (item) => item.kind === 'publication-declare' && item.watch === opened.watch,
  )
  const projection = chronology.find(
    ({ kind, event }) =>
      kind === 'lifecycle' && event.kind === 'projection' && event.projection === opened.projection,
  )?.event
  assert.ok(declaration && projection)
  assert.equal(opened.lane, declaration.lane)
  assert.equal(opened.lane, projection.service)
  assert.equal(opened.provider, declaration.provider)
  assert.equal(declaration.members.length, 3)

  const starts = chronology.filter(
    (item) => item.kind === 'publication-member-start' && item.scope === opened.scope,
  )
  assert.deepEqual(
    starts.map(({ member }) => member).sort((a, b) => a - b),
    [...projection.invoke].sort((a, b) => a - b),
  )
  assert.deepEqual(
    starts.map(({ work }) => work),
    [0, 1],
  )
  for (const start of starts) {
    assert.deepEqual(
      [start.watch, start.draft, start.lease, start.lane, start.provider],
      [opened.watch, opened.draft, opened.lease, opened.lane, opened.provider],
    )
    assert.ok(
      chronology.some(
        (item, index) =>
          index > chronology.indexOf(start) &&
          item.kind === 'lifecycle' &&
          item.event.kind === 'invocation' &&
          item.event.call === opened.scope &&
          item.event.action.kind === 'operation-finish' &&
          item.event.action.ticket === start.work,
      ),
    )
  }
  const newPublished = chronology.findIndex(
    ({ kind, event }) =>
      kind === 'reactive' &&
      event.kind === 'publish' &&
      event.watch === opened.watch &&
      event.draft === 1,
  )
  assert.ok(openedAt < chronology.indexOf(starts[0]))
  assert.ok(
    chronology.indexOf(starts[0]) < newPublished && chronology.indexOf(starts[1]) > newPublished,
  )
  const closedAt = chronology.findIndex(
    (item) => item.kind === 'publication-close' && item.scope === opened.scope,
  )
  const claimAt = chronology.findIndex(
    ({ kind, event }) =>
      kind === 'reactive' &&
      event.kind === 'lease' &&
      event.watch === opened.watch &&
      event.draft === opened.draft &&
      event.action === 'claim',
  )
  assert.ok(chronology.indexOf(starts[1]) < closedAt && closedAt < claimAt)
  assert.deepEqual(chronology[closedAt], {
    kind: 'publication-close',
    scope: opened.scope,
    watch: opened.watch,
    draft: opened.draft,
    lease: opened.lease,
  })
  assert.equal(
    chronology.some(
      ({ kind, event }) =>
        kind === 'lifecycle' && event.kind === 'local-scope' && event.call === opened.scope,
    ),
    false,
  )
  const raw = runtime.takeLifecycleTrace()
  assert.ok(raw.some(({ kind, call }) => kind === 'call' && call === opened.parent))
  assert.ok(
    raw.some(
      ({ kind, call, parent, work }) =>
        kind === 'local-scope' &&
        call === opened.scope &&
        parent === opened.parent &&
        work === opened.work,
    ),
  )
}

test(
  'a grouped SQLite publication lease keeps both methods on one draft across replacement',
  { timeout: 10_000 },
  async (context) => {
    const { runtime, actions, run, update, pause } = fixture(context)
    await runtime.settle()
    runtime.takeReactiveTrace()

    const retainedPause = pause()
    const retained = run({ mode: 'publication', pause: retainedPause })
    const { methods, summary } = await Promise.race([retainedPause.entered.promise, retained])
    assert.deepEqual(summary, old.summary)
    assert.ok(Object.isFrozen(methods))
    assert.deepEqual(Object.keys(methods).sort(), ['details', 'summary'])
    assert.equal(methods.internal, undefined)
    const retainedPrefix = calls(runtime.takeReactiveTrace())
    assert.equal(retainedPrefix.length, 1)
    const [held] = retainedPrefix
    assert.equal(held.kind, 'call')
    assert.equal(held.draft, 0)

    const ordinaryPause = pause()
    const ordinary = run({ mode: 'use', pause: ordinaryPause })
    const ordinaryPrefix = await Promise.race([ordinaryPause.entered.promise, ordinary])
    assert.deepEqual(ordinaryPrefix.summary, old.summary)
    assert.deepEqual(
      calls(runtime.takeReactiveTrace()).map(({ kind, draft }) => [kind, draft]),
      [
        ['call', 0],
        ['ack', 0],
      ],
    )

    update()
    await runtime.settle()
    assert.deepEqual(await run({ mode: 'publication' }), value(fresh))
    let drained = false
    const drain = runtime.drainRetired().then(() => {
      drained = true
    })
    await afterTurn()
    assert.equal(drained, false)
    assert.deepEqual(actions, ['open:0', 'open:1'])

    await assert.rejects(run({ mode: 'borrow', methods }))
    ordinaryPause.resume.resolve()
    assert.deepEqual(await ordinary, value({ summary: old.summary, details: fresh.details }))
    assert.equal(actions.includes('close:0'), false)

    retainedPause.resume.resolve()
    assert.deepEqual(await retained, value(old))
    await drain
    assert.deepEqual(actions, ['open:0', 'open:1', 'close:0'])
    const tail = runtime.takeReactiveTrace()
    assertAckBeforeRelease(tail, held)
    assert.deepEqual(
      calls(tail).map(({ kind, draft }) => [kind, draft]),
      [
        ['call', 1],
        ['ack', 1],
        ['call', 1],
        ['ack', 1],
        ['ack', 0],
      ],
    )

    assertChronologicalLease(runtime, held)
    const escaped = methods.details
    await assert.rejects(async () => escaped())
  },
)

test(
  'discarding a publication promise leaves the old draft owned by the caller across replacement',
  { timeout: 10_000 },
  async (context) => {
    const { runtime, actions, run, update, pause } = fixture(context)
    await runtime.settle()
    const gate = pause()
    const pending = run({ mode: 'discard-publication', pause: gate })
    const { summary, methods } = await Promise.race([gate.entered.promise, pending])
    assert.deepEqual(summary, old.summary)
    let finished = false
    void pending.then(() => (finished = true))
    const [held] = calls(runtime.takeReactiveTrace())
    assert.equal(held.kind, 'call')
    assert.equal(held.draft, 0)

    update()
    await runtime.settle()
    assert.deepEqual(await run({ mode: 'publication' }), value(fresh))
    await afterTurn()
    assert.equal(finished, false)
    assert.deepEqual(actions, ['open:0', 'open:1'])

    gate.resume.resolve()
    assert.deepEqual(await pending, value('dispatched'))
    await runtime.drainRetired()
    assert.deepEqual(actions, ['open:0', 'open:1', 'close:0'])
    assertAckBeforeRelease(runtime.takeReactiveTrace(), held)
    const chronology = runtime.takeChronologicalTrace()
    const opened = chronology.find(
      ({ kind, draft, lease }) =>
        kind === 'publication-open' && draft === held.draft && lease === held.call,
    )
    assert.ok(opened)
    const indexOfAck = (call) =>
      chronology.findIndex(
        ({ kind, event }) => kind === 'lifecycle' && event.kind === 'ack' && event.call === call,
      )
    const closed = chronology.findIndex(
      ({ kind, scope }) => kind === 'publication-close' && scope === opened.scope,
    )
    assert.ok(closed >= 0 && closed < indexOfAck(opened.parent))
    const raw = runtime.takeLifecycleTrace()
    const indexOfRawAck = (call) => raw.findIndex((item) => item.kind === 'ack' && item.call === call)
    assert.ok(
      raw.some(
        ({ kind, call, parent, work }) =>
          kind === 'local-scope' &&
          call === opened.scope &&
          parent === opened.parent &&
          work === opened.work,
      ),
    )
    assert.ok(
      indexOfRawAck(opened.scope) >= 0 && indexOfRawAck(opened.scope) < indexOfRawAck(opened.parent),
    )
    await assert.rejects(async () => methods.details())
  },
)

test(
  'a throwing synchronous lease body revokes methods before waiting for detached work',
  { timeout: 10_000 },
  async (context) => {
    const { runtime, actions, run, update, pause } = fixture(context)
    await runtime.settle()
    const gate = pause()
    const late = Promise.withResolvers()
    const failure = new Error('publication body failed')
    const completion = run({ mode: 'detach', failure, gate, late })
    void completion.catch(() => {})
    await Promise.race([gate.entered.promise, completion])
    assert.equal(
      await late.promise,
      false,
      'an owning microtask cannot call after synchronous body end',
    )

    update()
    await runtime.settle()
    let drained = false
    const drain = runtime.drainRetired().then(() => {
      drained = true
    })
    await afterTurn()
    assert.equal(drained, false)
    assert.deepEqual(actions, ['open:0', 'open:1'])
    const before = runtime.takeReactiveTrace()
    const held = before.find(({ kind, draft }) => kind === 'call' && draft === 0)
    assert.ok(held)
    assert.equal(
      before.some(({ kind, draft, call }) => kind === 'ack' && draft === 0 && call === held.call),
      false,
    )

    gate.resume.resolve()
    await assert.rejects(completion, (reason) => reason === failure)
    await drain
    assert.deepEqual(actions, ['open:0', 'open:1', 'close:0'])
    assertAckBeforeRelease(runtime.takeReactiveTrace(), held)
  },
)

test(
  'publication lease admission requires an exact granted watch with a current draft',
  { timeout: 10_000 },
  async (context) => {
    const { runtime, run, initial, references } = fixture(context, { holdInitial: true })
    const { Plain, Published, Visible, Lookalike, NoInvoke } = references
    const refusedBody = () => assert.fail('a refused admission entered the user callback')
    await initial.entered.promise
    await assert.rejects(run({ mode: 'try-reference', ref: Visible, body: refusedBody }), TypeError)
    assert.equal(calls(runtime.takeReactiveTrace()).length, 0)

    initial.resume.resolve()
    await runtime.settle()
    for (const ref of [Plain, Published, Lookalike, NoInvoke, Object.freeze({ ...Visible })]) {
      await assert.rejects(run({ mode: 'try-reference', ref, body: refusedBody }), TypeError)
    }
    assert.equal(calls(runtime.takeReactiveTrace()).length, 0)
    assert.deepEqual(await run({ mode: 'publication' }), value(old))
  },
)

test(
  'cancelling the parent revokes its active publication methods but retains cleanup ownership',
  { timeout: 10_000 },
  async (context) => {
    const { runtime, actions, update, pause, references } = fixture(context)
    await runtime.settle()
    const gate = pause()
    const controller = new AbortController()
    const interrupted = runtime.bind(references.Client, { signal: controller.signal }).run({
      mode: 'publication',
      pause: gate,
    })
    void interrupted.catch(() => {})
    await Promise.race([gate.entered.promise, interrupted])
    const held = runtime.takeReactiveTrace().find(({ kind, draft }) => kind === 'call' && draft === 0)
    assert.ok(held)

    const reason = new Error('cancel publication reader')
    controller.abort(reason)
    update()
    await runtime.settle()
    let drained = false
    const drain = runtime.drainRetired().then(() => {
      drained = true
    })
    await afterTurn()
    assert.equal(drained, false)
    assert.deepEqual(actions, ['open:0', 'open:1'])
    assert.equal(
      runtime
        .takeReactiveTrace()
        .some(({ kind, draft, call }) => kind === 'ack' && draft === 0 && call === held.call),
      false,
    )

    gate.resume.resolve()
    await assert.rejects(interrupted, (error) => error === reason)
    await drain
    assert.deepEqual(actions, ['open:0', 'open:1', 'close:0'])
    assertAckBeforeRelease(runtime.takeReactiveTrace(), held)
  },
)
