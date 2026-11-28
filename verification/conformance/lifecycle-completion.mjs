import assert from 'node:assert/strict'
import { wireChronological } from './chronological-managed.mjs'
import { wireDirectLifecycle } from './direct-lifecycle.mjs'

function completion(replay, commands, expected, note) {
  const input = [...commands, 'joint-complete']
  const result = replay(input.join('\n') + '\n')
    .trimEnd()
    .split('\n')
    .map(JSON.parse)
  assert.equal(result.length, input.length)
  const rejected = result.slice(0, -1).findIndex(({ accepted }) => !accepted)
  assert.equal(rejected, -1, `${note} rejected actual transition ${input[rejected]}`)
  assert.equal(result.at(-1).accepted, expected, note)
}

function lifecycle(receipt, kind) {
  return receipt.kind === 'lifecycle' && receipt.event.kind === kind
}

function through(tape, predicate) {
  const index = tape.findIndex(predicate)
  assert.ok(index >= 0)
  return tape.slice(0, index + 1)
}

function throughPublication(tape) {
  const published = tape.findIndex(
    ({ kind, action }) => kind === 'visibility-cut' && action === 'publish',
  )
  assert.ok(published >= 0)
  const end = tape.findIndex(({ kind }, index) => index > published && kind === 'visibility-end')
  assert.ok(end > published)
  return tape.slice(0, end + 1)
}

export async function verifyLifecycleCompletion(api, directReplay, chronologicalReplay) {
  const { createLifecycleRuntime, defineComponent, defineService } = api
  const Clock = defineService('completion clock', {})
  const Low = defineComponent({ name: 'low clock', exports: [Clock] }, (ctx) => ctx.provide(Clock))
  const High = defineComponent(
    { name: 'high clock', exports: [{ service: Clock, priority: 2 }] },
    (ctx) => ctx.provide(Clock),
  )
  const Waiting = defineComponent({ name: 'waiting clock', requires: [Clock] }, () => {})
  const Optional = defineComponent({ name: 'optional clock', optional: [Clock] }, () => {})
  const Failed = defineComponent({ name: 'failed clock', requires: [Clock] }, () => {
    throw new Error('Saved failure for the captured clock')
  })
  const EmptyFailure = defineComponent({ name: 'empty-view failure' }, () => {
    throw new Error('Saved failure without a dependency capture')
  })
  const Closing = defineComponent({ name: 'closing resource' }, (ctx, release) => {
    ctx.acquire({ acquire: () => null, release })
  })
  const Starting = defineComponent({ name: 'zero-lease startup' }, (ctx, start) => {
    ctx.start(start)
  })
  const roots = [Low, High, Waiting, Optional, Failed, EmptyFailure, Closing, Starting]
  const make = () => createLifecycleRuntime({ roots, traceChronological: true })
  let positives = 0
  let negatives = 0
  function check(tape, expected, note) {
    completion(chronologicalReplay, tape.map(wireChronological), expected, note + ' (chronological)')
    const physical = tape
      .filter(({ kind }) => kind === 'lifecycle')
      .map(({ event }) => wireDirectLifecycle(event))
    completion(directReplay, physical, expected, note + ' (physical)')
    if (expected) positives++
    else negatives++
  }

  {
    const runtime = make()
    const root = runtime.install(Waiting, undefined)
    await runtime.settle()
    assert.equal(runtime.inspect().instances[0].phase, 'waiting')
    const tape = runtime.takeChronologicalTrace()
    check(tape, true, 'a missing required dependency is a stable dormant view')
    await runtime.dispose(root)
    const retirement = runtime.takeChronologicalTrace()
    check(
      [...tape, ...through(retirement, (row) => lifecycle(row, 'request'))],
      false,
      'a dormant disposed root still needs Remove',
    )
    check([...tape, ...retirement], true, 'removal completes the dormant root')
  }
  {
    const runtime = make()
    const root = runtime.install(Optional, undefined)
    await runtime.settle()
    const tape = runtime.takeChronologicalTrace()
    check(
      through(tape, (row) => lifecycle(row, 'root')),
      false,
      'an optional-only root can begin with an empty capture',
    )
    check(tape, true, 'an active root with a stable empty capture')
    await runtime.dispose(root)
  }
  {
    const runtime = make()
    const root = runtime.install(EmptyFailure, undefined)
    await runtime.settle()
    assert.equal(runtime.inspect().instances[0].phase, 'failed')
    check(runtime.takeChronologicalTrace(), true, 'a saved empty failure is terminal in the same view')
    await runtime.dispose(root)
  }
  for (const component of [Waiting, Failed]) {
    const runtime = make()
    const low = runtime.install(Low, undefined)
    const root = runtime.install(component, undefined)
    await runtime.settle()
    const tape = runtime.takeChronologicalTrace()
    if (component === Failed) check(tape, true, 'a saved failure matches the current required capture')
    const high = runtime.install(High, undefined)
    await runtime.settle()
    const replacement = runtime.takeChronologicalTrace()
    check(
      [...tape, ...throughPublication(replacement)],
      false,
      component === Failed
        ? 'a changed failure view enables another activation'
        : 'a superseded active capture still needs a sweep',
    )
    await runtime.dispose(root)
    await runtime.dispose(high)
    await runtime.dispose(low)
  }
  {
    const runtime = make()
    const entered = Promise.withResolvers()
    const finish = Promise.withResolvers()
    const root = runtime.install(Starting, async () => {
      entered.resolve()
      await finish.promise
    })
    const beforeStartup = runtime.takeChronologicalTrace()
    check(beforeStartup, false, 'a queued zero-ticket startup is still Starting')
    await entered.promise
    const inStartup = runtime.takeChronologicalTrace()
    check([...beforeStartup, ...inStartup], false, 'a running zero-ticket startup has not published')
    finish.resolve()
    await runtime.settle()
    check(
      [...beforeStartup, ...inStartup, ...runtime.takeChronologicalTrace()],
      true,
      'zero-ticket startup completed',
    )
    await runtime.dispose(root)
  }
  {
    const runtime = make()
    const entered = Promise.withResolvers()
    const finish = Promise.withResolvers()
    const root = runtime.install(Closing, async () => {
      entered.resolve()
      await finish.promise
    })
    const active = runtime.takeChronologicalTrace()
    const disposed = runtime.dispose(root)
    const marked = runtime.takeChronologicalTrace()
    check([...active, ...marked], false, 'a Draining generation still owns its resource')
    await entered.promise
    const cleaning = runtime.takeChronologicalTrace()
    check([...active, ...marked, ...cleaning], false, 'a Cleaning generation awaits resource release')
    finish.resolve()
    await disposed
    check(
      [...active, ...marked, ...cleaning, ...runtime.takeChronologicalTrace()],
      true,
      'resource release and removal completed',
    )
  }
  {
    const Left = defineService('dormant left', {})
    const Right = defineService('dormant right', {})
    const Missing = defineService('missing blocker', {})
    const DormantLeft = defineComponent(
      { name: 'dormant left', requires: [Missing], optional: [Right], exports: [Left] },
      (ctx) => ctx.provide(Left),
    )
    const DormantRight = defineComponent(
      { name: 'dormant right', requires: [Left], exports: [Right] },
      (ctx) => ctx.provide(Right),
    )
    assert.throws(
      () => createLifecycleRuntime({ roots: [DormantLeft, DormantRight] }),
      /Realm lifecycle dependency cycle prevents ranking/,
    )
    // The raw default-realm declaration wire has no RealmAdmit command. Both
    // instances wait for required providers; only the optional back edge changes.
    const dormant = (optionalBackEdge) =>
      [
        {
          kind: 'declare',
          component: 0,
          budget: 1,
          children: [],
          resources: [],
          dependencies: [[99, false, false], ...(optionalBackEdge ? [[11, false, true]] : [])],
          provisions: [[10, 0]],
        },
        {
          kind: 'declare',
          component: 1,
          budget: 1,
          children: [],
          resources: [],
          dependencies: [[10, false, false]],
          provisions: [[11, 0]],
        },
        { kind: 'root', component: 0, instance: 0, root: 0 },
        { kind: 'root', component: 1, instance: 1, root: 1 },
      ].map((event) => ({ kind: 'lifecycle', event }))
    check(dormant(true), false, 'a dormant optional cycle is not a ranked completed catalog')
    check(
      dormant(false),
      true,
      'the same dormant catalog is quiet after removing the optional back edge',
    )
  }
  console.log(
    `Rocq lifecycle completion: ${positives} quiet endpoints, ${negatives} refused prefixes in each replay.`,
  )
}

export function verifyGroupedSettlementCompletion(replay, { checkpoints, chronologicalTrace }) {
  const tape = chronologicalTrace.map(wireChronological)
  const waiting = {
    queuedLatest: 'the current grouped revision is queued',
    awaitLatest: 'two current builders are still preparing',
    activeObsolete: 'the current result can serve while older drafts remain',
    retiredDrainPending: 'the retired drain still waits for an old call and acquisition',
    oldPublishedDrained: 'the old published draft drained while an obsolete lease remains',
    retiredDrainedWhileServing: 'the retirement barrier resolved with a current call admitted',
    ownerDraining: 'a retired owner still holds its calls and leases',
    ownerOnlyObsolete: 'the last call ended while a retired owner still holds an acquisition',
  }
  for (const [name, note] of Object.entries(waiting)) {
    const end = checkpoints[name]
    assert.ok(Number.isInteger(end) && end > 0 && end < tape.length, name)
    completion(replay, tape.slice(0, end), false, note)
  }
  const finished = checkpoints.ownerFinished
  assert.ok(finished > checkpoints.ownerOnlyObsolete && finished < tape.length)
  completion(
    replay,
    tape.slice(0, finished),
    true,
    'the grouped owner and all its retirement work finished',
  )
  completion(replay, tape, true, 'final teardown of the remaining application')
  console.log(
    `Rocq grouped settlement: ${tape.length} receipts, ${Object.keys(waiting).length} refused prefixes and 2 quiet endpoints.`,
  )
}
