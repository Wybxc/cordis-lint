import assert from 'node:assert/strict'
import { setTimeout as delay } from 'node:timers/promises'
import { DatabaseSync } from 'node:sqlite'
import { checkReplay, wireDirectLifecycle } from './direct-lifecycle.mjs'
import { openBlueGreenRouter } from './report-blue-green.mjs'

function bounded(promise, label) {
  return Promise.race([
    promise,
    delay(10_000, undefined, { ref: false }).then(() => {
      throw new Error('Timed out waiting for ' + label + '.')
    }),
  ])
}

export async function runProviderRebindingEvidence(api) {
  const {
    callback,
    createLifecycleRuntime,
    defineComponent,
    defineRealm,
    defineService,
    operation,
    select,
  } = api
  const Store = defineService('K4 SQLite provider', {
    ask: callback(),
    read: operation(),
    request: operation(),
    secret: operation(),
  })
  const Public = select(Store, { invoke: ['ask', 'read'] })
  const Query = defineService('K4 inherited consumer', { which: callback() })
  const data = defineRealm('K4 data')
  const edge = defineRealm('K4 edge', { imports: [{ service: Store, from: data, allow: [Public] }] })
  const isolated = defineRealm('K4 isolated')

  const held = Promise.withResolvers()
  const finish = Promise.withResolvers()
  const connections = []
  const closed = []
  let serial = 0

  function provider(name, priority) {
    return defineComponent({ name, exports: [{ service: Store, priority }] }, (ctx) => {
      const database = ctx.acquire({
        acquire() {
          const db = new DatabaseSync(':memory:')
          try {
            db.exec('CREATE TABLE deployment (name TEXT, serial INTEGER)')
            db.prepare('INSERT INTO deployment VALUES (?, ?)').run(name, ++serial)
            connections.push({ name, serial, db })
            return db
          } catch (error) {
            db.close()
            throw error
          }
        },
        release(db) {
          db.close()
          closed.push(db)
        },
      })
      const read = () => ({ ...database.prepare('SELECT name, serial FROM deployment').get() })
      ctx.provide(Store, {
        read,
        secret: () => 'provider-private',
        request: ctx.implement(async (scope, hold) => {
          const before = scope.self(Store).read()
          if (hold) {
            held.resolve(before)
            await finish.promise
          }
          return { before, after: scope.self(Store).read() }
        }),
      })
      ctx.use(Store).ask(async (hold, scope) => {
        const provider = scope.use(Store)
        const result = await provider.request(hold)
        if (!hold) return result
        await assert.rejects(provider.request(false), /invocation view is closed/)
        return { ...result, callerAfter: provider.read() }
      })
    })
  }

  const low = provider('lower', 0)
  const high = provider('higher', 10)
  const peer = provider('equal', 10)
  const other = provider('isolated', 20)
  const Router = defineComponent({ name: 'K4 edge registry', exports: [Query] }, (ctx) =>
    ctx.provide(Query),
  )
  const Child = defineComponent({ name: 'K4 child', requires: [Query, Public] }, (ctx) => {
    ctx.use(Query).which((_input, scope) => {
      assert.throws(() => scope.use(Store), /outside this invocation’s pinned bindings/)
      return scope.use(Public).read()
    })
  })
  const Parent = defineComponent(
    { name: 'K4 lexical owner', requires: [Query, Public], children: [Child] },
    (ctx) => ctx.spawn(Child),
  )
  const runtime = createLifecycleRuntime({
    roots: [
      ...[low, high, peer].map((component) => ({ component, realm: data })),
      { component: other, realm: isolated },
      ...[Router, Parent].map((component) => ({ component, realm: edge })),
    ],
    traceLifecycle: true,
  })
  const trace = []
  const checkpoints = {}
  function checkpoint(name) {
    trace.push(...runtime.takeLifecycleTrace())
    checkpoints[name] = trace.length
  }
  const handles = new Set()
  function install(component, realm) {
    const handle = runtime.install(component, undefined, { realm })
    handles.add(handle)
    return handle
  }
  async function dispose(handle) {
    await runtime.dispose(handle)
    handles.delete(handle)
  }

  const external = runtime.bind(Public, { realm: edge })
  const inherited = runtime.bind(Query, { realm: edge })
  const independent = runtime.bind(Store, { realm: isolated })
  assert.equal(external.secret, undefined)
  assert.equal(external.request, undefined)
  assert.throws(() => runtime.bind(Store, { realm: edge }), /does not grant this service access/)

  const body = (name, serial) => ({ name, serial })
  const value = (result) => ({ status: 200, body: result })
  const serving = (selected) => value({ before: selected, after: selected })
  let http
  let old
  let retirement
  try {
    const first = install(low, data)
    install(other, isolated)
    install(Router, edge)
    install(Parent, edge)
    await runtime.settle()
    http = await openBlueGreenRouter((path, hold) => {
      if (path === '/inherited') return inherited.which(undefined)
      if (path === '/isolated') return independent.ask(false)
      return external.ask(hold)
    })
    const get = (path) => bounded(http.get(path), path)
    const initial = body('lower', 1)
    const independentView = body('isolated', 2)
    assert.deepEqual(await get('/provider'), serving(initial))
    assert.deepEqual(await get('/inherited'), value(initial))
    assert.deepEqual(await get('/isolated'), serving(independentView))

    old = get('/provider?hold')
    void old.catch(() => {})
    assert.deepEqual(await bounded(held.promise, 'the old provider child'), initial)
    checkpoint('held')

    const firstWinner = install(high, data)
    await runtime.settle()
    const higher = body('higher', 3)
    assert.deepEqual(await get('/provider'), serving(higher))
    assert.deepEqual(await get('/inherited'), value(higher))
    checkpoint('higher')

    const equal = install(peer, data)
    await runtime.settle()
    assert.equal((await get('/provider')).status, 409)
    assert.equal((await get('/inherited')).status, 404)
    assert.deepEqual(await get('/isolated'), serving(independentView))
    checkpoint('conflict')

    await dispose(equal)
    await runtime.settle()
    assert.deepEqual(await get('/provider'), serving(higher))
    assert.deepEqual(await get('/inherited'), value(higher))
    await dispose(firstWinner)
    await runtime.settle()
    assert.deepEqual(await get('/provider'), serving(initial))
    assert.deepEqual(await get('/inherited'), value(initial))
    checkpoint('fallback')

    const secondWinner = install(high, data)
    await runtime.settle()
    const replacement = body('higher', 5)
    retirement = dispose(first)
    const firstDatabase = connections[0].db
    assert.equal(closed.includes(firstDatabase), false)
    assert.equal(firstDatabase.prepare('SELECT serial FROM deployment').get().serial, 1)
    assert.deepEqual(await get('/provider'), serving(replacement))
    assert.deepEqual(await get('/inherited'), value(replacement))
    checkpoint('retiring')

    finish.resolve()
    assert.deepEqual(await old, value({ before: initial, after: initial, callerAfter: initial }))
    await bounded(retirement, 'the old SQLite generation retirement')
    assert.equal(closed.includes(firstDatabase), true)
    assert.throws(() => firstDatabase.prepare('SELECT serial FROM deployment'))
    assert.deepEqual(await get('/provider'), serving(replacement))
    checkpoint('retired')

    await dispose(secondWinner)
    await runtime.settle()
    assert.equal((await get('/provider')).status, 404)
    assert.equal((await get('/inherited')).status, 404)
    assert.deepEqual(await get('/isolated'), serving(independentView))
  } finally {
    finish.resolve()
    await Promise.allSettled([old, retirement])
    await Promise.all([...handles].map(dispose))
    await http?.close()
    checkpoint('finished')
  }
  assert.deepEqual(runtime.inspect().cleanupFailures, [])
  assert.equal(closed.length, connections.length)
  return { trace, checkpoints }
}

function only(trace, accepts, label) {
  const matches = trace.flatMap((event, index) => (accepts(event, index) ? [{ event, index }] : []))
  assert.equal(matches.length, 1, label)
  return matches[0]
}

export function verifyProviderRebinding(replay, { trace, checkpoints }) {
  const held = trace.findLast(
    (event, index) => index < checkpoints.held && event.kind === 'provider-call',
  )
  assert.ok(held, 'The old provider invocation is admitted at the hold checkpoint.')
  const root = only(trace, (event) => event.kind === 'call' && event.call === held.parent, 'old call')
  const lower = held.generation
  const lane = held.service
  assert.ok(root.event.pins.includes(lower) && held.pins.includes(lower))
  const original = only(
    trace,
    (event) => event.kind === 'route' && event.request === root.event.request,
    'old qualified route',
  ).event
  assert.equal(original.generation, lower)
  assert.equal(original.service, lane)
  assert.ok(original.authority && original.realm !== undefined)
  const qualified = (event) =>
    event.kind === 'route' && event.service === lane && event.realm === original.realm
  const inInterval = (index, left, right) => checkpoints[left] <= index && index < checkpoints[right]
  const handover = only(
    trace,
    (event, index) => inInterval(index, 'held', 'higher') && qualified(event),
    'first higher provider route',
  )
  assert.equal(handover.event.result, 'value')
  assert.notEqual(handover.event.generation, lower)
  const conflict = only(
    trace,
    (event, index) => inInterval(index, 'higher', 'conflict') && qualified(event),
    'equal priority conflict',
  )
  assert.equal(conflict.event.result, 'conflict')
  const isolated = only(
    trace,
    (event, index) =>
      inInterval(index, 'higher', 'conflict') &&
      event.kind === 'route' &&
      event.realm !== original.realm,
    'unrelated Realm route',
  ).event
  const fallback = only(
    trace,
    (event, index) =>
      inInterval(index, 'conflict', 'fallback') && qualified(event) && event.generation === lower,
    'the same original provider after withdrawal',
  )
  assert.equal(fallback.event.result, 'value')
  const replacement = only(
    trace,
    (event, index) => inInterval(index, 'fallback', 'retiring') && qualified(event),
    'replacement route during old drain',
  ).event
  assert.equal(replacement.result, 'value')
  assert.notEqual(replacement.generation, lower)
  assert.notEqual(replacement.generation, handover.event.generation)

  const ack = (call) =>
    only(trace, (event) => event.kind === 'ack' && event.call === call, 'exact acknowledgment').index
  const childAck = ack(held.call)
  const parentAck = ack(held.parent)
  const childReadIndex = trace.findIndex(
    (event, index) =>
      checkpoints.retiring <= index &&
      event.kind === 'invocation' &&
      event.call === held.call &&
      event.action.kind === 'call-start',
  )
  assert.ok(childReadIndex >= checkpoints.retiring && childReadIndex < childAck)
  assert.deepEqual(trace[childReadIndex].action.provider, [lane, lower])
  assert.ok(childAck < parentAck)
  const finishingWork = only(
    trace,
    (event) =>
      event.kind === 'invocation' &&
      event.call === held.parent &&
      event.action.kind === 'operation-finish' &&
      event.action.ticket === held.work,
    'the parent finishes the exact child work item',
  ).index
  assert.ok(childAck < finishingWork && finishingWork < parentAck)
  const lateStartIndex = trace.findIndex(
    (event, index) =>
      finishingWork < index &&
      event.kind === 'invocation' &&
      event.call === held.parent &&
      event.action.kind === 'call-start',
  )
  assert.ok(finishingWork < lateStartIndex && lateStartIndex < parentAck)
  const lateWork = trace[lateStartIndex].action
  assert.deepEqual(lateWork.provider, [lane, lower])
  assert.ok(
    !trace.some(
      (event) =>
        event.kind === 'provider-call' &&
        event.parent === held.parent &&
        event.work === lateWork.ticket,
    ),
    'The attempted retired child operation has no admission.',
  )

  const closing = only(
    trace,
    (event) => event.kind === 'close' && event.generation === lower,
    'the exact lower provider retirement',
  )
  assert.ok(closing.index < checkpoints.retiring)
  const cleaning = only(
    trace,
    (event) => event.kind === 'clean' && event.generation === lower,
    'lower cleanup',
  )
  const resource = only(
    trace,
    (event) => event.kind === 'own' && event.generation === lower && event.resource === 'sync-resource',
    'lower SQLite inverse',
  ).event
  const undo = only(
    trace,
    (event) => event.kind === 'undo' && event.generation === lower && event.token === resource.token,
    'lower SQLite release receipt',
  ).index
  assert.ok(parentAck < cleaning.index && cleaning.index < undo && undo < checkpoints.retired)

  const forgedChild = (generation) => ({
    ...held,
    call: trace.length + 1,
    work: lateWork.ticket,
    generation,
    pins: [generation],
  })
  const probes = [
    [
      handover.index,
      { ...handover.event, generation: lower },
      'substitute a live lower-priority provider',
    ],
    [
      handover.index,
      { ...handover.event, realm: isolated.realm },
      'route an imported service in a different Realm',
    ],
    [
      conflict.index,
      {
        ...conflict.event,
        result: 'value',
        generation: handover.event.generation,
      },
      'choose one candidate of an equal priority conflict',
    ],
    [
      closing.index + 1,
      { kind: 'clean', generation: lower },
      'clean the retiring provider while its call holds remain',
    ],
    [
      childReadIndex,
      {
        ...trace[childReadIndex],
        action: {
          ...trace[childReadIndex].action,
          provider: [lane, replacement.generation],
        },
      },
      'retarget an admitted child to the new public winner',
    ],
    [childReadIndex, { kind: 'ack', call: held.call }, 'acknowledge the held provider child early'],
    [lateStartIndex + 1, forgedChild(lower), 'admit a new nested operation on the draining provider'],
    [
      lateStartIndex + 1,
      forgedChild(replacement.generation),
      'fallback to a different provider on a pinned parent ticket',
    ],
    [
      parentAck,
      { kind: 'clean', generation: lower },
      'clean after the child acknowledges but while the parent still pins',
    ],
  ]
  const commands = trace.flatMap((event, index) => [
    ...probes
      .filter(([at]) => at === index)
      .map(([, altered, probe]) => ({ command: wireDirectLifecycle(altered), probe })),
    { command: wireDirectLifecycle(event) },
  ])
  commands.push({ command: 'joint-complete' })
  checkReplay(replay, commands, 'qualified provider K4 handover')
  return { receipts: trace.length, refused: probes.length }
}
