import assert from 'node:assert/strict'
import { EventEmitter, once } from 'node:events'
import { createServer } from 'node:http'
import { DatabaseSync } from 'node:sqlite'
import { wireDirectLifecycle } from './direct-lifecycle.mjs'

const health = '/healthz'
const notes = '/notes'
const absent = { status: 404, body: { error: 'absent' } }
const healthy = { status: 200, body: { status: 'ok' } }
const delivered = { kind: 'delivered', fulfilled: 1, rejected: [] }

async function listen(get) {
  const server = createServer(async (request, response) => {
    const cancellation = new AbortController()
    request.once('aborted', () => cancellation.abort())
    response.once('close', () => {
      if (!response.writableEnded) cancellation.abort()
    })
    let status
    let body
    try {
      const path = new URL(request.url, 'http://localhost').pathname
      const result = await get(path, cancellation.signal)
      status = result.kind === 'value' ? 200 : result.kind === 'conflict' ? 409 : 404
      body = result.kind === 'value' ? result.value : { error: result.kind }
    } catch (error) {
      status = 500
      body = { error: String(error) }
    }
    if (response.destroyed) return
    response.writeHead(status, { 'Content-Type': 'application/json' })
    response.end(JSON.stringify(body))
  })
  const listening = once(server, 'listening')
  server.listen(0, '127.0.0.1')
  await listening
  const origin = `http://127.0.0.1:${server.address().port}`
  return {
    async get(path, signal = AbortSignal.timeout(10_000)) {
      const response = await fetch(origin + path, { signal })
      return { status: response.status, body: await response.json() }
    },
    async close() {
      const closed = once(server, 'close')
      server.close()
      await closed
    },
  }
}

export async function runProviderScopeEvidence(api) {
  const {
    callback,
    createLifecycleRuntime,
    defineComponent,
    defineService,
    local,
    multicast,
    operation,
  } = api
  const Routes = defineService('provider-scope HTTP routes', { get: callback() })
  const Notes = defineService('provider-scope notes', {
    epoch: operation(),
    read: operation(),
    completed: multicast(),
  })
  const Logger = defineService('private provider-scope logger', { write: operation() })
  const CallerOnly = defineService('private HTTP caller marker', { read: operation() })
  const routerName = 'provider-scope router'
  const callerName = 'provider-scope HTTP caller'
  const ownerName = 'provider-scope logger owner'
  const databaseName = 'provider-scope SQLite'
  const providerLog = []
  const callerLog = []
  const opened = []
  const closed = []
  const loggerClosed = []
  const shutdownOrder = []
  const received = []
  const logs = new EventEmitter()
  const hold = { entered: Promise.withResolvers(), resume: Promise.withResolvers() }
  const cancel = {
    entered: Promise.withResolvers(),
    resume: Promise.withResolvers(),
    aborted: Promise.withResolvers(),
    finished: Promise.withResolvers(),
  }
  let escaped

  const Router = defineComponent({ name: routerName, exports: [Routes] }, (ctx) => {
    ctx.provide(Routes)
    ctx.use(Routes).get(health, () => healthy.body)
  })
  const Database = defineComponent(
    { name: databaseName, requires: [local(Logger)], exports: [Notes] },
    (ctx, epoch) => {
      const db = ctx.acquire({
        acquire() {
          const connection = new DatabaseSync(':memory:')
          try {
            connection.exec('CREATE TABLE notes (text TEXT NOT NULL)')
            connection.prepare('INSERT INTO notes VALUES (?)').run(`note from generation ${epoch}`)
            opened.push(epoch)
            return connection
          } catch (error) {
            connection.close()
            throw error
          }
        },
        release(connection) {
          connection.close()
          closed.push(epoch)
          shutdownOrder.push(['database', epoch])
        },
      })
      const select = db.prepare('SELECT text FROM notes')
      ctx.provide(Notes, {
        epoch: () => epoch,
        read: ctx.implement(async (scope, mode) => {
          assert.throws(() => scope.use(CallerOnly).read())
          const logger = scope.use(Logger)
          const self = scope.self(Notes)
          const before = self.epoch()
          const text = select.get().text
          logger.write([mode, 'start'])
          if (mode === 'hold') {
            escaped = { logger, self }
            hold.entered.resolve({ before, text })
            await hold.resume.promise
          }
          if (mode === 'cancel') {
            scope.signal.addEventListener('abort', () => cancel.aborted.resolve(), { once: true })
            cancel.entered.resolve({ before, text })
            await cancel.resume.promise
            assert.equal(scope.signal.aborted, true)
          } else {
            logger.write([mode, 'finish'])
          }
          let notification
          try {
            notification = await self.completed({ epoch: before, mode, text })
          } catch (error) {
            notification = { kind: 'blocked', name: error.name }
          }
          if (mode === 'cancel') {
            cancel.finished.resolve(notification)
            return { before, text, notification }
          }
          return { before, after: self.epoch(), text: select.get().text, notification }
        }),
      })
    },
  )
  let nextEpoch = 0
  const Owner = defineComponent(
    { name: ownerName, provides: [Logger], children: [Database] },
    (ctx) => {
      const epoch = ++nextEpoch
      const listener = ctx.acquire({
        acquire() {
          const log = (record) => providerLog.push([epoch, ...record])
          logs.on('record', log)
          return log
        },
        release(log) {
          assert.ok(logs.listeners('record').includes(log))
          logs.off('record', log)
          loggerClosed.push(epoch)
          shutdownOrder.push(['logger', epoch])
        },
      })
      ctx.provide(Logger, {
        write(record) {
          assert.ok(logs.listeners('record').includes(listener))
          listener(record)
        },
      })
      ctx.spawn(Database, epoch)
    },
  )
  const Caller = defineComponent(
    { name: callerName, requires: [Routes, Notes], provides: [Logger, CallerOnly] },
    (ctx) => {
      ctx.provide(Logger, { write: (mode) => callerLog.push(mode) })
      ctx.provide(CallerOnly, { read: () => 'HTTP caller only' })
      const register = ctx.use(Routes)
      for (const [path, mode] of [
        [notes, 'normal'],
        [`${notes}/hold`, 'hold'],
        [`${notes}/cancel`, 'cancel'],
      ]) {
        register.get(path, async (_, scope) => {
          assert.equal(scope.use(CallerOnly).read(), 'HTTP caller only')
          scope.use(Logger).write(mode)
          const bound = scope.use(Notes)
          const result = await bound.read(mode)
          if (mode === 'hold') {
            assert.equal(bound.epoch(), result.before)
            let retry
            try {
              retry = await bound.read('after close')
            } catch (error) {
              retry = { kind: 'blocked', name: error.name }
            }
            blocked(retry)
          }
          return result
        })
      }
    },
  )
  const Observer = defineComponent(
    { name: 'provider-scope note observer', requires: [Notes] },
    (ctx) => {
      ctx.use(Notes).completed((message, scope) => {
        assert.throws(() => scope.use(Logger).write('private'))
        received.push({ ...message, observed: scope.use(Notes).epoch() })
      })
    },
  )
  const runtime = createLifecycleRuntime({
    roots: [Router, Owner, Caller, Observer],
    traceLifecycle: true,
  })
  const trace = []
  const checkpoints = {}
  const handles = new Set()
  function mount(component) {
    const handle = runtime.install(component, undefined)
    handles.add(handle)
    return handle
  }
  async function dispose(handle) {
    await runtime.dispose(handle)
    handles.delete(handle)
  }
  function checkpoint(stage) {
    trace.push(...runtime.takeLifecycleTrace())
    const { instances, cleanupFailures } = runtime.inspect()
    assert.deepEqual(cleanupFailures, [])
    const observed = { after: trace.length, instances }
    checkpoints[stage] = observed
    return observed
  }
  function of(point, component) {
    const instance = point.instances.find((row) => row.component === component)
    assert.ok(instance, `Missing ${component}.`)
    return instance
  }
  function normal(epoch) {
    return {
      status: 200,
      body: {
        before: epoch,
        after: epoch,
        text: `note from generation ${epoch}`,
        notification: delivered,
      },
    }
  }
  function blocked(receipt) {
    assert.ok(
      receipt.kind === 'absent' ||
        (receipt.kind === 'blocked' && ['AbortError', 'TypeError'].includes(receipt.name)),
      JSON.stringify(receipt),
    )
  }

  const http = await listen((path, signal) => runtime.bind(Routes, { signal }).get(path, undefined))
  const abort = new AbortController()
  let heldRequest
  let cancellingRequest
  let restarting
  let disposing
  try {
    mount(Router)
    const owner = mount(Owner)
    mount(Caller)
    mount(Observer)
    await runtime.settle()
    assert.deepEqual(await http.get(notes), normal(1))
    const initial = checkpoint('initial')

    heldRequest = http.get(`${notes}/hold`)
    assert.deepEqual(await Promise.race([hold.entered.promise, heldRequest]), {
      before: 1,
      text: 'note from generation 1',
    })
    restarting = runtime.restart(owner)
    assert.deepEqual(await http.get(notes), absent)
    assert.deepEqual(await http.get(health), healthy)
    assert.deepEqual(opened, [1])
    assert.deepEqual(closed, [])
    assert.deepEqual(loggerClosed, [])
    const draining = checkpoint('draining')

    hold.resume.resolve()
    const returned = await heldRequest
    assert.equal(returned.status, 200)
    const { notification, ...body } = returned.body
    assert.deepEqual(body, { before: 1, after: 1, text: 'note from generation 1' })
    blocked(notification)
    await restarting
    assert.deepEqual(opened, [1, 2])
    assert.deepEqual(closed, [1])
    assert.deepEqual(loggerClosed, [1])
    assert.throws(() => escaped.logger.write(['escaped']))
    assert.throws(() => escaped.self.epoch())
    assert.deepEqual(await http.get(notes), normal(2))
    const replaced = checkpoint('replaced')

    cancellingRequest = assert.rejects(http.get(`${notes}/cancel`, abort.signal), {
      name: 'AbortError',
    })
    assert.deepEqual(await Promise.race([cancel.entered.promise, cancellingRequest]), {
      before: 2,
      text: 'note from generation 2',
    })
    abort.abort()
    await cancellingRequest
    await cancel.aborted.promise
    disposing = dispose(owner)
    assert.deepEqual(await http.get(notes), absent)
    assert.deepEqual(await http.get(health), healthy)
    assert.deepEqual(closed, [1])
    assert.deepEqual(loggerClosed, [1])
    checkpoint('cancelled')
    cancel.resume.resolve()
    blocked(await cancel.finished.promise)
    await disposing
    assert.deepEqual(closed, [1, 2])
    assert.deepEqual(loggerClosed, [1, 2])
    assert.deepEqual(shutdownOrder, [
      ['database', 1],
      ['logger', 1],
      ['database', 2],
      ['logger', 2],
    ])
    assert.equal(logs.listenerCount('record'), 0)
    assert.deepEqual(providerLog, [
      [1, 'normal', 'start'],
      [1, 'normal', 'finish'],
      [1, 'hold', 'start'],
      [1, 'hold', 'finish'],
      [2, 'normal', 'start'],
      [2, 'normal', 'finish'],
      [2, 'cancel', 'start'],
    ])
    assert.deepEqual(callerLog, ['normal', 'hold', 'normal', 'cancel'])
    assert.deepEqual(
      received,
      [1, 2].map((epoch) => ({
        epoch,
        mode: 'normal',
        text: `note from generation ${epoch}`,
        observed: epoch,
      })),
    )
    for (const handle of [...handles].reverse()) await dispose(handle)
    const retired = checkpoint('retired')
    assert.deepEqual(retired.instances, [])

    const firstDatabase = of(initial, databaseName)
    const nextDatabase = of(replaced, databaseName)
    const firstOwner = of(initial, ownerName)
    const nextOwner = of(replaced, ownerName)
    const providerCalls = trace.filter(({ kind }) => kind === 'provider-call')
    assert.equal(providerCalls.length, 4)
    for (const [index, call] of providerCalls.entries()) {
      const provider = index < 2 ? firstDatabase : nextDatabase
      const logger = index < 2 ? firstOwner : nextOwner
      assert.equal(call.generation, provider.generation)
      assert.ok(call.pins.includes(provider.generation))
      assert.ok(call.pins.includes(logger.generation))
      const parent = trace.find((event) => event.kind === 'call' && event.call === call.parent)
      assert.ok(parent)
      assert.ok(!call.pins.includes(parent.owner))
      const ack = trace.findIndex((event) => event.kind === 'ack' && event.call === call.call)
      const parentAck = trace.findIndex((event) => event.kind === 'ack' && event.call === call.parent)
      assert.ok(trace.indexOf(call) < ack && ack < parentAck)
    }
    const held = providerCalls[1]
    const heldAck = trace.findIndex((event) => event.kind === 'ack' && event.call === held.call)
    const oldFinish = trace.findIndex(
      (event) => event.kind === 'finish' && event.generation === firstDatabase.generation,
    )
    assert.ok(trace.indexOf(held) < draining.after && draining.after <= heldAck && heldAck < oldFinish)
    return { trace, checkpoints, providerCalls, held, received }
  } finally {
    abort.abort()
    hold.resume.resolve()
    cancel.resume.resolve()
    try {
      await Promise.allSettled([heldRequest, cancellingRequest, restarting, disposing])
      for (const handle of [...handles].reverse()) await dispose(handle)
    } finally {
      await http.close()
    }
  }
}

export function verifyProviderScopeProbes(replay, { trace, providerCalls }) {
  const [call] = providerCalls
  const ack = trace.find((event) => event.kind === 'ack' && event.call === call.call)
  const parent = trace.find((event) => event.kind === 'call' && event.call === call.parent)
  assert.ok(ack && parent)
  const before = new Map([
    [
      call,
      [
        ['substitute the HTTP caller for its captured provider', { ...call, generation: parent.owner }],
        ['omit the provider’s required private logger pin', { ...call, pins: [call.generation] }],
        [
          'include an unrelated caller pin in the provider view',
          { ...call, pins: [...call.pins, parent.owner] },
        ],
      ],
    ],
    [
      ack,
      [
        ['open a second provider call with the same origin work', { ...call, call: trace.length }],
        [
          'finish the parent operation before the provider call acknowledges',
          {
            kind: 'invocation',
            call: call.parent,
            action: { kind: 'operation-finish', ticket: call.work },
          },
        ],
      ],
    ],
  ])
  const commands = trace.flatMap((event) => [
    ...(before.get(event) ?? []).map(([probe, altered]) => ({
      wire: wireDirectLifecycle(altered),
      probe,
    })),
    { wire: wireDirectLifecycle(event) },
  ])
  commands.push({ wire: 'joint-complete' })
  const responses = replay(commands.map(({ wire }) => wire).join('\n') + '\n')
    .trim()
    .split('\n')
    .map(JSON.parse)
  assert.equal(responses.length, commands.length)
  for (const [index, { wire, probe }] of commands.entries()) {
    assert.equal(responses[index].accepted, probe === undefined, probe ?? wire)
  }
  console.log(
    'Rocq provider scope: 5 forged calls and work receipts refused with the original trace retained.',
  )
}
