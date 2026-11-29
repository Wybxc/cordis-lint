import assert from 'node:assert/strict'
import { once } from 'node:events'
import { createServer } from 'node:http'
import { createRequire } from 'node:module'
import { DatabaseSync } from 'node:sqlite'
import { pathToFileURL } from 'node:url'

const value = (value) => ({ kind: 'value', value })
const response = (status, body) => ({ status, body })
const route = '/workspace/notes'
const noAuth = response(401, { error: 'sign-in required' })
const failed = response(500, { error: 'pipeline failed' })
const conflict = response(409, { error: 'middleware conflict' })
const order = {
  auth: { key: '😀', priority: 100 },
  audit: { key: '😀', priority: 50 },
  metadata: { key: '\uE000', priority: 50 },
  endpoint: { key: 'endpoint', priority: 0 },
}
const entry = (name, handler) => ({ ...order[name], handler })

async function openHttp(dispatch) {
  const server = createServer(async (request, reply) => {
    const controller = new AbortController()
    reply.once('close', () => {
      if (!reply.writableEnded) controller.abort(new Error('client disconnected'))
    })
    const url = new URL(request.url, 'http://localhost')
    const input = {
      flow: url.searchParams.get('flow') ?? 'normal',
      user: request.headers.authorization === 'Bearer owner' ? 'owner' : null,
    }
    let result
    try {
      const found = await dispatch(url.pathname, input, controller.signal)
      result =
        found.kind === 'value'
          ? found.value
          : found.kind === 'conflict'
            ? conflict
            : response(404, { error: 'route unavailable' })
    } catch {
      result = failed
    }
    if (reply.destroyed) return
    reply.writeHead(result.status, { 'Content-Type': 'application/json' })
    reply.end(JSON.stringify(result.body))
  })
  const listening = once(server, 'listening')
  server.listen(0, '127.0.0.1')
  await listening
  const base = 'http://127.0.0.1:' + server.address().port
  return {
    async get(flow = 'normal', { signal, authenticated = true } = {}) {
      const headers = authenticated ? { authorization: 'Bearer owner' } : {}
      const reply = await fetch(base + route + '?flow=' + flow, { signal, headers })
      return response(reply.status, await reply.json())
    },
    async close() {
      const closed = once(server, 'close')
      server.close()
      server.closeAllConnections()
      await closed
    },
  }
}

function defineWorld() {
  const events = []
  const auditRows = []
  const auditErrors = []
  const auditClosed = []
  const authHeld = Promise.withResolvers()
  const authContinue = Promise.withResolvers()
  const endpointHeld = Promise.withResolvers()
  const endpointCancelled = Promise.withResolvers()
  const tailHeld = Promise.withResolvers()
  const tailContinue = Promise.withResolvers()
  const cancellationUnwound = Promise.withResolvers()
  const Boom = new Error('downstream query failed')
  const trace = (request, event) => events.push([request.flow, event])
  return {
    events,
    auditRows,
    auditErrors,
    auditClosed,
    authHeld,
    authContinue,
    endpointHeld,
    endpointCancelled,
    cancellationUnwound,
    tailHeld,
    tailContinue,
    layers: {
      auth(_own, add) {
        add(
          entry('auth', async (request, next) => {
            trace(request, 'auth:enter')
            if (!request.user) return noAuth
            if (request.flow === 'retire') {
              authHeld.resolve()
              await authContinue.promise
            }
            try {
              const result = await next()
              if (request.flow === 'forward') {
                await assert.rejects(async () => next(), /continuation/i)
              }
              trace(request, 'auth:leave')
              return result
            } catch (error) {
              trace(request, error === Boom ? 'auth:downstream-error' : 'auth:error')
              if (request.flow === 'cancel') cancellationUnwound.resolve()
              throw error
            }
          }),
        )
      },
      audit(own, add) {
        const db = own(
          () => {
            const db = new DatabaseSync(':memory:')
            db.exec('CREATE TABLE audit (flow TEXT NOT NULL)')
            return db
          },
          (db) => {
            auditRows.push(
              ...db
                .prepare('SELECT flow FROM audit ORDER BY rowid')
                .all()
                .map((x) => x.flow),
            )
            auditClosed.push(db)
            db.close()
          },
        )
        add(
          entry('audit', async (request, next) => {
            trace(request, 'audit:enter')
            function query(run) {
              try {
                return run()
              } catch (error) {
                auditErrors.push([request.flow, error.code])
                throw error
              }
            }
            query(() => db.prepare('INSERT INTO audit VALUES (?)').run(request.flow))
            try {
              const result = await next()
              query(() => db.prepare('SELECT COUNT(*) FROM audit').get())
              return result
            } finally {
              trace(request, 'audit:leave')
            }
          }),
        )
      },
      auditDuplicate(_own, add) {
        add(
          entry('audit', async (request, next) => {
            trace(request, 'duplicate:enter')
            return next()
          }),
        )
      },
      metadata(_own, add) {
        add(
          entry('metadata', async (request, next) => {
            trace(request, 'metadata:enter')
            const result = await next({ ...request, workspace: 'planning' })
            trace(request, 'metadata:leave')
            return result
          }),
        )
      },
      endpoint(_own, add) {
        add(
          entry('endpoint', async (request, _next, scope) => {
            trace(request, 'endpoint:enter')
            if (request.flow === 'throw') throw Boom
            if (request.flow === 'retire-after-next') {
              tailHeld.resolve()
              await tailContinue.promise
            }
            if (request.flow === 'cancel') {
              endpointHeld.resolve()
              try {
                await new Promise((_, reject) => {
                  const abort = () => {
                    endpointCancelled.resolve(scope.signal.reason)
                    reject(scope.signal.reason)
                  }
                  if (scope.signal.aborted) abort()
                  else scope.signal.addEventListener('abort', abort, { once: true })
                })
              } finally {
                trace(request, 'endpoint:cancelled')
              }
            }
            return response(200, {
              notes: ['quarterly roadmap'],
              user: request.user,
              workspace: request.workspace,
            })
          }),
        )
      },
    },
  }
}

async function makeNative(layers) {
  const fromExample = createRequire(
    new URL('../../examples/existing-cordis/package.json', import.meta.url),
  )
  const { Context } = await import(pathToFileURL(fromExample.resolve('cordis')).href)
  const ctx = new Context()
  const rows = new Set()
  const serviceName = 'workspaceHttp'
  const provided = ctx.use((ctx) =>
    ctx.provide(serviceName, {
      add(row) {
        rows.add(row)
        return () => rows.delete(row)
      },
    }),
  )
  await provided
  return {
    async add(name) {
      const plugin = ctx.use({
        inject: [serviceName],
        apply(ctx) {
          const http = ctx.get(serviceName)
          layers[name](
            (acquire, release) => {
              let resource
              ctx.effect(() => {
                resource = acquire()
                return () => release(resource)
              })
              return resource
            },
            (row) => ctx.effect(() => http.add(row)),
          )
        },
      })
      await plugin
      return plugin
    },
    async remove(handle) {
      await handle.dispose()
    },
    async dispatch(path, request, signal) {
      if (path !== route || !rows.size) return { kind: 'absent' }
      // Contract-shaped baseline. Order, ambiguity, and registration ownership
      // are explicitly implemented. There is no invocation drain/pin counter.
      const pipeline = [...rows].sort(
        (a, b) => b.priority - a.priority || (a.key < b.key ? -1 : Number(a.key > b.key)),
      )
      if (
        pipeline.some(
          (a, index) =>
            index > 0 &&
            a.priority === pipeline[index - 1].priority &&
            a.key === pipeline[index - 1].key,
        )
      )
        return { kind: 'conflict' }
      async function run(index, input) {
        signal.throwIfAborted()
        const row = pipeline[index]
        if (!row) throw new Error('terminal handler absent')
        let advanced = false
        let open = true
        const next = async (forwarded = input) => {
          if (!open || advanced) throw new Error('continuation is closed')
          advanced = true
          return run(index + 1, forwarded)
        }
        try {
          return await row.handler(input, next, { signal })
        } finally {
          open = false
        }
      }
      return value(await run(0, request))
    },
    async close() {
      assert.equal(rows.size, 0)
      await provided.dispose()
    },
  }
}

function makeManaged(api, layers) {
  const { orderedContinuations, createLifecycleRuntime, defineComponent, defineService, executable } =
    api
  const HTTP = defineService('workspace HTTP', {
    request: executable(orderedContinuations()),
  })
  const Router = defineComponent({ name: 'workspace HTTP', exports: [HTTP] }, (ctx) => {
    ctx.provide(HTTP)
  })
  const components = Object.fromEntries(
    Object.entries(layers).map(([name, activate]) => [
      name,
      defineComponent({ name: 'workspace ' + name, requires: [HTTP] }, (ctx) => {
        activate(
          (acquire, release) => ctx.acquire({ acquire, release }),
          ({ key, priority, handler }) => {
            ctx.use(HTTP).request(route, { key, priority }, async (request, next, scope) => {
              const forward = async (...args) => {
                const result = await next(...args)
                if (result.kind !== 'value') throw new Error('terminal handler absent')
                return result.value
              }
              return value(await handler(request, forward, scope))
            })
          },
        )
      }),
    ]),
  )
  const runtime = createLifecycleRuntime({
    roots: [Router, ...Object.values(components)],
    traceLifecycle: true,
  })
  const provider = runtime.install(Router, undefined)
  return {
    async add(name) {
      const handle = runtime.install(components[name], undefined)
      await runtime.settle()
      return handle
    },
    remove: (handle) => runtime.dispose(handle),
    dispatch: (path, req, signal) => runtime.bind(HTTP, { signal }).request(path, req),
    takeTrace: () => runtime.takeLifecycleTrace(),
    async close() {
      await runtime.dispose(provider)
      assert.deepEqual(runtime.inspect().cleanupFailures, [])
    },
  }
}

function steps(world, flow) {
  return world.events.filter(([caseName]) => caseName === flow).map(([, event]) => event)
}
const normal = [
  'auth:enter',
  'audit:enter',
  'metadata:enter',
  'endpoint:enter',
  'metadata:leave',
  'audit:leave',
  'auth:leave',
]
const successful = response(200, {
  notes: ['quarterly roadmap'],
  user: 'owner',
  workspace: 'planning',
})

async function waitForEntry(entry, request) {
  assert.equal(
    await Promise.race([
      entry.then(() => true),
      request.then(
        () => false,
        () => false,
      ),
    ]),
    true,
    'HTTP request settled before the expected middleware became pending.',
  )
}

async function runMiddleware(open, survivesRetirement) {
  const world = defineWorld()
  const runtime = await open(world.layers)
  const installed = new Map()
  async function add(name) {
    installed.set(name, await runtime.add(name))
  }
  async function remove(name) {
    const handle = installed.get(name)
    installed.delete(name)
    return runtime.remove(handle)
  }
  let http
  let old
  let aborting
  let retiring
  let afterNext
  let retiringAfterNext
  const trace = []
  const checkpoints = {}
  function mark(label) {
    trace.push(...(runtime.takeTrace?.() ?? []))
    checkpoints[label] = trace.length
  }
  const client = new AbortController()
  try {
    http = await openHttp(runtime.dispatch)
    for (const layer of ['endpoint', 'metadata', 'audit', 'auth']) await add(layer)
    mark('reverseStart')
    assert.deepEqual(await http.get('reverse'), successful)
    assert.deepEqual(steps(world, 'reverse'), normal)

    // Reinstall in the opposite order, get the exact same trace. This also checks
    // that UTF-16 orders 😀 before U+E000 at priority 50. The auth layer can
    // reuse 😀 at a different priority.
    for (const layer of ['endpoint', 'metadata', 'audit', 'auth']) await remove(layer)
    for (const layer of ['auth', 'audit', 'metadata', 'endpoint']) await add(layer)
    mark('forwardStart')
    assert.deepEqual(await http.get('forward'), successful)
    assert.deepEqual(steps(world, 'forward'), normal)

    mark('shortStart')
    assert.deepEqual(await http.get('short', { authenticated: false }), noAuth)
    assert.deepEqual(steps(world, 'short'), ['auth:enter'])
    mark('failureStart')
    assert.deepEqual(await http.get('throw'), failed)
    assert.deepEqual(steps(world, 'throw'), [
      'auth:enter',
      'audit:enter',
      'metadata:enter',
      'endpoint:enter',
      'audit:leave',
      'auth:downstream-error',
    ])
    await add('auditDuplicate')
    mark('conflictStart')
    assert.deepEqual(await http.get('conflict'), conflict)
    assert.deepEqual(steps(world, 'conflict'), [])
    await remove('auditDuplicate')
    assert.deepEqual(await http.get('conflict-withdrawn'), successful)
    assert.deepEqual(steps(world, 'conflict-withdrawn'), normal)

    mark('cancellationStart')
    aborting = http.get('cancel', { signal: client.signal })
    const abortingResult = assert.rejects(aborting, { name: 'AbortError' })
    await waitForEntry(world.endpointHeld.promise, aborting)
    client.abort()
    await abortingResult
    assert.match((await world.endpointCancelled.promise).message, /client disconnected/)
    await world.cancellationUnwound.promise
    assert.deepEqual(steps(world, 'cancel'), [
      'auth:enter',
      'audit:enter',
      'metadata:enter',
      'endpoint:enter',
      'endpoint:cancelled',
      'audit:leave',
      'auth:error',
    ])

    mark('beforeNextStart')
    old = http.get('retire')
    await waitForEntry(world.authHeld.promise, old)
    retiring = remove('audit')
    mark('beforeNextRetired')
    assert.deepEqual(await http.get('fresh-while-draining'), successful)
    assert.deepEqual(steps(world, 'fresh-while-draining'), [
      'auth:enter',
      'metadata:enter',
      'endpoint:enter',
      'metadata:leave',
      'auth:leave',
    ])
    assert.equal(world.auditClosed.length, survivesRetirement ? 1 : 2)
    mark('beforeNextResume')
    world.authContinue.resolve()
    assert.deepEqual(await old, survivesRetirement ? successful : failed)
    assert.deepEqual(
      steps(world, 'retire'),
      survivesRetirement ? normal : ['auth:enter', 'audit:enter', 'auth:error'],
    )
    await retiring
    assert.equal(world.auditClosed.length, 2)
    assert.deepEqual(world.auditRows, [
      'reverse',
      'forward',
      'throw',
      'conflict-withdrawn',
      'cancel',
      ...(survivesRetirement ? ['retire'] : []),
    ])

    // Distinct race: this time both middleware layers have invoked next and the
    // handler is pending when audit retires. Audit reads SQLite after next.
    await add('audit')
    mark('pendingNextStart')
    afterNext = http.get('retire-after-next')
    await waitForEntry(world.tailHeld.promise, afterNext)
    retiringAfterNext = remove('audit')
    mark('pendingNextRetired')
    assert.deepEqual(await http.get('fresh-after-next'), successful)
    assert.deepEqual(steps(world, 'fresh-after-next'), [
      'auth:enter',
      'metadata:enter',
      'endpoint:enter',
      'metadata:leave',
      'auth:leave',
    ])
    assert.equal(world.auditClosed.length, survivesRetirement ? 2 : 3)
    mark('pendingNextResume')
    world.tailContinue.resolve()
    assert.deepEqual(await afterNext, survivesRetirement ? successful : failed)
    assert.deepEqual(
      steps(world, 'retire-after-next'),
      survivesRetirement ? normal : [...normal.slice(0, -1), 'auth:error'],
    )
    await retiringAfterNext
    assert.equal(world.auditClosed.length, 3)
    assert.equal(world.auditRows.at(-1), 'retire-after-next')
    assert.deepEqual(
      world.auditErrors,
      survivesRetirement
        ? []
        : [
            ['retire', 'ERR_INVALID_STATE'],
            ['retire-after-next', 'ERR_INVALID_STATE'],
          ],
    )
  } finally {
    client.abort()
    world.authContinue.resolve()
    world.tailContinue.resolve()
    try {
      await Promise.allSettled([old, aborting, retiring, afterNext, retiringAfterNext])
      for (const layer of installed.keys()) await remove(layer)
      await runtime.close()
    } finally {
      await http?.close()
    }
  }
  mark('complete')
  return { trace, checkpoints, auditRows: world.auditRows }
}

export function runNativeOrderedContinuationEvidence() {
  return runMiddleware(makeNative, false)
}

function orderedProbes(trace, checkpoints) {
  function at(description, predicate, start = 0, end = trace.length) {
    const index = trace.findIndex((event, index) => index >= start && index < end && predicate(event))
    assert.ok(index >= 0, 'Missing ' + description)
    return { index, event: trace[index] }
  }

  function request(label) {
    const { event } = at(label + ' route', ({ kind }) => kind === 'route', checkpoints[label])
    assert.equal(event.mode, 'ordered')
    return (kind, detail = () => true) =>
      at(
        label + ' ' + kind,
        (entry) => entry.kind === kind && entry.request === event.request && detail(entry),
      )
  }

  const reverse = request('reverseStart')
  const ordered = reverse('select', ({ result }) => result === 'value')
  const registrations = ordered.event.registrations
  assert.equal(registrations.length, 4)
  const own = (token) =>
    at('owned registration', (event) => event.kind === 'own' && event.token === token).event
  assert.deepEqual(
    registrations.map((token) => [own(token).orderKey, own(token).priority]),
    [
      ['😀', 100],
      ['😀', 50],
      ['\uE000', 50],
      ['endpoint', 0],
    ],
  )
  const admitted = trace.filter(
    (event) => event.kind === 'call' && event.request === ordered.event.request,
  )
  assert.deepEqual(
    admitted.map(({ registration }) => registration),
    registrations,
  )
  const routeEnd = reverse('route-end')
  assert.ok(admitted.every((event) => trace.indexOf(event) < routeEnd.index))
  const forward = request('forwardStart')
  const original = forward('ordered-next', ({ index }) => index === 0)
  const repeated = forward('ordered-next-refused', ({ index }) => index === 0)
  assert.deepEqual(repeated.event, { ...original.event, kind: 'ordered-next-refused' })
  at(
    'completed first use before the refused attempt',
    ({ kind, call, action }) =>
      kind === 'invocation' &&
      call === original.event.call &&
      action.kind === 'operation-finish' &&
      action.ticket === original.event.work,
    original.index + 1,
    repeated.index,
  )
  const beforeNext = request('beforeNextStart')
  const firstAdvance = beforeNext('ordered-next', ({ index }) => index === 0)
  const firstAudit = beforeNext('ordered-enter', ({ index }) => index === 1)
  const earlyClose = at(
    'audit retirement before next',
    ({ kind }) => kind === 'close',
    checkpoints.beforeNextStart,
    checkpoints.beforeNextResume,
  )
  assert.ok(earlyClose.index < firstAdvance.index && firstAdvance.index < firstAudit.index)
  const successorAck = at(
    'successor acknowledgement',
    ({ kind, call }) => kind === 'ack' && call === firstAudit.event.call,
  )
  at(
    'successor scope closed before its acknowledgement',
    ({ kind, call, action }) =>
      kind === 'invocation' && call === firstAudit.event.call && action.kind === 'scope-closed',
    firstAudit.index,
    successorAck.index,
  )
  const nextFinish = at(
    'parent next work finish',
    ({ kind, call, action }) =>
      kind === 'invocation' &&
      call === firstAdvance.event.call &&
      action.kind === 'operation-finish' &&
      action.ticket === firstAdvance.event.work,
    successorAck.index + 1,
  )
  const concurrentNext = at(
    'fresh request next while the old request holds the audit',
    ({ kind, index, request }) =>
      kind === 'ordered-next' && index === 0 && request !== firstAdvance.event.request,
    checkpoints.beforeNextRetired,
    checkpoints.beforeNextResume,
  )

  const pendingNext = request('pendingNextStart')
  const pendingAudit = pendingNext('ordered-enter', ({ index }) => index === 1)
  const pendingClose = at(
    'audit retirement with a pending next',
    ({ kind }) => kind === 'close',
    checkpoints.pendingNextStart,
    checkpoints.pendingNextResume,
  )
  assert.ok(pendingAudit.index < pendingClose.index)

  function cleanup(close, entry) {
    const call = at(
      'audit frame admission',
      ({ kind, call }) => kind === 'call' && call === entry.event.call,
    )
    assert.equal(call.event.owner, close.event.generation)
    assert.ok(call.index < close.index)
    assert.ok(call.event.pins.includes(close.event.generation))
    const ack = at(
      'audit acknowledgement',
      ({ kind, call }) => kind === 'ack' && call === entry.event.call,
    )
    const clean = at(
      'audit cleanup after next',
      ({ kind, generation }) => kind === 'clean' && generation === close.event.generation,
      ack.index + 1,
    )
    return clean.event
  }

  const short = request('shortStart')
  const shortDiscard = short('ordered-discard', ({ index }) => index === 1)
  const shortFrames = trace.filter(({ request }) => request === shortDiscard.event.request)
  assert.deepEqual(
    shortFrames.filter(({ kind }) => kind === 'ordered-enter').map(({ index }) => index),
    [0],
  )
  assert.deepEqual(
    shortFrames
      .filter(({ kind }) => kind === 'ordered-discard')
      .map(({ index }) => index)
      .sort(),
    [1, 2, 3],
  )
  request('conflictStart')(
    'select',
    ({ result, registrations }) => result === 'conflict' && registrations.length === 0,
  )

  return [
    {
      index: ordered.index,
      event: {
        ...ordered.event,
        registrations: [registrations[0], registrations[2], registrations[1], registrations[3]],
      },
      reason: 'sort the equal-priority keys by Unicode scalar value instead of UTF-16',
    },
    {
      index: firstAdvance.index,
      event: firstAudit.event,
      reason: 'enter the reserved second frame before the first frame calls next',
    },
    {
      index: firstAdvance.index + 1,
      event: firstAdvance.event,
      reason: 'consume the same next permission twice',
    },
    {
      index: original.index,
      event: repeated.event,
      reason: 'claim a refused repeat before the continuation was used',
    },
    {
      index: repeated.index,
      event: { ...repeated.event, work: repeated.event.work + 1 },
      reason: 'report a refused repeat for a different work ticket',
    },
    {
      index: repeated.index,
      event: { ...repeated.event, call: repeated.event.call + 1 },
      reason: 'report a refused repeat for a different call on the chain',
    },
    {
      index: successorAck.index,
      event: nextFinish.event,
      reason: 'finish the parent next work before the successor acknowledges',
    },
    {
      index: concurrentNext.index,
      event: { ...concurrentNext.event, request: firstAdvance.event.request },
      reason: 'use the new request’s tracked next work to advance the old request',
    },
    {
      index: shortDiscard.index,
      event: { ...shortDiscard.event, kind: 'ordered-enter' },
      reason: 'enter a reserved frame after the preceding frame short-circuits',
    },
    {
      index: checkpoints.beforeNextResume,
      event: cleanup(earlyClose, firstAudit),
      reason: 'start SQLite cleanup while an old continuation still reserves its unentered audit frame',
    },
    {
      index: checkpoints.pendingNextResume,
      event: cleanup(pendingClose, pendingAudit),
      reason: 'start SQLite cleanup while the already entered audit frame is awaiting next',
    },
  ]
}

export async function runOrderedContinuationEvidence(api) {
  const evidence = await runMiddleware((layers) => makeManaged(api, layers), true)
  return { ...evidence, probes: orderedProbes(evidence.trace, evidence.checkpoints) }
}
