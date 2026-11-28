import assert from 'node:assert/strict'
import { once } from 'node:events'
import { mkdtemp, open, rm } from 'node:fs/promises'
import { createServer } from 'node:http'
import { tmpdir } from 'node:os'
import { join } from 'node:path'
import { DatabaseSync } from 'node:sqlite'
import { wireDirectLifecycle } from './direct-lifecycle.mjs'

const absent = { status: 404, body: { error: 'absent' } }
const healthy = { status: 200, body: { status: 'ok' } }

async function listen(get) {
  const server = createServer(async (request, response) => {
    const lifetime = new AbortController()
    request.once('aborted', () => lifetime.abort())
    response.once('close', () => {
      if (!response.writableEnded) lifetime.abort()
    })
    let status
    let body
    try {
      const { pathname } = new URL(request.url, 'http://localhost')
      const result = await get(pathname, lifetime.signal)
      status = result.kind === 'value' ? 200 : result.kind === 'conflict' ? 409 : 404
      body = result.kind === 'value' ? result.value : { error: result.kind }
    } catch {
      status = 500
      body = { error: 'export failed' }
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

const gate = () => Promise.withResolvers()
const expected = (epoch) => ({ epoch, text: `SQLite note ${epoch}` })

export async function runLocalScopeEvidence(api) {
  const { callback, createLifecycleRuntime, defineComponent, defineService, operation } = api
  const Routes = defineService('structured export routes', { get: callback() })
  const Notes = defineService('structured export SQLite', { read: operation() })
  const Request = defineService('request lease', { assertOpen: operation() })
  const ExportFile = defineService('temporary export file', { write: operation(), read: operation() })
  const directory = await mkdtemp(join(tmpdir(), 'cordis-child-export-'))
  const lifetime = []
  const closedDatabases = []
  const requests = new Set()
  const files = new Map()
  const detached = {
    beforeFork: gate(),
    fork: gate(),
    acquired: gate(),
    parentReturned: gate(),
    body: gate(),
    releasing: gate(),
    release: gate(),
  }
  const cancelled = {
    acquireStarted: gate(),
    acquire: gate(),
    parentSignal: gate(),
    childSignal: gate(),
    releasing: gate(),
    release: gate(),
  }
  const bodyFailure = { acquired: gate(), parentReturned: gate(), finish: gate() }
  const held = {}
  let epoch = 0
  let cancelledFacadeExposed = false
  const Router = defineComponent({ name: 'export router', exports: [Routes] }, (ctx) => {
    ctx.provide(Routes)
    ctx.use(Routes).get('/healthz', () => healthy.body)
  })
  const Store = defineComponent({ name: 'export SQLite provider', exports: [Notes] }, (ctx) => {
    const generation = ++epoch
    const selected = ctx.acquire({
      acquire() {
        const db = new DatabaseSync(':memory:')
        try {
          db.exec('CREATE TABLE notes (text TEXT NOT NULL)')
          db.prepare('INSERT INTO notes VALUES (?)').run(expected(generation).text)
          return db
        } catch (error) {
          db.close()
          throw error
        }
      },
      release(db) {
        db.close()
        closedDatabases.push(generation)
        lifetime.push(`db:${generation}`)
      },
    })
    const read = selected.prepare('SELECT text FROM notes')
    ctx.provide(Notes, { read: () => ({ epoch: generation, text: read.get().text }) })
  })
  const Exporter = defineComponent(
    { name: 'notes exporter', requires: [Routes, Notes], resources: [Request, ExportFile] },
    (ctx) => {
      const routes = ctx.use(Routes)
      for (const mode of ['await', 'detach', 'error', 'release-error', 'cancel', 'fresh']) {
        routes.get(`/export/${mode}`, async (_, scope) => {
          const lease = await scope.acquire(Request, {
            acquire() {
              const state = { mode, open: true, assertOpen: () => assert.ok(state.open) }
              requests.add(state)
              return state
            },
            release(state) {
              assert.ok(requests.delete(state))
              assert.equal(state.open, true)
              state.open = false
              lifetime.push(`parent:${mode}`)
            },
          })
          const database = scope.use(Notes)
          if (mode === 'detach') {
            held.parent = lease
            detached.beforeFork.resolve(database.read())
            await detached.fork.promise
          }
          if (mode === 'cancel') {
            scope.signal.addEventListener('abort', () => cancelled.parentSignal.resolve(), {
              once: true,
            })
          }
          const childWork = scope.withScope(async (child) => {
            if (mode === 'cancel') {
              held.cancelledChild = child
              child.signal.addEventListener('abort', () => cancelled.childSignal.resolve(), {
                once: true,
              })
            }
            const path = join(directory, `${mode}.json`)
            const file = await child.acquire(ExportFile, {
              async acquire() {
                if (mode === 'cancel') {
                  cancelled.acquireStarted.resolve()
                  await cancelled.acquire.promise
                }
                const resource = await open(path, 'wx+')
                files.set(mode, resource)
                return {
                  handle: resource,
                  write: (text) => resource.writeFile(text),
                  async read(size) {
                    const bytes = Buffer.alloc(size)
                    const { bytesRead } = await resource.read(bytes, 0, size, 0)
                    return bytes.subarray(0, bytesRead).toString()
                  },
                }
              },
              async release({ handle }) {
                if (mode === 'detach') {
                  detached.releasing.resolve(handle)
                  await detached.release.promise
                }
                if (mode === 'cancel') {
                  cancelled.releasing.resolve(handle)
                  await cancelled.release.promise
                }
                await handle.close()
                await rm(path)
                lifetime.push(`file:${mode}`)
                if (mode === 'release-error') throw new Error('export release reported a failure')
              },
            })
            if (mode === 'cancel') {
              cancelledFacadeExposed = true
              assert.fail('A late acquisition must never expose a facade.')
            }
            const notes = child.use(Notes)
            const row = notes.read()
            const text = JSON.stringify(row)
            await file.write(text)
            if (mode === 'detach') {
              held.child = file
              detached.acquired.resolve(row)
              await detached.body.promise
              assert.deepEqual(notes.read(), row)
            }
            if (mode === 'error') {
              bodyFailure.acquired.resolve()
              await bodyFailure.finish.promise
            }
            if (mode === 'await') held.awaited = file
            return JSON.parse(await file.read(Buffer.byteLength(text)))
          })
          if (mode === 'detach') {
            void childWork.catch(() => {})
            const response = await detached.acquired.promise
            detached.parentReturned.resolve()
            return response
          }
          if (mode === 'error') {
            void childWork.catch(() => {})
            await bodyFailure.acquired.promise
            bodyFailure.parentReturned.resolve()
            throw new Error('fixed parent failure after fork')
          }
          const response = await childWork
          lease.assertOpen()
          if (mode === 'await') assert.throws(() => held.awaited.read(1))
          return response
        })
      }
    },
  )
  const runtime = createLifecycleRuntime({ roots: [Router, Store, Exporter], traceLifecycle: true })
  const trace = []
  const checkpoints = {}
  function point(name) {
    trace.push(...runtime.takeLifecycleTrace())
    const snapshot = runtime.inspect()
    assert.deepEqual(snapshot.cleanupFailures, [])
    checkpoints[name] = { after: trace.length, instances: snapshot.instances }
  }

  const live = []
  function mount(component) {
    const handle = runtime.install(component, undefined)
    live.push(handle)
    return handle
  }
  const http = await listen((path, signal) => runtime.bind(Routes, { signal }).get(path, undefined))
  const abort = new AbortController()
  const work = []
  function track(promise) {
    work.push(promise)
    return promise
  }

  try {
    mount(Router)
    const provider = mount(Store)
    mount(Exporter)
    await runtime.settle()
    assert.deepEqual(await http.get('/export/await'), { status: 200, body: expected(1) })
    assert.deepEqual(lifetime, ['file:await', 'parent:await'])
    assert.equal(files.get('await').fd, -1)
    point('awaited')

    let exportReturned = false
    const exportRequest = track(
      http.get('/export/detach').finally(() => {
        exportReturned = true
      }),
    )
    assert.deepEqual(await Promise.race([detached.beforeFork.promise, exportRequest]), expected(1))
    const restarting = track(runtime.restart(provider))
    assert.deepEqual(await http.get('/export/await'), absent)
    assert.deepEqual(await http.get('/healthz'), healthy)
    assert.deepEqual(closedDatabases, [])
    point('closingBeforeFork')
    detached.fork.resolve()
    assert.deepEqual(await Promise.race([detached.acquired.promise, exportRequest]), expected(1))
    await detached.parentReturned.promise
    assert.deepEqual(await http.get('/healthz'), healthy)
    assert.throws(() => held.parent.assertOpen())
    assert.ok(files.get('detach').fd >= 0)
    assert.ok([...requests].some(({ mode }) => mode === 'detach'))
    point('detachedBodyReturned')

    detached.body.resolve()
    const oldFile = await Promise.race([detached.releasing.promise, exportRequest])
    assert.equal(oldFile, files.get('detach'))
    assert.deepEqual(await http.get('/healthz'), healthy)
    assert.equal(exportReturned, false)
    assert.ok(oldFile.fd >= 0)
    assert.deepEqual(closedDatabases, [])
    assert.ok([...requests].some(({ mode }) => mode === 'detach'))
    point('detachedReleasing')
    detached.release.resolve()
    assert.deepEqual(await exportRequest, { status: 200, body: expected(1) })
    await restarting
    assert.throws(() => held.child.read(1))
    assert.equal(oldFile.fd, -1)
    assert.deepEqual(lifetime.slice(-3), ['file:detach', 'parent:detach', 'db:1'])
    assert.deepEqual(await http.get('/export/fresh'), { status: 200, body: expected(2) })
    point('reloaded')

    let failedResponseReturned = false
    const failing = track(
      http.get('/export/error').finally(() => {
        failedResponseReturned = true
      }),
    )
    await Promise.race([bodyFailure.parentReturned.promise, failing])
    assert.deepEqual(await http.get('/healthz'), healthy)
    assert.equal(failedResponseReturned, false)
    assert.ok(files.get('error').fd >= 0)
    assert.ok([...requests].some(({ mode }) => mode === 'error'))
    point('parentFailed')
    bodyFailure.finish.resolve()
    assert.deepEqual(await failing, { status: 500, body: { error: 'export failed' } })
    assert.deepEqual(lifetime.slice(-2), ['file:error', 'parent:error'])
    assert.deepEqual(await http.get('/export/release-error'), {
      status: 500,
      body: { error: 'export failed' },
    })
    assert.equal(files.get('release-error').fd, -1)
    assert.deepEqual(lifetime.slice(-2), ['file:release-error', 'parent:release-error'])
    point('childReleaseFailed')

    const disconnected = track(
      assert.rejects(http.get('/export/cancel', abort.signal), { name: 'AbortError' }),
    )
    await Promise.race([cancelled.acquireStarted.promise, disconnected])
    abort.abort()
    await disconnected
    await Promise.all([cancelled.parentSignal.promise, cancelled.childSignal.promise])
    assert.throws(() => held.cancelledChild.use(Notes).read())
    const disposing = track(runtime.dispose(provider))
    assert.deepEqual(await http.get('/export/await'), absent)
    assert.deepEqual(await http.get('/healthz'), healthy)
    assert.deepEqual(closedDatabases, [1])
    point('cancelled')
    cancelled.acquire.resolve()
    const lateFile = await cancelled.releasing.promise
    assert.ok(lateFile.fd >= 0)
    assert.deepEqual(closedDatabases, [1])
    assert.ok([...requests].some(({ mode }) => mode === 'cancel'))
    point('lateCompensation')
    cancelled.release.resolve()
    await disposing
    assert.equal(lateFile.fd, -1)
    assert.equal(cancelledFacadeExposed, false)
    assert.deepEqual(lifetime.slice(-3), ['file:cancel', 'parent:cancel', 'db:2'])
    assert.equal(requests.size, 0)
    assert.deepEqual(
      [...files.values()].map(({ fd }) => fd),
      [-1, -1, -1, -1, -1, -1],
    )
    for (const handle of live.toReversed()) await runtime.dispose(handle)
    point('retired')
    assert.deepEqual(checkpoints.retired.instances, [])

    const children = trace.filter(({ kind }) => kind === 'local-scope')
    assert.equal(children.length, 6)
    assert.ok(
      trace.some(
        (event) =>
          event.kind === 'invocation' &&
          event.call === children[4].call &&
          event.action.kind === 'leaked',
      ),
    )
    for (const { call, parent, work: ticket } of children) {
      const childAck = trace.findIndex((event) => event.kind === 'ack' && event.call === call)
      const parentDone = trace.findIndex(
        (event) =>
          event.kind === 'invocation' &&
          event.call === parent &&
          event.action.kind === 'operation-finish' &&
          event.action.ticket === ticket,
      )
      const parentAck = trace.findIndex((event) => event.kind === 'ack' && event.call === parent)
      assert.ok(childAck >= 0 && childAck < parentDone && parentDone < parentAck)
    }
    const [, detachedChild] = children
    assert.ok(checkpoints.closingBeforeFork.after <= trace.indexOf(detachedChild))
    assert.ok(
      trace
        .slice(checkpoints.closingBeforeFork.after, checkpoints.detachedBodyReturned.after)
        .some(
          (event) =>
            event.kind === 'invocation' &&
            event.call === detachedChild.parent &&
            event.action.kind === 'body-end',
        ),
    )
    return { trace, checkpoints, children, lifetime }
  } finally {
    abort.abort()
    detached.fork.resolve()
    detached.body.resolve()
    detached.release.resolve()
    bodyFailure.finish.resolve()
    cancelled.acquire.resolve()
    cancelled.release.resolve()
    try {
      await Promise.allSettled(work)
      for (const handle of live.toReversed()) await runtime.dispose(handle)
    } finally {
      try {
        await http.close()
      } finally {
        await rm(directory, { recursive: true, force: true })
      }
    }
  }
}

export function verifyLocalScopeProbes(replay, { trace, children }) {
  const [first] = children
  const last = children.at(-1)
  const ack = trace.findIndex((event) => event.kind === 'ack' && event.call === first.call)
  const signal = trace.findIndex(
    (event) =>
      event.kind === 'invocation' && event.call === last.parent && event.action.kind === 'signal',
  )
  const childSignal = trace.findIndex(
    (event) =>
      event.kind === 'invocation' && event.call === last.call && event.action.kind === 'signal',
  )
  const reservation = trace
    .slice(0, signal)
    .findLast(
      (event) =>
        event.kind === 'invocation' && event.call === last.call && event.action.kind === 'reserve',
    )
  assert.ok(ack >= 0 && signal >= 0 && signal < childSignal && reservation)
  const newCall = trace.length
  const next =
    Math.max(
      last.work,
      ...trace
        .slice(0, signal)
        .flatMap((event) =>
          event.kind === 'invocation' &&
          event.call === last.parent &&
          ['call-start', 'operation-start'].includes(event.action.kind)
            ? [event.action.ticket]
            : [],
        ),
    ) + 1
  const probes = new Map([
    [
      trace.indexOf(first),
      [
        ['reuse the caller as its local child', { ...first, call: first.parent }],
        ['skip an unopened parent work ticket', { ...first, work: first.work + 1 }],
      ],
    ],
    [
      ack,
      [
        [
          'finish local child work while its scheduler pins are held',
          {
            kind: 'invocation',
            call: first.parent,
            action: { kind: 'operation-finish', ticket: first.work },
          },
        ],
      ],
    ],
    [
      signal + 1,
      [
        [
          'fork an additional local scope from an aborted parent',
          { ...last, work: next, call: newCall },
        ],
        [
          'reserve on a child after ancestor revocation and before the child signal',
          {
            ...reservation,
            action: { ...reservation.action, ticket: reservation.action.ticket + 1 },
          },
        ],
      ],
    ],
  ])
  const commands = trace.flatMap((event, index) => [
    ...(probes.get(index) ?? []).map(([probe, event]) => ({ wire: wireDirectLifecycle(event), probe })),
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
    'Rocq local scope: 5 forged scope or work receipts refused with the original trace retained.',
  )
}
