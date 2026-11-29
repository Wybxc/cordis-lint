import assert from 'node:assert/strict'
import { mkdtemp, rm } from 'node:fs/promises'
import { tmpdir } from 'node:os'
import { join } from 'node:path'
import { setImmediate as turn } from 'node:timers/promises'
import { createLifecycleRuntime } from 'cordis-safe'
import { captureInvocation, one } from './async-source-bridge.mjs'
import { listenAsyncSourceHttp } from './async-source-evidence.mjs'

/** Run two overlapping requests through the same physical invocation entry. */
export async function runAsyncPathHttp() {
  const {
    Realm,
    Http,
    Notes,
    Router,
    Store,
    Exporter,
    enteredTrue,
    enteredFalse,
    releaseTrue,
    releaseFalse,
  } = await import('./fixtures/async-path-http.ts')
  const options = { realm: Realm }
  const roots = [Router, Store, Exporter].map((component) => ({ ...options, component }))
  const runtime = createLifecycleRuntime({ roots, traceLifecycle: true })
  const directory = await mkdtemp(join(tmpdir(), 'cordis-async-path-http-'))
  const trace = []
  const requests = []
  const handles = []
  let closed = 0
  let http
  const checkpoint = () => trace.push(...runtime.takeLifecycleTrace())
  try {
    const router = runtime.install(Router, undefined, options)
    handles.push(router)
    const store = runtime.install(
      Store,
      {
        filename: join(directory, 'report.sqlite'),
        closed() {
          closed++
        },
      },
      options,
    )
    handles.push(store)
    const exporter = runtime.install(Exporter, undefined, options)
    handles.push(exporter)
    await runtime.settle()
    const actor = runtime.lifecycleTraceIdentity({ kind: 'placement', ...options, component: Exporter })
    const lane = runtime.lifecycleTraceIdentity({ kind: 'lane', ...options, service: Http })
    const notesLane = runtime.lifecycleTraceIdentity({ kind: 'lane', ...options, service: Notes })
    const realm = runtime.lifecycleTraceIdentity({ kind: 'realm', ...options })
    assert.ok([actor, lane, notesLane, realm].every(Number.isInteger))
    checkpoint()

    const bound = runtime.bind(Http, options)
    http = await listenAsyncSourceHttp((target) => {
      const url = new URL(target, 'http://127.0.0.1')
      return bound.get(url.pathname, url.searchParams.get('full') === '1')
    })
    const runs = []
    const answered = []
    for (const [full, entered, text] of [
      [true, enteredTrue, 'full SQLite report'],
      [false, enteredFalse, 'summary SQLite report'],
    ]) {
      const start = trace.length
      const request = http.get('/report?full=' + Number(full)).then((result) => {
        answered.push(full)
        return result
      })
      requests.push(request)
      assert.equal(
        await Promise.race([
          entered.promise,
          request.then(() => assert.fail('The request must retain its child until release.')),
        ]),
        text,
      )
      const end = checkpoint()
      runs.push({ full, start, end })
    }
    const [full, summary] = runs.map(({ start, end }) =>
      captureInvocation(trace.slice(start, end), actor, lane, realm),
    )
    for (const field of ['owner', 'registry', 'registration', 'pins']) {
      assert.deepEqual(full.selected[field], summary.selected[field])
    }
    assert.notEqual(full.selected.request, summary.selected.request)
    assert.notEqual(full.selected.call, summary.selected.call)
    assert.notEqual(full.child.call, summary.child.call)

    const retired = []
    const retire = [exporter, store].map((handle) =>
      runtime.dispose(handle).then(() => retired.push(handle)),
    )
    await turn()
    assert.deepEqual(answered, [])
    assert.deepEqual(retired, [])
    assert.equal(closed, 0)
    assert.deepEqual(await http.get('/report?full=0'), [404, 'absent'])
    const draining = checkpoint()

    releaseFalse.resolve()
    assert.deepEqual(await requests[1], [200, 'summary SQLite report'])
    assert.deepEqual(answered, [false])
    assert.deepEqual(retired, [])
    assert.equal(closed, 0)

    releaseTrue.resolve()
    assert.deepEqual(await requests[0], [200, 'full SQLite report'])
    await Promise.all(retire)
    assert.deepEqual(answered, [false, true])
    assert.equal(closed, 1)
    await runtime.dispose(router)
    assert.deepEqual(runtime.inspect(), { instances: [], cleanupFailures: [] })
    checkpoint()

    const sqlite = one(
      trace.filter(({ kind, service }) => kind === 'provide' && service === notesLane),
      'One actual SQLite provider generation.',
    )
    const provider = sqlite.generation
    assert.ok(full.selected.pins.includes(provider))
    const release = one(
      trace.filter(
        ({ kind, generation, resource }) =>
          kind === 'own' && generation === provider && resource === 'sync-resource',
      ),
      'One actual SQLite resource lease.',
    )
    const ackAt = (call) => trace.findIndex((event) => event.kind === 'ack' && event.call === call)
    const releasedAt = trace.findIndex(
      (event) =>
        event.kind === 'undo' && event.generation === provider && event.token === release.token,
    )
    const ackAndRelease = [
      draining,
      ackAt(summary.child.call),
      ackAt(summary.selected.call),
      ackAt(full.child.call),
      ackAt(full.selected.call),
      releasedAt,
    ]
    assert.ok(ackAndRelease.every((index, i) => i === 0 || ackAndRelease[i - 1] < index))
    return { trace, runs, actor, lane, realm }
  } finally {
    releaseTrue.resolve()
    releaseFalse.resolve()
    await Promise.allSettled(requests)
    await http?.close()
    for (const handle of handles.toReversed()) await runtime.dispose(handle)
    await rm(directory, { recursive: true, force: true })
  }
}
