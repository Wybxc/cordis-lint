import assert from 'node:assert/strict'
import { mkdtemp, rm } from 'node:fs/promises'
import { tmpdir } from 'node:os'
import { join } from 'node:path'
import { setImmediate as turn } from 'node:timers/promises'
import { createLifecycleRuntime } from 'cordis-safe'
import { captureSelectedInvocation, one } from './async-source-bridge.mjs'
import { listenAsyncSourceHttp } from './async-source-evidence.mjs'

function selectedProvider(events, httpActor, httpLane, lane, realm) {
  const { selected } = captureSelectedInvocation(events, httpActor, httpLane, realm)
  const provider = one(
    events.filter(
      (event) =>
        event.kind === 'provider-call' && event.parent === selected.call && event.service === lane,
    ),
    'One genuine provider operation for the selected parent.',
  )
  assert.ok(selected.pins.includes(provider.generation))
  assert.ok(provider.pins.includes(provider.generation))
  const tracked = one(
    events.filter(
      (event) =>
        event.kind === 'invocation' &&
        event.call === selected.call &&
        event.action.kind === 'call-start' &&
        event.action.ticket === provider.work,
    ),
    'The provider call belongs to already tracked work.',
  )
  assert.deepEqual(tracked.action.provider, [lane, provider.generation])
  const child = one(
    events.filter(({ kind, parent }) => kind === 'local-scope' && parent === provider.call),
    'The local scope is a child of the actual provider invocation.',
  )
  return { selected, provider, child }
}

export async function runProviderSourceHttp() {
  const { Realm, Http, Storage, Notes, Router, SQLite, Store, Exporter, enteredOld, releaseOld } =
    await import('./fixtures/provider-source-http.ts')
  const options = { realm: Realm }
  const roots = [Router, SQLite, Store, Exporter].map((component) => ({ ...options, component }))
  const runtime = createLifecycleRuntime({ roots, traceLifecycle: true, traceChronological: true })
  const directory = await mkdtemp(join(tmpdir(), 'cordis-provider-source-http-'))
  const trace = []
  const handles = []
  const requests = []
  const closed = []
  let http
  const checkpoint = () => trace.push(...runtime.takeLifecycleTrace())
  const install = (component, config) => {
    const handle = runtime.install(component, config, options)
    handles.push(handle)
    return handle
  }
  const installSite = (label) => {
    const sqlite = install(SQLite, {
      filename: join(directory, label + '.sqlite'),
      label,
      closed() {
        closed.push(label)
      },
    })
    const store = install(Store, undefined)
    const exporter = install(Exporter, undefined)
    return [exporter, store, sqlite]
  }
  const identity = (probe) => {
    const id = runtime.lifecycleTraceIdentity({ ...probe, ...options })
    assert.ok(Number.isSafeInteger(id))
    return id
  }
  try {
    const router = install(Router, undefined)
    const oldHandles = installSite('old SQLite')
    await runtime.settle()
    const actor = identity({ kind: 'placement', component: Store })
    const httpActor = identity({ kind: 'placement', component: Exporter })
    const storageActor = identity({ kind: 'placement', component: SQLite })
    const lane = identity({ kind: 'lane', service: Notes })
    const httpLane = identity({ kind: 'lane', service: Http })
    const storageLane = identity({ kind: 'lane', service: Storage })
    const realm = identity({ kind: 'realm' })

    const bound = runtime.bind(Http, options)
    http = await listenAsyncSourceHttp((target) => {
      const url = new URL(target, 'http://127.0.0.1')
      return bound.get(url.pathname, url.searchParams.get('hold') === '1')
    })
    let oldFinished = false
    const oldStart = checkpoint()
    const old = http.get('/report?hold=1').then((response) => {
      oldFinished = true
      return response
    })
    requests.push(old)
    const entered = await Promise.race([
      enteredOld.promise,
      old.then(() => assert.fail('The held provider invocation returned before entering its child.')),
    ])
    assert.equal(entered, 'old SQLite')
    const oldEnd = checkpoint()

    const retire = oldHandles.map((handle) => runtime.dispose(handle))
    await turn()
    assert.equal(oldFinished, false)
    assert.deepEqual(closed, [])
    assert.deepEqual(await http.get('/report?hold=0'), [404, 'absent'])
    const draining = checkpoint()

    const freshHandles = installSite('fresh SQLite')
    const freshStart = checkpoint()
    assert.deepEqual(await http.get('/report?hold=0'), [200, 'fresh SQLite / fresh SQLite'])
    const freshEnd = checkpoint()
    assert.equal(oldFinished, false)
    assert.deepEqual(closed, [])

    releaseOld.resolve()
    assert.deepEqual(await old, [200, 'old SQLite / old SQLite'])
    await Promise.all(retire)
    assert.deepEqual(closed, ['old SQLite'])
    for (const handle of [...freshHandles, router]) await runtime.dispose(handle)
    assert.deepEqual(closed, ['old SQLite', 'fresh SQLite'])
    assert.deepEqual(runtime.inspect(), { instances: [], cleanupFailures: [] })
    checkpoint()

    const runs = [
      { hold: true, start: oldStart, end: oldEnd },
      { hold: false, start: freshStart, end: freshEnd },
    ]
    function physicalRoot(owner, placement) {
      const begin = one(
        trace.filter(({ kind, generation }) => kind === 'begin' && generation === owner),
        'One physical Begin for the selected provider.',
      )
      const installed = one(
        trace.filter(({ kind, instance }) => kind === 'root' && instance === begin.instance),
        'The provider generation belongs to an independently installed root.',
      )
      assert.equal(installed.component, placement)
      assert.equal(installed.realm, realm)
      return begin
    }
    const captures = runs.map(({ start, end }) => {
      const entry = selectedProvider(trace.slice(start, end), httpActor, httpLane, lane, realm)
      const provider = entry.provider.generation
      const begin = physicalRoot(provider, actor)
      const httpBegin = physicalRoot(entry.selected.owner, httpActor)
      assert.ok(
        httpBegin.view.some(([service, generation]) => service === lane && generation === provider),
      )
      const [, storage] = one(
        begin.view.filter(([service]) => service === storageLane),
        'An exact captured SQLite binding.',
      )
      physicalRoot(storage, storageActor)
      one(
        trace.filter(
          ({ kind, service, generation }) =>
            kind === 'provide' && service === storageLane && generation === storage,
        ),
        'The selected physical SQLite generation actually provides the storage lane.',
      )
      assert.ok(entry.provider.pins.includes(storage))
      assert.ok(!entry.selected.pins.includes(storage))
      const resource = one(
        trace.filter(
          ({ kind, generation, resource }) =>
            kind === 'own' && generation === storage && resource === 'sync-resource',
        ),
        'One actual SQLite resource.',
      )
      const released = trace.findIndex(
        (event) =>
          event.kind === 'undo' && event.generation === storage && event.token === resource.token,
      )
      const ackAt = (call) => trace.findIndex((event) => event.kind === 'ack' && event.call === call)
      const acknowledgments = [
        ackAt(entry.child.call),
        ackAt(entry.provider.call),
        ackAt(entry.selected.call),
        released,
      ]
      assert.ok(
        acknowledgments.every((index, i) => index >= 0 && (i === 0 || acknowledgments[i - 1] < index)),
      )
      return { ...entry, storage, acknowledgments }
    })
    const [oldCapture, newCapture] = captures
    assert.notEqual(oldCapture.provider.generation, newCapture.provider.generation)
    assert.notEqual(oldCapture.storage, newCapture.storage)
    assert.notEqual(oldCapture.child.call, newCapture.child.call)
    assert.notEqual(oldCapture.selected.registration, newCapture.selected.registration)
    assert.equal(oldCapture.selected.registry, newCapture.selected.registry)
    assert.ok(!oldCapture.provider.pins.includes(newCapture.storage))
    assert.ok(!newCapture.provider.pins.includes(oldCapture.storage))
    assert.ok(newCapture.acknowledgments[2] < oldCapture.acknowledgments[0])
    const closedBeforeReplacement = new Set(
      trace
        .slice(oldEnd, draining)
        .flatMap(({ kind, generations }) => (kind === 'close' ? generations : [])),
    )
    for (const generation of [
      oldCapture.storage,
      oldCapture.provider.generation,
      oldCapture.selected.owner,
    ]) {
      assert.ok(closedBeforeReplacement.has(generation))
    }
    return {
      trace,
      chronology: runtime.takeChronologicalTrace(),
      runs,
      actor,
      lane,
      realm,
      httpActor,
      httpLane,
      storageActor,
      storageLane,
    }
  } finally {
    releaseOld.resolve()
    await Promise.allSettled(requests)
    await http?.close()
    for (const handle of handles.toReversed()) await runtime.dispose(handle)
    await rm(directory, { recursive: true, force: true })
  }
}
