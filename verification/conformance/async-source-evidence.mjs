import assert from 'node:assert/strict'
import { once } from 'node:events'
import { mkdtempSync, realpathSync, rmSync } from 'node:fs'
import { createServer } from 'node:http'
import { tmpdir } from 'node:os'
import { join } from 'node:path'
import {
  captureInvocation,
  compileSourceFixture,
  forkWire,
  one,
  physicalInvocation,
  verifySourceForkReceipts,
} from './async-source-bridge.mjs'
import { checkReplay, wireDirectLifecycle } from './direct-lifecycle.mjs'

const trustedEvidence = new WeakMap()
const selectors = {
  Exporter: {
    component: 'Exporter',
    service: 'Http',
    member: 'get',
    args: ['/report'],
    fork: 'execute',
    ordinal: 0,
    count: 1,
  },
  Health: {
    component: 'Health',
    service: 'Http',
    member: 'get',
    args: ['/health'],
    ordinal: 0,
    count: 1,
  },
}
const fixtures = {
  'app.ts': {
    file: new URL('./fixtures/async-source-http.ts', import.meta.url),
    imports: ['node:sqlite', 'cordis-safe'],
  },
}

export async function listenAsyncSourceHttp(get) {
  const server = createServer(async (request, response) => {
    try {
      const result = await get(request.url)
      const status = result.kind === 'value' ? 200 : result.kind === 'conflict' ? 409 : 404
      response.writeHead(status)
      response.end(result.kind === 'value' ? result.value : result.kind)
    } catch {
      response.writeHead(500)
      response.end('error')
    }
  })
  const listening = once(server, 'listening')
  server.listen(0, '127.0.0.1')
  await listening
  const origin = 'http://127.0.0.1:' + server.address().port
  return {
    async get(path) {
      const reply = await fetch(origin + path, { signal: AbortSignal.timeout(10_000) })
      return [reply.status, await reply.text()]
    },
    async close() {
      const closed = once(server, 'close')
      server.close()
      await closed
    },
  }
}

async function exercise(api, prepared, folder) {
  const { loaded, report, health } = prepared
  const { Tenant, Http, Notes, Exporter, Health, Router, Store, entered, release } = loaded
  const options = { realm: Tenant }
  const roots = [Router, Store, Exporter, Health].map((component) => ({ ...options, component }))
  const runtime = api.createLifecycleRuntime({ roots, traceLifecycle: true })
  const http = await listenAsyncSourceHttp((pathname) =>
    runtime.bind(Http, options).get(pathname, null),
  )
  const handles = []
  const trace = []
  const checkpoint = () => {
    const events = runtime.takeLifecycleTrace()
    trace.push(...events)
    return events
  }
  const placement = (component) =>
    runtime.lifecycleTraceIdentity({ kind: 'placement', ...options, component })
  const laneFor = (service) => runtime.lifecycleTraceIdentity({ kind: 'lane', ...options, service })
  let closed = 0
  let healthRequest
  let reportRequest
  let restarting
  try {
    handles.push(runtime.install(Router, undefined, options))
    const store = runtime.install(
      Store,
      {
        filename: join(folder, 'notes.sqlite'),
        closed() {
          closed++
        },
      },
      options,
    )
    handles.push(store)
    handles.push(runtime.install(Exporter, undefined, options))
    handles.push(runtime.install(Health, undefined, options))
    await runtime.settle()
    const lane = laneFor(Http)
    const notesLane = laneFor(Notes)
    const realm = runtime.lifecycleTraceIdentity({ kind: 'realm', ...options })
    assert.ok([lane, notesLane, realm, placement(Exporter), placement(Health)].every(Number.isInteger))
    assert.notEqual(placement(Exporter), placement(Health))
    checkpoint()

    healthRequest = http.get(selectors.Health.args[0])
    await Promise.race([
      loaded.healthEntered.promise,
      healthRequest.then(() => assert.fail('Health returned before its owned child entered.')),
    ])
    const healthCapture = captureInvocation(checkpoint(), placement(Health), lane, realm)
    reportRequest = http.get(selectors.Exporter.args[0])
    assert.equal(await Promise.race([entered.promise, reportRequest]), 'sealed SQLite export')
    const reportCapture = captureInvocation(checkpoint(), placement(Exporter), lane, realm)

    // Two real registered owners are concurrently live on the same routing lane.
    assert.equal(reportCapture.selected.registry, healthCapture.selected.registry)
    assert.notEqual(reportCapture.selected.registration, healthCapture.selected.registration)
    restarting = runtime.restart(store)
    assert.deepEqual(await http.get(selectors.Exporter.args[0]), [404, 'absent'])
    assert.equal(closed, 0)
    checkpoint()
    const paused = trace.length
    release.resolve()
    assert.deepEqual(await reportRequest, [200, 'sealed SQLite export'])
    await restarting
    assert.equal(closed, 1)
    loaded.healthRelease.resolve()
    assert.deepEqual(await healthRequest, [200, 'healthy'])
    for (const handle of handles.toReversed()) await runtime.dispose(handle)
    assert.equal(closed, 2)
    assert.deepEqual(runtime.inspect(), { instances: [], cleanupFailures: [] })
    checkpoint()

    const exporter = physicalInvocation(trace, reportCapture, report)
    const sibling = physicalInvocation(trace, healthCapture, health)
    assert.ok(sibling.fork < exporter.fork && exporter.parentAck < sibling.childAck)
    const bindClaim = (claim, target) => {
      const component = loaded[claim.componentExport]
      assert.equal(placement(component), target.actor, 'Claim belongs to another registered actor.')
      return { claim, target }
    }
    assert.throws(() => bindClaim(health, exporter), /another registered actor/)
    assert.throws(() => bindClaim(report, sibling), /another registered actor/)

    const [, provider] = one(
      exporter.begin.view.filter(([service]) => service === notesLane),
      'The exact SQLite provider generation is in the exporter dependency view.',
    )
    assert.ok(exporter.selected.pins.includes(provider))
    for (const generation of [provider, exporter.selected.owner]) {
      const cleanup = trace.findIndex((row) => row.kind === 'clean' && row.generation === generation)
      assert.ok(cleanup > exporter.parentAck)
    }
    const retired = new Set(
      trace
        .slice(exporter.fork + 1, paused)
        .flatMap(({ kind, generations }) => (kind === 'close' ? generations : [])),
    )
    assert.ok(
      retired.has(provider) && retired.has(exporter.selected.owner),
      'The physical provider and exporter lanes close before either operation drains.',
    )
    return {
      trace,
      exporter: bindClaim(report, exporter),
      sibling: bindClaim(health, sibling),
      provider,
      paused,
    }
  } finally {
    release.resolve()
    loaded.healthRelease.resolve()
    await Promise.allSettled([restarting, reportRequest, healthRequest])
    try {
      for (const handle of handles.toReversed()) await runtime.dispose(handle)
    } finally {
      await http.close()
    }
  }
}

/**
 * Bind source candidates to actual invocations in this fixed, reviewed fixture.
 * The host checks module bytes, export identity and registration provenance.
 * The replay receives the lowered authority word and physical receipts.
 */
export async function runAsyncSourceEvidence(api, inspectAsyncSourceWitness) {
  const folder = realpathSync(mkdtempSync(join(tmpdir(), 'cordis-async-source-http-')))
  try {
    const prepared = await compileSourceFixture(folder, fixtures, inspectAsyncSourceWitness)
    const authenticate = (key, candidate = prepared.inspect(selectors[key])) =>
      prepared.authenticate(candidate, selectors[key])
    const report = authenticate('Exporter')
    const health = authenticate('Health')
    assert.notDeepEqual(report.site, health.site)
    assert.throws(
      () => authenticate('Exporter', { ...report, site: health.site }),
      /Source evidence differs/,
    )
    assert.throws(
      () => authenticate('Exporter', { ...report, sourceSha256: '0'.repeat(64) }),
      /Source digest must match/,
    )
    const physical = await exercise(api, { ...prepared, report, health }, folder)
    const evidence = Object.freeze({
      sourceSha256: prepared.sourceSha256,
      emittedSha256: prepared.emittedSha256,
    })
    trustedEvidence.set(evidence, physical)
    return evidence
  } finally {
    rmSync(folder, { recursive: true, force: true })
  }
}

/** Run the extracted source-fork and the joint physical replay on the same trace. */
export function verifyAsyncSourceEvidence(replay, evidence) {
  const physical = trustedEvidence.get(evidence)
  assert.ok(physical, 'Expected fixture-issued source and physical evidence.')
  const { trace, exporter, sibling, provider, paused } = physical
  const { child, fork, selected } = exporter.target
  const siblingChild = sibling.target.child
  const siblingSelection = sibling.target.selected
  const swappedParent = { ...child, parent: siblingChild.parent }
  const word = exporter.claim.word
  assert.equal(trace[paused]?.kind, 'invocation')
  assert.equal(trace[paused].call, child.call)
  assert.equal(trace[paused].action.kind, 'call-start')

  const [first, ...rest] = word.bindings
  assert.ok(first && first.source === 0)
  const invalidWord = { ...word, bindings: [{ ...first, source: first.target }, ...rest] }
  assert.equal(child.work, siblingChild.work)
  const freshChild = {
    ...child,
    call: 1 + Math.max(...trace.map(({ call }) => call ?? 0)),
    work: child.work + 1,
  }
  const freshFork = forkWire(freshChild, selected, word)
  const early = trace.slice(0, fork + 1).map((event) => ({ command: wireDirectLifecycle(event) }))
  checkReplay(replay, [...early, { command: freshFork }], 'fresh source fork before revocation')
  assert.equal(trace[exporter.target.parentAck].kind, 'ack')
  const probes = new Map([
    [
      fork,
      [
        ['scope authority reads an unopened slot', forkWire(child, selected, invalidWord)],
        [
          'move the source registration to a different active parent',
          forkWire(swappedParent, selected, word),
        ],
        [
          'substitute the sibling registration token under the exact parent',
          forkWire(child, { ...selected, registration: siblingSelection.registration }, word),
        ],
        [
          'transplant the fork to the sibling’s occupied ticket',
          forkWire(swappedParent, siblingSelection, word),
        ],
      ],
    ],
    [
      fork + 1,
      [
        ['acknowledge the child before it closes', 'ack ' + child.call],
        ['acknowledge the parent with a live child', 'ack ' + child.parent],
        [
          'finish the parent’s child ticket before the child acknowledges',
          'invocation ' + child.parent + ' operation-finish ' + child.work,
        ],
      ],
    ],
    [
      exporter.target.childAck,
      [
        [
          'finish the parent ticket after local closure but before the child acknowledges',
          'invocation ' + child.parent + ' operation-finish ' + child.work,
        ],
      ],
    ],
    [
      exporter.target.parentAck,
      [['start a fresh source fork after the parent closes and before it acknowledges', freshFork]],
    ],
    [
      paused,
      [
        ['clean the held SQLite generation', 'clean ' + provider],
        ['declare completion with both real handlers still open', 'joint-complete'],
      ],
    ],
  ])
  return verifySourceForkReceipts(replay, trace, [exporter, sibling], probes)
}
