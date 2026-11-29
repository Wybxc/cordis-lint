import assert from 'node:assert/strict'
import { createHash } from 'node:crypto'
import { readFileSync } from 'node:fs'
import { resolve } from 'node:path'
import ts from 'typescript'
import {
  checkedForkSource,
  exportedBinding,
  observedCalls,
} from '../../verification/conformance/async-fork-source.mjs'
import { readProviderSourceHttpObservation } from '../../verification/conformance/provider-source-http-evidence.mjs'

export const providerEntry = 'evaluation/jelly-lifecycle/provider-entry.mjs'
export const providerSource = 'verification/conformance/fixtures/provider-source-http.ts'
export const providerSha256 = '06100ee61447e698ade314a28c5b485caf2028a941ff86adc73bef3bf70fe455'
const hash = (text) => createHash('sha256').update(text).digest('hex')

const position = (file, node) => ({ file, start: node.getStart(), end: node.end })

function one(rows, predicate, message) {
  const matches = rows.filter(predicate)
  assert.equal(matches.length, 1, message)
  return matches[0]
}

function callsIn(source) {
  const calls = []
  function visit(node) {
    if (ts.isCallExpression(node)) calls.push(node)
    ts.forEachChild(node, visit)
  }
  visit(source)
  return calls
}

export function providerSubjects(base) {
  const fixture = readFileSync(resolve(base, providerSource), 'utf8')
  assert.equal(hash(fixture), providerSha256, 'The ground-truth fixture is source-pinned.')
  const source = ts.createSourceFile(providerSource, fixture, ts.ScriptTarget.ESNext, true)
  const entry = ts.createSourceFile(
    providerEntry,
    readFileSync(resolve(base, providerEntry), 'utf8'),
    ts.ScriptTarget.ESNext,
    true,
    ts.ScriptKind.JS,
  )
  const store = exportedBinding(source, 'Store').initializer.arguments[1]
  const provide = store.body.statements[0].expression
  const implementation = provide.arguments[1].properties[0].initializer
  const handler = implementation.arguments[0]
  assert.ok(ts.isArrowFunction(handler))
  const exporter = exportedBinding(source, 'Exporter').initializer.arguments[1]
  const registration = exporter.body.statements[0].expression
  const routeHandler = registration.arguments[1]
  assert.ok(ts.isArrowFunction(routeHandler))
  const relay = handler.body.statements
    .filter(ts.isVariableStatement)
    .flatMap((declaration) => [...declaration.declarationList.declarations])
    .find(({ name }) => name.text === 'relay').initializer
  const render = handler.body.statements
    .filter(ts.isVariableStatement)
    .flatMap((declaration) => [...declaration.declarationList.declarations])
    .find(({ name }) => name.text === 'render').initializer
  const inProvider = (node) => position(providerSource, node)
  const authored = callsIn(source)
  const relayCalls = authored.filter((call) => call.getText() === 'relay(execute, render)')
  assert.equal(relayCalls.length, 2)
  return {
    hostRoute: position(
      providerEntry,
      one(
        callsIn(entry),
        (call) => call.getText() === "runtime.bind(Http, placement).get('/report', hold)",
        'The full host dispatch expression',
      ),
    ),
    hostRegistration: inProvider(registration),
    routeHandler: inProvider(routeHandler),
    providerCall: inProvider(routeHandler.body),
    implementation: inProvider(implementation),
    providerHandler: inProvider(handler),
    helpers: relayCalls.map(inProvider),
    fork: inProvider(one(authored, (call) => call.getText() === 'begin(body)', 'The aliased fork')),
    relay: inProvider(relay),
    child: inProvider(render),
  }
}

function receipt(trace, call, kind) {
  return one(trace, (row) => row.kind === kind && row.call === call, `Call ${call} ${kind}`)
}

function ascending(rows) {
  return rows.every((value, index) => value >= 0 && (!index || value > rows[index - 1]))
}

export function checkProviderEntry(trace) {
  const routes = trace.filter(({ kind, mode }) => kind === 'route' && mode === 'selection')
  assert.equal(routes.length, 2)
  return routes.map((route) => {
    const call = one(trace, (row) => row.kind === 'call' && row.request === route.request, 'Selection')
    const provider = one(
      trace,
      (row) => row.kind === 'provider-call' && row.parent === call.call,
      'Provider',
    )
    const child = one(
      trace,
      (row) => row.kind === 'local-scope' && row.parent === provider.call,
      'Child',
    )
    const providerBegin = one(
      trace,
      (row) => row.kind === 'begin' && row.generation === provider.generation,
      'Provider view',
    )
    const [[storageLane, storage]] = providerBegin.view
    assert.deepEqual(provider.pins, [provider.generation, storage])
    assert.ok(call.pins.includes(provider.generation))
    assert.ok(!call.pins.includes(storage))
    const resource = one(
      trace,
      (row) => row.kind === 'own' && row.generation === storage && row.resource === 'sync-resource',
      'SQLite lease',
    )
    const release = one(
      trace,
      (row) => row.kind === 'undo' && row.generation === storage && row.token === resource.token,
      'SQLite undo',
    )
    const sequence = [
      route,
      call,
      provider,
      child,
      receipt(trace, child.call, 'ack'),
      receipt(trace, provider.call, 'ack'),
      receipt(trace, call.call, 'ack'),
      release,
    ]
    assert.ok(ascending(sequence.map((row) => trace.indexOf(row))))
    return {
      owner: call.owner,
      registration: call.registration,
      provider: provider.generation,
      call: call.call,
      child: child.call,
      storageLane,
      storage,
      resource: resource.token,
    }
  })
}

export function runProviderOracle(base, subjects) {
  const file = resolve(base, providerSource)
  const observation = readProviderSourceHttpObservation()
  const { source, calls } = checkedForkSource(file, observation)
  const { trace, runs, httpLane, lane, storageLane } = observation.result
  assert.equal(runs.length, 2)
  assert.equal(observation.hits.length, 2)
  const runsObserved = runs.map(({ hold, start, end }) => {
    const slice = trace.slice(start, end)
    const route = one(slice, (row) => row.kind === 'route' && row.service === httpLane, 'HTTP route')
    const entry = one(
      slice,
      (row) => row.kind === 'call' && row.request === route.request,
      'HTTP selection',
    )
    const provider = one(
      slice,
      (row) => row.kind === 'provider-call' && row.parent === entry.call && row.service === lane,
      'Selected provider operation',
    )
    const child = one(
      slice,
      (row) => row.kind === 'local-scope' && row.parent === provider.call,
      'Admitted local child',
    )
    const hit = one(
      observation.hits,
      ({ event }) => event.call === child.call,
      'Observed source path locally',
    )
    assert.deepEqual(hit.event, child)
    const [fork, helper, caller] = observedCalls(source, calls, hit.points).map((node) =>
      position(providerSource, node),
    )
    assert.deepEqual(fork, subjects.fork)
    assert.deepEqual(helper, subjects.helpers[hold ? 0 : 1])
    assert.deepEqual(caller, subjects.providerCall)
    const view = one(
      trace,
      (row) => row.kind === 'begin' && row.generation === provider.generation,
      'Physical provider view',
    )
    const [, storage] = one(
      view.view,
      ([service]) => service === storageLane,
      'Physical SQLite binding',
    )
    assert.ok(provider.pins.includes(storage))
    assert.ok(!entry.pins.includes(storage))
    const resource = one(
      trace,
      (row) => row.kind === 'own' && row.generation === storage && row.resource === 'sync-resource',
      'Managed SQLite lease',
    )
    const release = one(
      trace,
      (row) => row.kind === 'undo' && row.generation === storage && row.token === resource.token,
      'Physical SQLite undo receipt',
    )
    const acks = [child.call, provider.call, entry.call].map((call) =>
      trace.indexOf(receipt(trace, call, 'ack')),
    )
    assert.ok(ascending([...acks, trace.indexOf(release)]))
    return {
      hold,
      fork,
      helper,
      caller,
      selected: entry.call,
      registration: entry.registration,
      provider: provider.generation,
      storage,
      child: child.call,
      acks,
      released: trace.indexOf(release),
    }
  })
  const [old, fresh] = runsObserved
  assert.ok(old.hold && !fresh.hold)
  assert.notEqual(old.provider, fresh.provider)
  assert.notEqual(old.storage, fresh.storage)
  assert.notEqual(old.registration, fresh.registration)
  assert.ok(fresh.acks[2] < old.acks[0])
  return {
    sourceSha256: observation.sourceSha256,
    runtimeSha256: observation.runtimeSha256,
    runs: runsObserved,
  }
}
