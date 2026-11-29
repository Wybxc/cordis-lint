import assert from 'node:assert/strict'
import { realpathSync } from 'node:fs'
import { fileURLToPath } from 'node:url'
import ts from 'typescript'
import {
  authorityWire,
  candidatePath,
  checkedForkSource,
  checkOccurrence,
  exportedBinding,
  observedCalls,
  observedPath,
  readForkObservation,
  siteWire,
} from './async-fork-source.mjs'
import { observeAsyncForks } from './async-fork-observer.mjs'
import {
  captureInvocation,
  forkWire,
  one,
  physicalInvocation,
  verifySourceForkReceipts,
} from './async-source-bridge.mjs'
import { checkReplay, wireDirectLifecycle } from './direct-lifecycle.mjs'

const fixture = realpathSync(fileURLToPath(new URL('./fixtures/async-path-http.ts', import.meta.url)))

export async function observeAsyncPathHttp() {
  const { runAsyncPathHttp } = await import('./async-path-http-execution.mjs')
  return observeAsyncForks(fixture, runAsyncPathHttp)
}

export function readAsyncPathHttpObservation() {
  return readForkObservation(import.meta.url, 'observeAsyncPathHttp')
}

function registrationSite(source, checker) {
  const factory = exportedBinding(source, 'Exporter').initializer
  assert.ok(ts.isCallExpression(factory))
  const [metadata, activation] = factory.arguments
  assert.ok(ts.isObjectLiteralExpression(metadata) && ts.isArrowFunction(activation))
  assert.ok(ts.isBlock(activation.body) && activation.body.statements.length === 1)
  const [statement] = activation.body.statements
  assert.ok(ts.isExpressionStatement(statement) && ts.isCallExpression(statement.expression))
  const registration = statement.expression
  const {
    expression: method,
    arguments: [key, handler],
  } = registration
  assert.ok(ts.isPropertyAccessExpression(method) && method.name.text === 'get')
  assert.ok(ts.isStringLiteral(key) && key.text === '/report' && ts.isArrowFunction(handler))
  const use = method.expression
  assert.ok(ts.isCallExpression(use))
  assert.ok(ts.isPropertyAccessExpression(use.expression) && use.expression.name.text === 'use')
  assert.equal(
    checker.getSymbolAtLocation(use.expression.expression),
    checker.getSymbolAtLocation(activation.parameters[0].name),
  )
  assert.equal(
    checker.getSymbolAtLocation(use.arguments[0]),
    checker.getSymbolAtLocation(exportedBinding(source, 'Http').name),
  )
  return registration
}

function origin({ owner, registry, registration }) {
  return [owner, registry, registration]
}

function markedFork(target, observed, anchor) {
  const { child, selected } = target
  return [
    'source-mark-fork',
    child.parent,
    child.work,
    child.call,
    ...origin(selected),
    observed.registration,
    observed.path,
    anchor.target.selected.call,
    ...origin(anchor.target.selected),
    anchor.registration,
    anchor.path,
    ...authorityWire(anchor.claim.word),
  ].join(' ')
}

export function verifyAsyncPathHttp(replay, inspectAsyncSourcePaths) {
  const observation = readAsyncPathHttpObservation()
  const { program, source, calls } = checkedForkSource(fixture, observation)
  const result = inspectAsyncSourcePaths(program, source, { component: 'Exporter', registration: 0 })
  assert.equal(result.status, 'candidate', JSON.stringify(result))
  assert.equal(result.paths.length, 2)
  const authoredRegistration = registrationSite(source, program.getTypeChecker())
  const registration = siteWire(source, authoredRegistration)
  const candidates = result.paths.map((claim) => {
    assert.equal(claim.sourceSha256, observation.sourceSha256)
    assert.equal(claim.componentExport, 'Exporter')
    assert.equal(claim.registrationCount, 1)
    assert.equal(claim.registration.ordinal, 0)
    assert.equal(claim.registration.member, 'get')
    checkOccurrence(source, authoredRegistration, claim.registration.at)
    return { claim, registration, path: candidatePath(source, calls, claim) }
  })
  const [first, second] = candidates
  assert.deepEqual(first.claim.registration, second.claim.registration)
  assert.deepEqual(first.claim.word, second.claim.word)
  assert.deepEqual(first.claim.site, second.claim.site, 'The fork expression is shared by both routes.')
  assert.notEqual(first.path, second.path, 'The outer helper call sites must distinguish the routes.')

  const { trace, runs, actor, lane, realm } = observation.result
  assert.deepEqual(
    runs.map(({ full }) => full),
    [true, false],
  )
  assert.equal(observation.hits.length, runs.length)
  const forks = runs.map(({ full, start, end }) => {
    // Indices keep the original receipt identity after JSON transport.
    const captured = captureInvocation(trace.slice(start, end), actor, lane, realm)
    const hit = one(
      observation.hits.filter(({ event }) => event.parent === captured.selected.call),
      'One independently observed fork for this exact parent.',
    )
    const { kind, parent, work, call } = captured.child
    assert.deepEqual(hit.event, { kind, parent, work, call })
    const path = observedPath(source, observedCalls(source, calls, hit.points))
    const candidate = one(
      candidates.filter((item) => item.path === path),
      'Exact active source path.',
    )
    assert.deepEqual(
      candidate.claim.guards.map(({ outcome }) => outcome),
      [full],
    )
    const target = physicalInvocation(trace, captured, candidate.claim)
    return { ...candidate, target, observed: { path, registration } }
  })
  assert.deepEqual(origin(forks[0].target.selected), origin(forks[1].target.selected))
  assert.notEqual(forks[0].target.selected.call, forks[1].target.selected.call)

  const probes = new Map()
  const marked = forks.map((fork, index) => {
    const other = forks[1 - index]
    const { target, observed } = fork
    const legacy = forkWire(target.child, target.selected, other.claim.word)
    const prefix = trace.slice(0, target.fork).map((event) => ({ command: wireDirectLifecycle(event) }))
    checkReplay(
      replay,
      [...prefix, { command: legacy }],
      'origin alone cannot distinguish helper paths',
    )
    probes.set(target.fork, [
      [
        'use the other eligible helper route under this same parent and registration',
        markedFork(target, observed, { ...fork, path: other.path, claim: other.claim }),
      ],
      [
        'use the exact helper path of a different invocation of the same registration',
        markedFork(target, observed, { ...fork, target: other.target }),
      ],
    ])
    return { ...fork, command: markedFork(target, observed, fork) }
  })
  return verifySourceForkReceipts(replay, trace, marked, probes)
}
