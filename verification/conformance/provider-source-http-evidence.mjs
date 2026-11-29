import assert from 'node:assert/strict'
import { realpathSync } from 'node:fs'
import { fileURLToPath } from 'node:url'
import ts from 'typescript'
import { observeAsyncForks } from './async-fork-observer.mjs'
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
import {
  captureSelectedInvocation,
  forkWire,
  one,
  verifySourceForkReceipts,
} from './async-source-bridge.mjs'
import { checkReplay, wireDirectLifecycle } from './direct-lifecycle.mjs'
import { wireChronological } from './chronological-managed.mjs'

const fixture = realpathSync(
  fileURLToPath(new URL('./fixtures/provider-source-http.ts', import.meta.url)),
)

export async function observeProviderSourceHttp() {
  const { runProviderSourceHttp } = await import('./provider-source-http-execution.mjs')
  return observeAsyncForks(fixture, runProviderSourceHttp)
}

export function readProviderSourceHttpObservation() {
  return readForkObservation(import.meta.url, 'observeProviderSourceHttp')
}

function authoredEntries(program, source) {
  const checker = program.getTypeChecker()
  const same = (left, right) => {
    const symbol = checker.getSymbolAtLocation(left)
    assert.ok(symbol)
    assert.equal(symbol, checker.getSymbolAtLocation(right))
  }
  function activation(name) {
    const factory = exportedBinding(source, name).initializer
    assert.ok(ts.isCallExpression(factory))
    const task = factory.arguments[1]
    assert.ok(ts.isArrowFunction(task) && ts.isBlock(task.body))
    const statement = one(task.body.statements, 'One authored activation effect.')
    assert.ok(ts.isExpressionStatement(statement) && ts.isCallExpression(statement.expression))
    return { scope: task.parameters[0].name, call: statement.expression, factory, task }
  }
  function scopeCall(call, name, scope) {
    const member = call.expression
    assert.ok(ts.isPropertyAccessExpression(member) && member.name.text === name)
    same(member.expression, scope)
  }

  const store = activation('Store')
  scopeCall(store.call, 'provide', store.scope)
  const [notes, table] = store.call.arguments
  same(notes, exportedBinding(source, 'Notes').name)
  assert.ok(ts.isObjectLiteralExpression(table))
  const property = one(table.properties, 'One authored provider member.')
  assert.ok(
    ts.isPropertyAssignment(property) &&
      ts.isIdentifier(property.name) &&
      property.name.text === 'read',
  )
  const implementation = property.initializer
  assert.ok(ts.isCallExpression(implementation))
  scopeCall(implementation, 'implement', store.scope)
  const provider = one(implementation.arguments, 'One provider callback.')
  assert.ok(ts.isArrowFunction(provider))

  const exporter = activation('Exporter')
  const register = exporter.call.expression
  assert.ok(ts.isPropertyAccessExpression(register) && register.name.text === 'get')
  const registry = register.expression
  assert.ok(ts.isCallExpression(registry))
  scopeCall(registry, 'use', exporter.scope)
  same(registry.arguments[0], exportedBinding(source, 'Http').name)
  const [key, handler] = exporter.call.arguments
  assert.ok(ts.isStringLiteral(key) && key.text === '/report' && ts.isArrowFunction(handler))
  const invocation = handler.body
  assert.ok(ts.isCallExpression(invocation) && ts.isPropertyAccessExpression(invocation.expression))
  assert.equal(invocation.expression.name.text, property.name.text)
  const facade = invocation.expression.expression
  assert.ok(ts.isCallExpression(facade))
  scopeCall(facade, 'use', handler.parameters[1].name)
  same(facade.arguments[0], notes)
  return {
    store,
    notes: exportedBinding(source, 'Notes').initializer,
    implementation,
    provider,
    invocation,
  }
}

function providerCommand(target, observed, anchor, word) {
  const { child, operation } = target
  return [
    'source-mark-provider-fork',
    child.parent,
    child.work,
    child.call,
    operation.parent,
    operation.work,
    operation.service,
    operation.generation,
    observed.site,
    observed.path,
    anchor.parent,
    anchor.site,
    anchor.path,
    ...authorityWire(word),
  ].join(' ')
}

function boundEpisode(trace, generation, actor, lane, realm) {
  const begin = one(
    trace.filter((row) => row.kind === 'begin' && row.generation === generation),
    'One physical begin for the captured generation.',
  )
  const root = one(
    trace.filter((row) => row.kind === 'root' && row.instance === begin.instance),
    'One installation of that generation.',
  )
  assert.deepEqual([root.component, root.realm], [actor, realm])
  const provision = one(
    trace.filter(
      (row) => row.kind === 'provide' && row.generation === generation && row.service === lane,
    ),
    'The exact generation provided the invoked service.',
  )
  return { begin, provision }
}

function acknowledgedChain(trace, request, provider, child) {
  const position = (filter) => trace.indexOf(one(trace.filter(filter), 'Unique invocation receipt.'))
  const ack = (call) => position((row) => row.kind === 'ack' && row.call === call)
  const action = (call, kind, ticket) =>
    position(
      (row) =>
        row.kind === 'invocation' &&
        row.call === call &&
        row.action.kind === kind &&
        (ticket === undefined || row.action.ticket === ticket),
    )
  const childAck = ack(child.call)
  const providerAck = ack(provider.call)
  const sequence = [
    trace.indexOf(request),
    trace.indexOf(provider),
    trace.indexOf(child),
    action(child.call, 'scope-closed'),
    childAck,
    action(provider.call, 'operation-finish', child.work),
    providerAck,
    action(request.call, 'operation-finish', provider.work),
    ack(request.call),
  ]
  assert.ok(sequence.every((value, index) => index === 0 || sequence[index - 1] < value))
  return { childAck, providerAck }
}

export function verifyProviderSourceHttp(replay, inspectAsyncProviderSourcePaths, chronologicalReplay) {
  const observation = readProviderSourceHttpObservation()
  const { program, source, calls } = checkedForkSource(fixture, observation)
  const authored = authoredEntries(program, source)
  const imported = inspectAsyncProviderSourcePaths(program, source, {
    component: 'Store',
    provision: 0,
    member: 'read',
  })
  assert.equal(imported.status, 'candidate', JSON.stringify(imported))
  assert.equal(imported.paths.length, 2)
  const site = siteWire(source, authored.implementation)
  const candidates = imported.paths.map((claim) => {
    assert.equal(claim.profile, 'cordis-provider-async-source-v1')
    assert.equal(claim.sourceSha256, observation.sourceSha256)
    assert.equal(claim.componentExport, 'Store')
    assert.equal(claim.provisionCount, 1)
    assert.deepEqual([claim.provider.ordinal, claim.provider.member], [0, 'read'])
    checkOccurrence(source, authored.store.factory, claim.component)
    checkOccurrence(source, authored.store.task, claim.activation)
    checkOccurrence(source, authored.store.call, claim.provider.at)
    checkOccurrence(source, authored.notes, claim.provider.service)
    checkOccurrence(source, authored.implementation, claim.provider.implementation)
    checkOccurrence(source, authored.provider, claim.provider.callback)
    checkOccurrence(source, authored.provider.parameters[0], claim.provider.scopeParameter)
    return { claim, path: candidatePath(source, calls, claim) }
  })

  const {
    trace,
    chronology,
    runs,
    actor,
    lane,
    realm,
    httpActor,
    httpLane,
    storageActor,
    storageLane,
  } = observation.result
  assert.deepEqual(
    runs.map(({ hold }) => hold),
    [true, false],
  )
  assert.equal(observation.hits.length, runs.length)
  const forks = runs.map(({ hold, start, end }) => {
    const events = trace.slice(start, end)
    const { selected: request } = captureSelectedInvocation(events, httpActor, httpLane, realm)
    const operation = one(
      events.filter((row) => row.kind === 'provider-call' && row.parent === request.call),
      'One real provider invocation below the selected HTTP request.',
    )
    assert.equal(operation.service, lane)
    assert.ok(request.pins.includes(operation.generation))
    const { begin, provision } = boundEpisode(trace, operation.generation, actor, lane, realm)
    assert.ok(trace.indexOf(provision) < trace.indexOf(operation))
    const [, storage] = one(
      begin.view.filter(([service]) => service === storageLane),
      'Captured SQLite provider.',
    )
    boundEpisode(trace, storage, storageActor, storageLane, realm)
    assert.ok(operation.pins.includes(storage) && !request.pins.includes(storage))
    const child = one(
      events.filter((row) => row.kind === 'local-scope' && row.parent === operation.call),
      'One real local child of the provider operation.',
    )
    const hit = one(
      observation.hits.filter(({ event }) => event.parent === operation.call),
      'One independent runtime-recorder observation for the provider.',
    )
    const { kind, parent, work, call } = child
    assert.deepEqual(hit.event, { kind, parent, work, call })
    const frames = observedCalls(source, calls, hit.points)
    assert.equal(frames.at(-1), authored.invocation, 'Actual HTTP provider method call site.')
    const providerFrames = frames.slice(0, -1)
    const callbackStart = authored.provider.body.getStart(source)
    assert.ok(
      providerFrames.length &&
        providerFrames.every(
          (frame) => callbackStart <= frame.getStart(source) && frame.end <= authored.provider.body.end,
        ),
    )
    const path = observedPath(source, providerFrames)
    const candidate = one(
      candidates.filter((item) => item.path === path),
      'Exact provider helper path.',
    )
    assert.deepEqual(
      candidate.claim.guards.map(({ outcome }) => outcome),
      [hold],
    )

    const { childAck, providerAck } = acknowledgedChain(trace, request, operation, child)
    const release = trace.findIndex((row) => row.kind === 'undo' && row.generation === storage)
    assert.ok(release > providerAck, 'The SQLite handle remains owned until the provider drains.')
    const target = {
      child,
      operation,
      fork: trace.indexOf(child),
      selected: { owner: operation.generation, registry: operation.generation, registration: 0 },
    }
    const observed = { site, path }
    const anchor = { parent: operation.call, site, path: candidate.path }
    return { ...candidate, target, observed, anchor, request, storage, childAck }
  })
  assert.notEqual(forks[0].target.operation.generation, forks[1].target.operation.generation)
  assert.notEqual(forks[0].storage, forks[1].storage)
  assert.deepEqual(forks[0].claim.provider, forks[1].claim.provider)
  assert.notEqual(forks[0].path, forks[1].path)

  const prefix = (until) =>
    trace.slice(0, until).map((event) => ({ command: wireDirectLifecycle(event) }))
  const probes = new Map()
  const marked = forks.map(({ target, observed, anchor, claim, childAck }, index) => {
    const other = forks[1 - index]
    const { operation, child } = target
    const word = claim.word
    const wire = (changed, expected = anchor) => providerCommand(changed, observed, expected, word)
    checkReplay(
      replay,
      [...prefix(target.fork), { command: forkWire(child, target.selected, word) }],
      'ordinary source-fork origin on a provider invocation',
    )
    probes.set(target.fork, [
      [
        'substitute the other provider helper path under the exact same operation',
        wire(target, { ...anchor, path: other.path }),
      ],
      [
        'substitute the storage dependency lane for the invoked provider lane',
        wire({ ...target, operation: { ...operation, service: storageLane } }),
      ],
      [
        'substitute the generation of the other real provider',
        wire({ ...target, operation: { ...operation, generation: other.target.operation.generation } }),
      ],
      [
        'substitute the outer HTTP call of the other provider invocation',
        wire({ ...target, operation: { ...operation, parent: other.request.call } }),
      ],
    ])
    probes.set(childAck, [
      [
        'finish a provider work item after local closure but before physical acknowledgment',
        ['invocation', operation.call, 'operation-finish', child.work].join(' '),
      ],
    ])
    return { target, claim, command: wire(target) }
  })

  const original = forks[0]
  const { target } = original
  const nextChild = {
    parent: target.child.call,
    work: 0,
    call: 1 + Math.max(...trace.map((event) => event.call ?? 0)),
  }
  const afterFork = target.fork + 1
  checkReplay(
    replay,
    [...prefix(afterFork), { command: forkWire(nextChild, target.selected, original.claim.word) }],
    'ordinary source-fork can open work in a local descendant with the same synthetic origin',
  )
  probes.set(afterFork, [
    [
      'substitute a local descendant for an actual provider call with the same synthetic origin',
      providerCommand(
        {
          child: nextChild,
          operation: { ...target.operation, parent: target.operation.call, work: target.child.work },
        },
        original.observed,
        { ...original.anchor, parent: nextChild.parent },
        original.claim.word,
      ),
    ],
  ])
  const { child: oldChild } = original.target
  const early = chronology.findIndex(
    ({ kind, event }) => kind === 'lifecycle' && event.kind === 'ack' && event.call === oldChild.call,
  )
  const cleanup = one(
    chronology.filter(
      ({ kind, event }) =>
        kind === 'lifecycle' && event.kind === 'clean' && event.generation === original.storage,
    ),
    'One actual SQLite cleanup after acknowledgment.',
  )
  assert.ok(early >= 0 && early < chronology.indexOf(cleanup))
  const tape = chronology.map((row) => ({ command: wireChronological(row) }))
  tape.push({ command: 'joint-complete' })
  checkReplay(chronologicalReplay, tape, 'provider replacement chronology')
  checkReplay(
    chronologicalReplay,
    [
      ...tape.slice(0, early),
      {
        command: wireChronological(cleanup),
        probe: 'clean SQLite while the provider child still holds it',
      },
      ...tape.slice(early),
    ],
    'provider replacement chronology with premature SQLite cleanup',
  )
  return {
    ...verifySourceForkReceipts(replay, trace, marked, probes),
    chronologicalReceipts: chronology.length,
    chronologicalRefusals: 1,
  }
}
