import assert from 'node:assert/strict'
import { createHash } from 'node:crypto'
import { once } from 'node:events'
import {
  mkdirSync,
  mkdtempSync,
  readFileSync,
  realpathSync,
  rmSync,
  symlinkSync,
  writeFileSync,
} from 'node:fs'
import { createServer } from 'node:http'
import { tmpdir } from 'node:os'
import { dirname, join } from 'node:path'
import { fileURLToPath, pathToFileURL } from 'node:url'
import ts from 'typescript'
import { wireDirectLifecycle } from './direct-lifecycle.mjs'

const workspace = fileURLToPath(new URL('../../', import.meta.url))
const trustedEvidence = new WeakMap()
const selectors = Object.freeze({
  Exporter: Object.freeze({ pathname: '/report' }),
  Health: Object.freeze({ pathname: '/health' }),
})

function one(items, reason) {
  assert.equal(items.length, 1, reason)
  return items[0]
}

const digest = (bytes) => createHash('sha256').update(bytes).digest('hex')

function occurrence(source, node) {
  const offset = node.getStart(source)
  const { line, character } = source.getLineAndCharacterOfPosition(offset)
  return { file: source.fileName, offset, line: line + 1, column: character + 1 }
}

function fixtureExport(source, name) {
  const declarations = source.statements.flatMap((statement) =>
    ts.isVariableStatement(statement) &&
    statement.modifiers?.some(({ kind }) => kind === ts.SyntaxKind.ExportKeyword)
      ? statement.declarationList.declarations.filter(
          (declaration) => ts.isIdentifier(declaration.name) && declaration.name.text === name,
        )
      : [],
  )
  return one(declarations, 'One definition for each fixture export.')
}

function authenticateRegistration(program, source, name, claim, expected) {
  assert.equal(claim.profile, 'cordis-async-source-v1')
  assert.deepEqual(claim, expected, 'Source evidence differs from re-lowering the compiled source.')
  assert.equal(claim.componentExport, name)
  assert.equal(claim.registration.ordinal, 0)
  assert.equal(claim.registrationCount, 1)

  const factory = fixtureExport(source, name).initializer
  assert.ok(factory && ts.isCallExpression(factory))
  assert.deepEqual(claim.component, occurrence(source, factory))
  const activation = factory.arguments[1]
  assert.ok(ts.isArrowFunction(activation) && ts.isBlock(activation.body))
  assert.deepEqual(claim.activation, occurrence(source, activation))

  const statement = one(activation.body.statements, 'A fixture actor owns one registration.')
  assert.ok(ts.isExpressionStatement(statement) && ts.isCallExpression(statement.expression))
  const registration = statement.expression
  assert.deepEqual(claim.registration.at, occurrence(source, registration))
  const member = registration.expression
  assert.ok(ts.isPropertyAccessExpression(member) && ts.isCallExpression(member.expression))
  assert.equal(member.name.text, 'get')
  assert.equal(claim.registration.member, member.name.text)
  assert.equal(registration.arguments.length, 2)
  const [pathname, handler] = registration.arguments
  assert.ok(ts.isStringLiteral(pathname) && ts.isArrowFunction(handler))
  assert.equal(pathname.text, selectors[name].pathname)
  assert.deepEqual(claim.registration.handler, occurrence(source, handler))
  assert.deepEqual(claim.registration.scopeParameter, occurrence(source, handler.parameters[1]))

  function exactCall(node) {
    if (ts.isCallExpression(node) && node.getStart(source) === claim.site.offset) return node
    return ts.forEachChild(node, exactCall)
  }
  const site = exactCall(handler.body)
  assert.ok(site, 'The lowered site must identify an actual call in the registered handler.')
  assert.deepEqual(claim.site, occurrence(source, site))
  assert.deepEqual(claim.helpers, [])

  const service = fixtureExport(source, 'Http')
  const checker = program.getTypeChecker()
  assert.equal(
    checker.getSymbolAtLocation(member.expression.arguments[0]),
    checker.getSymbolAtLocation(service.name),
    'The registered protocol must be the exact exported Http reference.',
  )
  assert.deepEqual(claim.registration.service, occurrence(source, service.initializer))
}

async function compileFixture(folder, api, inspectAsyncSourceWitness) {
  const entry = join(folder, 'app.ts')
  const fixture = readFileSync(new URL('./fixtures/async-source-http.ts', import.meta.url))
  const outDir = join(folder, 'output')
  writeFileSync(entry, fixture, { flag: 'wx' })
  writeFileSync(join(folder, 'package.json'), '{"type":"module"}\n', { flag: 'wx' })
  symlinkSync(join(workspace, 'node_modules'), join(folder, 'node_modules'), 'junction')
  const compilerOptions = {
    module: ts.ModuleKind.NodeNext,
    target: ts.ScriptTarget.ES2022,
    lib: ['lib.es2024.d.ts'],
    rootDir: folder,
    outDir,
    strict: true,
    types: ['node'],
    noEmitOnError: true,
  }
  const program = ts.createProgram([entry], compilerOptions)
  const source = program.getSourceFile(entry)
  assert.ok(source)
  const sourceSha256 = digest(fixture)
  assert.equal(digest(source.text), sourceSha256)
  assert.equal(digest(readFileSync(entry)), sourceSha256)
  assert.deepEqual(
    ts.getPreEmitDiagnostics(program).map(({ code, messageText }) => [code, messageText]),
    [],
  )
  assert.deepEqual(
    ts.preProcessFile(source.text).importedFiles.map(({ fileName }) => fileName),
    ['node:sqlite', 'cordis-safe'],
  )
  const declaration = ts.resolveModuleName('cordis-safe', entry, compilerOptions, ts.sys).resolvedModule
  assert.equal(
    realpathSync(declaration.resolvedFileName),
    realpathSync(join(workspace, 'packages/cordis-safe/lib/index.d.ts')),
  )

  const outputs = []
  const result = program.emit(undefined, (filename, data) => {
    mkdirSync(dirname(filename), { recursive: true })
    writeFileSync(filename, data, { flag: 'wx' })
    outputs.push({ filename, digest: digest(data) })
  })
  assert.equal(result.emitSkipped, false)
  const js = one(outputs, 'Exactly one emitted JavaScript module.')
  assert.equal(js.filename, join(outDir, 'app.js'))
  assert.equal(digest(readFileSync(js.filename)), js.digest)
  const loaded = await import(pathToFileURL(js.filename).href)
  assert.equal(digest(readFileSync(js.filename)), js.digest)
  assert.equal(
    loaded.runtimeIdentity,
    api.createLifecycleRuntime,
    'The running runtime must be shared.',
  )

  const probe = (component) => {
    const result = inspectAsyncSourceWitness(program, source, { component, registration: 0 })
    assert.equal(result.status, 'candidate', JSON.stringify(result))
    return result.evidence
  }
  const authenticate = (claim, name) => {
    assert.equal(claim.sourceSha256, sourceSha256, 'Source digest must match the compiled bytes.')
    authenticateRegistration(program, source, name, claim, probe(name))
    return claim
  }
  const report = authenticate(probe('Exporter'), 'Exporter')
  const health = authenticate(probe('Health'), 'Health')
  assert.notDeepEqual(report.site, health.site)
  assert.throws(
    () => authenticate({ ...report, site: health.site }, 'Exporter'),
    /Source evidence differs/,
  )
  assert.throws(
    () => authenticate({ ...report, sourceSha256: '0'.repeat(64) }, 'Exporter'),
    /Source digest must match/,
  )
  return { loaded, report, health, sourceSha256, emittedSha256: js.digest }
}

async function listen(get) {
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

function captureInvocation(events, actor, lane, realm) {
  const selected = one(
    events.filter(({ kind }) => kind === 'call'),
    'One actual dispatched invocation between request checkpoints.',
  )
  const routed = one(
    events.filter(({ kind, request }) => kind === 'route' && request === selected.request),
    'One physical dispatch on the selected request ID.',
  )
  assert.equal(routed.service, lane)
  assert.equal(routed.realm, realm)
  assert.equal(routed.mode, 'selection')
  assert.equal(routed.result, 'value')
  assert.equal(routed.generation, selected.registry)
  const selection = one(
    events.filter(({ kind, request }) => kind === 'select' && request === selected.request),
    'One registration selection on the selected request ID.',
  )
  assert.equal(selection.result, 'value')
  assert.deepEqual(selection.registrations, [selected.registration])
  const child = one(
    events.filter(({ kind, parent }) => kind === 'local-scope' && parent === selected.call),
    'One actual parent-born child between request checkpoints.',
  )
  return { actor, selected, selection, child }
}

function physicalInvocation(trace, captured, lane) {
  const { actor, selected, selection, child } = captured
  const root = one(
    trace.filter((row) => row.kind === 'root' && row.component === actor),
    'One actual installed root for the exported component identity.',
  )
  const begin = one(
    trace.filter(({ kind, generation }) => kind === 'begin' && generation === selected.owner),
    'One physical generation for the actual selected callback owner.',
  )
  assert.equal(begin.instance, root.instance)
  const registry = one(
    trace.filter(
      ({ kind, generation, resource }) =>
        kind === 'own' && generation === selected.owner && resource === 'registry',
    ),
    'The source ordinal must exhaust the owner generation registry registrations.',
  )
  assert.equal(registry.token, selected.registration)
  assert.equal(registry.position, selection.position)
  assert.deepEqual(registry.binding, [lane, selected.registry])
  assert.ok(selected.pins.includes(selected.owner))
  assert.ok(selected.pins.includes(selected.registry))

  const find = (predicate, reason) => one(trace.filter(predicate), reason)
  const action = (call, kind) =>
    find(
      (event) => event.kind === 'invocation' && event.call === call && event.action.kind === kind,
      'Exactly one invocation ' + kind + ' receipt.',
    )
  const ack = (call) =>
    trace.indexOf(
      find((event) => event.kind === 'ack' && event.call === call, 'Exactly one physical Ack.'),
    )
  const fork = trace.indexOf(child)
  const localClosed = trace.indexOf(action(child.call, 'scope-closed'))
  const childAck = ack(child.call)
  const parentFinished = trace.indexOf(
    find(
      (event) =>
        event.kind === 'invocation' &&
        event.call === selected.call &&
        event.action.kind === 'operation-finish' &&
        event.action.ticket === child.work,
      'Exactly one finish for this work ticket in the parent.',
    ),
  )
  const parentClosed = trace.indexOf(action(selected.call, 'scope-closed'))
  const parentAck = ack(selected.call)
  assert.ok(trace.indexOf(selected) < fork && fork < localClosed && localClosed < childAck)
  assert.ok(childAck < parentFinished && parentFinished < parentClosed && parentClosed < parentAck)
  return { ...captured, begin, fork, childAck, parentAck }
}

async function exercise(api, prepared, folder) {
  const { loaded, report, health } = prepared
  const { Tenant, Http, Notes, Exporter, Health, Router, Store, entered, release } = loaded
  const options = { realm: Tenant }
  const roots = [Router, Store, Exporter, Health].map((component) => ({ ...options, component }))
  const runtime = api.createLifecycleRuntime({ roots, traceLifecycle: true })
  const http = await listen((pathname) => runtime.bind(Http, options).get(pathname, null))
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

    healthRequest = http.get(selectors.Health.pathname)
    await Promise.race([
      loaded.healthEntered.promise,
      healthRequest.then(() => assert.fail('Health returned before its owned child entered.')),
    ])
    const healthCapture = captureInvocation(checkpoint(), placement(Health), lane, realm)
    reportRequest = http.get(selectors.Exporter.pathname)
    assert.equal(await Promise.race([entered.promise, reportRequest]), 'sealed SQLite export')
    const reportCapture = captureInvocation(checkpoint(), placement(Exporter), lane, realm)

    // Two real registered owners are concurrently live on the same routing lane.
    assert.equal(reportCapture.selected.registry, healthCapture.selected.registry)
    assert.notEqual(reportCapture.selected.registration, healthCapture.selected.registration)
    restarting = runtime.restart(store)
    assert.deepEqual(await http.get(selectors.Exporter.pathname), [404, 'absent'])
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

    const exporter = physicalInvocation(trace, reportCapture, lane)
    const sibling = physicalInvocation(trace, healthCapture, lane)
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
  const folder = mkdtempSync(join(tmpdir(), 'cordis-async-source-http-'))
  try {
    const prepared = await compileFixture(folder, api, inspectAsyncSourceWitness)
    const physical = await exercise(api, prepared, folder)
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

function forkWire({ parent, work, call }, { owner, registry, registration }, { receiver, bindings }) {
  const words = bindings.map(({ kind, target, source }) => {
    assert.ok(kind === 'alias' || kind === 'with-scope')
    return (kind === 'alias' ? 'a:' : 'm:') + target + ':' + source
  })
  return [
    'source-fork',
    parent,
    work,
    call,
    owner,
    registry,
    registration,
    receiver,
    words.join(',') || '-',
  ].join(' ')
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
  const commands = trace.map(wireDirectLifecycle)
  commands[fork] = forkWire(child, selected, word)
  commands[sibling.target.fork] = forkWire(siblingChild, siblingSelection, sibling.claim.word)
  commands.push('joint-complete')
  assert.equal(trace[paused]?.kind, 'invocation')
  assert.equal(trace[paused].call, child.call)
  assert.equal(trace[paused].action.kind, 'call-start')

  const [first, ...rest] = word.bindings
  assert.ok(first && first.source === 0)
  const invalidWord = { ...word, bindings: [{ ...first, source: first.target }, ...rest] }
  assert.equal(child.work, siblingChild.work)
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
      paused,
      [
        ['clean the held SQLite generation', 'clean ' + provider],
        ['declare completion with both real handlers still open', 'joint-complete'],
      ],
    ],
  ])
  const replayRows = (input) =>
    replay(input.join('\n') + '\n')
      .trimEnd()
      .split('\n')
      .map(JSON.parse)
  const checked = replayRows(commands)
  assert.equal(checked.length, commands.length)
  checked.forEach((row, index) =>
    assert.equal(
      row.accepted,
      true,
      'Joint source fork receipt ' + (index + 1) + ' ' + commands[index],
    ),
  )

  const injected = commands.flatMap((command, index) => [
    ...(probes.get(index) ?? []).map(([reason, wire]) => ({ reason, wire })),
    { wire: command },
  ])
  const checkedProbes = replayRows(injected.map(({ wire }) => wire))
  assert.equal(checkedProbes.length, injected.length)
  const accepted = checkedProbes.filter((row, index) => {
    const { reason, wire } = injected[index]
    assert.equal(row.accepted, reason === undefined, reason ?? wire)
    return reason === undefined
  })
  assert.deepEqual(accepted, checked)
  return { receipts: trace.length, forks: 2, rejectedProbes: injected.length - commands.length }
}
