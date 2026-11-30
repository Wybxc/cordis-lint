import assert from 'node:assert/strict'
import { spawnSync } from 'node:child_process'
import { createHash } from 'node:crypto'
import { existsSync, readFileSync, realpathSync, writeFileSync } from 'node:fs'
import { relative, resolve } from 'node:path'
import { parseArgs } from 'node:util'
import { fileURLToPath } from 'node:url'
import ts from 'typescript'
import {
  analyzeEffectsSource,
  auditJellyCoverage,
  inspectJellyProject,
  inspectMulticastCoverage,
  refineMulticasts,
} from '../../packages/eslint-plugin-cordis/lib/analyzer/index.js'
import { analyzeJelly } from '../../packages/eslint-plugin-cordis/lib/analyzer/jelly-engine.js'
import { parseProject } from '../../packages/eslint-plugin-cordis/lib/analyzer/project.js'

const root = realpathSync(fileURLToPath(new URL('../../', import.meta.url)))
const authored = 'examples/agent-harness/app.ts'
const domain = 'examples/agent-harness/domain.ts'
const fixture = 'evaluation/jelly-lifecycle/agent-multicast-entry.mjs'
const inputHash = 'd7123377e606af03b35e364b00c137544da54d8d1a9f658089d3997175062070'
const domainHash = '285484d24adcba3ac9ebfc9ebbbc2e59aadf5116b6f37821828e932d10627178'
const config = resolve(root, 'examples/agent-harness/tsconfig.json')
const hash = (bytes) => createHash('sha256').update(bytes).digest('hex')
const local = (span) => ({ ...span, file: relative(root, span.file) })
const same = (a, b) =>
  a?.file === b.file && a.start === b.start && a.end === b.end && a.sha256 === b.sha256

function one(rows, predicate, label) {
  const matches = rows.filter(predicate)
  assert.equal(matches.length, 1, label)
  return matches[0]
}

function subjects(source, business) {
  assert.equal(hash(source.text), inputHash, 'The authored Agent Harness input is pinned.')
  const file = realpathSync(source.fileName)
  const span = (node) => ({ file, sha256: inputHash, start: node.getStart(source), end: node.end })
  const bindings = new Map()
  const calls = []
  function visit(node) {
    if (ts.isVariableDeclaration(node) && ts.isIdentifier(node.name))
      bindings.set(node.name.text, node.initializer)
    if (ts.isCallExpression(node)) calls.push(node)
    ts.forEachChild(node, visit)
  }
  visit(source)

  function within(node, expression) {
    return one(
      calls,
      (call) =>
        node.pos <= call.pos && call.end <= node.end && call.expression.getText(source) === expression,
      expression,
    )
  }
  function checkedProjection(name, phase) {
    const projection = bindings.get(name)
    assert.ok(ts.isCallExpression(projection))
    assert.equal(projection.expression.getText(source), 'select')
    assert.equal(projection.arguments[0].getText(source), 'Tools')
    const rights = projection.arguments[1]
    assert.ok(ts.isObjectLiteralExpression(rights))
    assert.equal(rights.properties.length, 1)
    const [right] = rights.properties
    assert.ok(ts.isPropertyAssignment(right))
    assert.equal(right.name.getText(source), phase)
    assert.ok(ts.isArrayLiteralExpression(right.initializer))
    assert.deepEqual(
      right.initializer.elements.map((member) => member.text),
      ['completed'],
    )
    return span(projection)
  }
  const service = bindings.get('Tools')
  assert.ok(ts.isCallExpression(service))
  const members = service.arguments[1]
  assert.ok(ts.isObjectLiteralExpression(members))
  const multicast = one(
    members.properties,
    (member) => member.name?.getText(source) === 'completed',
    'completed member',
  )
  assert.equal(multicast.initializer.expression.getText(source), 'multicast')

  const driver = bindings.get('Driver')
  const journal = bindings.get('JournalObserver')
  assert.ok(ts.isCallExpression(driver) && ts.isCallExpression(journal))
  const registerDriver = within(driver.arguments[1], 'ctx.use(Client).run')
  const driverEntry = registerDriver.arguments[0]
  assert.ok(ts.isArrowFunction(driverEntry))
  const scope = within(driverEntry, 'scope.withScope')
  const scopeEntry = scope.arguments[0]
  assert.ok(ts.isArrowFunction(scopeEntry))
  const emission = within(scopeEntry, 'turn.use(SessionPublish).completed')
  const relay = within(scopeEntry, 'performTurn')
  const port = relay.arguments[1]
  assert.ok(ts.isObjectLiteralExpression(port))
  const onComplete = one(
    port.properties,
    (node) => node.name?.getText(source) === 'complete',
    'Complete port callback',
  )
  assert.ok(
    ts.isMethodDeclaration(onComplete) &&
      onComplete.pos < emission.pos &&
      emission.end < onComplete.end,
  )
  const registration = within(journal.arguments[1], 'ctx.use(SessionSubscribe).completed')
  const handler = registration.arguments[0]
  assert.ok(ts.isArrowFunction(handler))

  assert.equal(hash(business.text), domainHash, 'The authored turn helper is pinned.')
  const turn = one(
    business.statements,
    (node) => ts.isFunctionDeclaration(node) && node.name?.text === 'performTurn',
    'Turn helper',
  )
  const businessFile = realpathSync(business.fileName)
  const operation = turn.body.statements.find(
    (node) =>
      ts.isExpressionStatement(node) &&
      node.expression.getText(business) === 'await port.complete(record)',
  )
  assert.ok(operation && ts.isAwaitExpression(operation.expression))
  const helperStart = turn.modifiers
    .find(({ kind }) => kind === ts.SyntaxKind.AsyncKeyword)
    .getStart(business)

  return {
    relay: span(relay),
    onComplete: span(onComplete),
    relayEntry: { file: businessFile, sha256: domainHash, start: helperStart, end: turn.end },
    portCall: {
      file: businessFile,
      sha256: domainHash,
      start: operation.expression.expression.getStart(business),
      end: operation.expression.expression.end,
    },
    service: span(service),
    publisher: span(driver),
    publisherEntry: span(driverEntry),
    publisherRegistration: span(registerDriver),
    publishProjection: checkedProjection('SessionPublish', 'invoke'),
    subscribeProjection: checkedProjection('SessionSubscribe', 'activate'),
    scope: span(scope),
    scopeEntry: span(scopeEntry),
    emission: span(emission),
    emissionUse: span(emission.expression.expression),
    observer: span(journal),
    registration: span(registration),
    registrationUse: span(registration.expression.expression),
    handler: span(handler),
  }
}

async function measure(run) {
  const start = performance.now()
  return { result: await run(), elapsedMs: Number((performance.now() - start).toFixed(1)) }
}

function observed(graph, site, handler) {
  const entry = one(graph, (row) => same(row.site, site), 'Expected one authored call observation.')
  assert.equal(entry.status, 'mapped')
  return entry.targets.some((target) => same(target, handler))
}

function runtimeOracle() {
  const result = spawnSync(process.execPath, [resolve(root, fixture)], {
    encoding: 'utf8',
    timeout: 30_000,
    maxBuffer: 4 * 1024 * 1024,
  })
  if (result.error) throw result.error
  assert.equal(result.status, 0, result.stderr)
  const summary = JSON.parse(result.stdout)
  const { routes, retirement, notices, audited } = summary
  assert.deepEqual(
    routes.map(({ admissions }) => admissions.length),
    [2, 1],
  )
  const [held, fresh] = routes
  assert.notEqual(held.publisher, held.subscriber)
  assert.equal(held.provider, fresh.provider)
  assert.equal(held.selected[0], fresh.selected[0])
  assert.ok(
    retirement.close < fresh.index &&
      fresh.index < retirement.ack &&
      retirement.ack < retirement.finish,
  )
  assert.deepEqual(
    notices.map(({ session }) => session),
    ['held', 'fresh'],
  )
  assert.deepEqual(
    audited.map(({ session }) => session),
    ['held'],
  )
  return summary
}

function equalMaskSourceControl(parsed, source, engine) {
  const declaration = "const SessionPublish = select(Tools, { invoke: ['completed'] })"
  const body = 'turn.use(SessionPublish).completed(record)'
  assert.ok(source.text.includes(declaration) && source.text.includes(body))
  const changed = source.text
    .replace(
      declaration,
      declaration + "\nconst EqualMaskPublisher = select(Tools, { invoke: ['completed'] })",
    )
    .replace(body, 'turn.use(EqualMaskPublisher).completed(record)')
  const host = ts.createCompilerHost(parsed.options)
  const read = host.readFile.bind(host)
  host.readFile = (file) => (file === source.fileName ? changed : read(file))
  const program = ts.createProgram({
    rootNames: parsed.fileNames,
    options: parsed.options,
    projectReferences: parsed.projectReferences,
    host,
  })
  assert.deepEqual(ts.getPreEmitDiagnostics(program), [])
  const alternative = inspectMulticastCoverage(program, source.fileName)
  assert.deepEqual(alternative.flows, [])
  assert.equal(alternative.multicasts.length, 1)
  const [decision] = refineMulticasts(
    alternative.multicasts,
    auditJellyCoverage(alternative.demands, engine),
  )
  assert.equal(decision.verdict, 'unknown')
  assert.equal(decision.missing, 'source')
  return {
    changed: 'use a same-mask invocation projection missing from the component grants',
    verdict: decision.verdict,
    missing: decision.missing,
  }
}

export async function compareAgentMulticast(engineDir, { candidateOutput } = {}) {
  const parsed = parseProject(config)
  const program = ts.createProgram({
    rootNames: parsed.fileNames,
    options: parsed.options,
    projectReferences: parsed.projectReferences,
  })
  assert.deepEqual(ts.getPreEmitDiagnostics(program), [])
  const source = program.getSourceFile(resolve(root, authored))
  assert.ok(source)
  const business = program.getSourceFile(resolve(root, domain))
  assert.ok(business)
  const expected = subjects(source, business)
  const { emission, registration, handler } = expected
  const registrationLine = source.getLineAndCharacterOfPosition(registration.start).line + 1

  const a = await measure(() => analyzeEffectsSource(program, source))
  const authoredObligations = a.result.obligations
    .filter(({ line }) => line === registrationLine)
    .map(({ check, verdict, line }) => ({ check, verdict, line }))
  assert.deepEqual(
    authoredObligations.map(({ check, verdict }) => [check, verdict]),
    ['scope-lifetime', 'managed-effects', 'bounded-effects'].map((check) => [check, 'unknown']),
  )
  assert.ok(a.result.obligations.every(({ kind }) => kind !== 'multicast-routing'))

  const b = await measure(() =>
    analyzeJelly({
      engineDir,
      baseDir: root,
      projectConfig: config,
      entries: [fixture],
      queries: [emission, registration],
      timeoutSeconds: 90,
    }),
  )
  const c = await measure(() =>
    inspectJellyProject(config, {
      engineDir,
      baseDir: root,
      entry: fixture,
      multicast: true,
      timeoutSeconds: 90,
    }),
  )
  if (candidateOutput) writeFileSync(candidateOutput, JSON.stringify(c.result, null, 2) + '\n')
  const { engine } = c.result
  assert.deepEqual(engine.engine, b.result.engine)
  assert.equal(engine.diagnostics.incomplete, false)
  assert.equal(b.result.diagnostics.incomplete, false)
  assert.equal(observed(b.result.raw, emission, handler), false)
  assert.equal(observed(b.result.raw, registration, handler), true)
  assert.equal(observed(engine.raw, emission, handler), false)
  assert.equal(observed(engine.augmented, emission, handler), true)

  const row = one(
    engine.multicastDeliveries,
    (delivery) => same(delivery.site, emission),
    'Projected delivery',
  )
  assert.equal(row.status, 'flowed')
  assert.ok(same(row.service, expected.service))
  assert.ok(same(row.publisher.projection, expected.publishProjection))
  assert.ok(same(row.publisher.use, expected.emissionUse))
  assert.ok(same(row.publisher.root.component, expected.publisher))
  assert.ok(same(row.publisher.root.site, expected.publisherRegistration))
  assert.ok(same(row.publisher.root.entry, expected.publisherEntry))
  assert.equal(row.publisher.scopes.length, 1)
  assert.ok(same(row.publisher.scopes[0].site, expected.scope))
  assert.ok(same(row.publisher.scopes[0].entry, expected.scopeEntry))
  assert.ok(same(row.publisher.context, expected.onComplete))
  assert.ok(same(row.publisher.port.call, expected.relay))
  assert.ok(same(row.publisher.port.helper, expected.relayEntry))
  assert.ok(same(row.publisher.port.methodCall, expected.portCall))
  const observer = one(row.registrations, ({ site }) => same(site, registration), 'Authored observer')
  assert.ok(same(observer.component, expected.observer))
  assert.ok(same(observer.projection, expected.subscribeProjection))
  assert.ok(same(observer.use, expected.registrationUse))
  assert.ok(same(observer.entry, handler))
  assert.equal(observer.status, 'flowed')
  assert.equal(observer.deliveryStatus, 'flowed')

  const grounds = inspectMulticastCoverage(program, resolve(root, authored))
  const refine = (graph) =>
    refineMulticasts(grounds.multicasts, auditJellyCoverage(grounds.demands, graph))
  const d = await measure(() => refine(engine))
  const selected = one(d.result, ({ source }) => same(source.site, emission), 'Authored refinement')
  assert.equal(selected.verdict, 'verified')
  assert.equal(selected.conditionalOn, 'runtime-admits-exact-multicast-listeners')
  for (const [site, role] of [
    [registration, 'multicast-registration'],
    [emission, 'multicast-dispatch'],
  ]) {
    one(
      selected.slots,
      ({ demand, status }) =>
        status === 'covered' &&
        demand.relation === role &&
        same(demand.site, site) &&
        same(demand.evidence.target, handler),
      role,
    )
  }
  assert.deepEqual(
    one(c.result.multicast, ({ source }) => same(source.site, emission), 'Production refinement'),
    selected,
  )

  const withObserver = (replacement) => ({
    ...row,
    registrations: row.registrations.map((listener) =>
      listener === observer ? replacement : listener,
    ),
  })
  const controls = [
    [
      'retain raw calls and omit the typed delivery',
      {
        modeledCalls: engine.modeledCalls.filter(
          ({ kind, site }) => kind !== 'multicast-dispatch' || !same(site, emission),
        ),
      },
    ],
    [
      'substitute the activation projection for invocation',
      {
        delivery: { ...row, publisher: { ...row.publisher, projection: expected.subscribeProjection } },
      },
    ],
    [
      'substitute the invocation projection for activation',
      { delivery: withObserver({ ...observer, projection: expected.publishProjection }) },
    ],
    [
      'relay through a different child entry',
      {
        delivery: {
          ...row,
          publisher: {
            ...row.publisher,
            scopes: [{ site: expected.scope, entry: expected.publisherEntry }],
          },
        },
      },
    ],
    [
      'substitute the helper relay for the exact port call',
      {
        delivery: {
          ...row,
          publisher: {
            ...row.publisher,
            port: { ...row.publisher.port, methodCall: expected.relay },
          },
        },
      },
    ],
    [
      'replace the listener callback',
      { delivery: withObserver({ ...observer, entry: expected.publisherEntry }) },
    ],
  ].map(([changed, mutations]) => {
    const { delivery, ...graph } = mutations
    const mutant = {
      ...engine,
      ...graph,
      ...(delivery && {
        multicastDeliveries: engine.multicastDeliveries.map((candidate) =>
          candidate === row ? delivery : candidate,
        ),
      }),
    }
    assert.equal(observed(mutant.augmented, emission, handler), true)
    const decision = one(refine(mutant), ({ source }) => same(source.site, emission), changed)
    assert.equal(decision.verdict, 'unknown', changed)
    return { changed, verdict: decision.verdict, missing: decision.missing }
  })

  return {
    schema: 1,
    node: process.version,
    typescript: ts.version,
    jelly: engine.engine,
    analysisEntry: fixture,
    inputDigests: Object.fromEntries(
      [
        authored,
        'examples/agent-harness/domain.ts',
        fixture,
        'packages/cordis-safe/lib/effects/runtime.js',
      ].map((file) => [file, hash(readFileSync(resolve(root, file)))]),
    ),
    emission: local(emission),
    registration: local(registration),
    A: { multicast: 'not-analyzed', authoredObligations, elapsedMs: a.elapsedMs },
    B: { incoming: 0, passiveRegistration: 1, verdict: 'unknown', elapsedMs: b.elapsedMs },
    C: { incoming: 1, verdict: 'unknown', elapsedMs: c.elapsedMs },
    D: {
      verdict: selected.verdict,
      conditionalOn: selected.conditionalOn,
      assumptions: selected.assumptions,
      slots: selected.slots.map(({ demand, status }) => ({ role: demand.relation, status })),
      elapsedMs: d.elapsedMs,
    },
    controls,
    sourceControl: equalMaskSourceControl(parsed, source, engine),
    runtimeOracle: runtimeOracle(),
  }
}

const script = fileURLToPath(import.meta.url)
if (process.argv[1] && existsSync(process.argv[1]) && realpathSync(process.argv[1]) === script) {
  const { values } = parseArgs({
    options: {
      jelly: { type: 'string' },
      output: { type: 'string' },
      'candidate-output': { type: 'string' },
    },
  })
  assert.ok(values.jelly, 'Pass --jelly /path/to/the/pinned/checkout.')
  const report = await compareAgentMulticast(resolve(values.jelly), {
    candidateOutput: values['candidate-output'],
  })
  const result = JSON.stringify(report, null, 2) + '\n'
  if (values.output) writeFileSync(values.output, result)
  else process.stdout.write(result)
}
