import assert from 'node:assert/strict'
import { createHash } from 'node:crypto'
import { readFileSync, realpathSync } from 'node:fs'
import { fileURLToPath } from 'node:url'
import ts from 'typescript'
import {
  assertCorpusContinuationCapture,
  awaitedContinuationCases,
  continuationReuseReceipts,
} from './deployment-evidence.mjs'
import { joinContinuationExpressions } from './deployment-expressions.mjs'

const pins = {
  manifest: '3fcc6f8e0bf146c8ffbd1bc272d298ef2799a088d0316d61a5f34b1a9a142cd6',
  source: '8d3f656ddef9f23fada892fbbfec7256e9e7c13d023c3d8fd6b3295404fe3d62',
  helpers: '0eae9acf72194174dc65c8ca4f59f3efd2b6571429ffb7ca3b6f46794c3d6300',
}
const fixtureFile = realpathSync(fileURLToPath(new URL('continuations.ts', import.meta.url)))
const fixtureProject = realpathSync(fileURLToPath(new URL('tsconfig.json', import.meta.url)))
const synchronousCases = ['target-finally-masks-throw', 'target-loop-returns']
const rollback = 'target-registration-rolls-back'
const deploymentIds = [...awaitedContinuationCases, ...synchronousCases, rollback]
const digest = (data) => createHash('sha256').update(data).digest('hex')
const nameOf = (node) =>
  node && (ts.isIdentifier(node) || ts.isStringLiteral(node)) ? node.text : undefined

function exact(rows, predicate, reason) {
  const matches = rows.filter(predicate)
  assert.equal(matches.length, 1, reason)
  return matches[0]
}

function span(source, node) {
  const start = source.getLineAndCharacterOfPosition(node.getStart(source))
  const end = source.getLineAndCharacterOfPosition(node.getEnd())
  return {
    line: start.line + 1,
    column: start.character + 1,
    endLine: end.line + 1,
    endColumn: end.character + 1,
  }
}

function fields(object) {
  assert.ok(ts.isObjectLiteralExpression(object))
  const properties = new Map()
  for (const property of object.properties) {
    assert.ok(ts.isPropertyAssignment(property))
    const name = nameOf(property.name)
    assert.ok(name && !properties.has(name))
    properties.set(name, property.initializer)
  }
  return properties
}

function checkHarness(source) {
  const harness = exact(
    source.statements,
    (node) => ts.isFunctionDeclaration(node) && nameOf(node.name) === 'runContinuation',
    'one controlled deployment harness',
  )
  assert.deepEqual(
    harness.parameters.map(({ name }) => nameOf(name)),
    ['component', 'config', 'input', 'observe'],
  )
  const singleDeclaration = (statement) => {
    assert.ok(ts.isVariableStatement(statement))
    return exact(statement.declarationList.declarations, () => true, 'one harness binding')
  }
  const setup = harness.body.statements.slice(1, 5).map(singleDeclaration)
  assert.deepEqual(
    setup.map(({ name }) => nameOf(name)),
    ['runtime', 'provider', 'terminal', 'owner'],
  )
  const [create, ...install] = setup.map(({ initializer }) => initializer)
  assert.ok(ts.isCallExpression(create) && nameOf(create.expression) === 'createLifecycleRuntime')
  const roots = fields(create.arguments[0]).get('roots')
  const order = ['Provider', 'Terminal', 'component']
  assert.ok(roots && ts.isArrayLiteralExpression(roots))
  assert.deepEqual(roots.elements.map(nameOf), order)
  for (const [index, call] of install.entries()) {
    assert.ok(ts.isCallExpression(call) && call.expression.getText(source) === 'runtime.install')
    assert.equal(nameOf(call.arguments[0]), order[index])
  }
}

function sourceIndex(text) {
  const source = ts.createSourceFile(fixtureFile, text, ts.ScriptTarget.Latest, true, ts.ScriptKind.TS)
  checkHarness(source)
  const bindings = new Map()
  for (const node of source.statements) {
    if (!ts.isVariableStatement(node) || !(node.declarationList.flags & ts.NodeFlags.Const)) continue
    for (const declaration of node.declarationList.declarations) {
      const name = nameOf(declaration.name)
      if (!name) continue
      assert.ok(!bindings.has(name), 'unique top-level const ' + name)
      bindings.set(name, { declaration, node })
    }
  }
  const table = bindings.get('specimens')
  assert.ok(table && table.node.modifiers?.some(({ kind }) => kind === ts.SyntaxKind.ExportKeyword))
  return { source, bindings, specimens: fields(table.declaration.initializer) }
}

function exactSource(item, scope, { source, bindings, specimens }) {
  const id = item.id
  assert.equal(item.split, 'development', id)
  assert.equal(item.property, 'ordered-continuation', id)
  assert.equal(item.phase, 'handler', id)
  assert.equal(item.file, fixtureFile, id)
  assert.equal(item.project, fixtureProject, id)
  assert.equal(item.sourceDigest, pins.source, id)
  const binding = nameOf(specimens.get(id))
  const definition = bindings.get(binding)?.declaration
  const init = definition?.initializer
  assert.ok(init && ts.isCallExpression(init) && nameOf(init.expression) === 'defineComponent', id)
  assert.equal(init.arguments.length, 2, id)
  const [metadata, activation] = init.arguments
  const component = nameOf(fields(metadata).get('name'))
  assert.equal(component, id)
  assert.ok(ts.isArrowFunction(activation) && ts.isBlock(activation.body), id)
  const registration = exact(
    activation.body.statements,
    (statement) =>
      ts.isExpressionStatement(statement) &&
      ts.isCallExpression(statement.expression) &&
      ts.isPropertyAccessExpression(statement.expression.expression) &&
      statement.expression.expression.name.text === 'route',
    id + ' exact direct registration',
  ).expression
  const target = registration.expression.expression
  assert.ok(ts.isCallExpression(target) && target.expression.getText(source) === 'ctx.use', id)
  assert.equal(nameOf(target.arguments[0]), 'Flow', id)
  assert.equal(registration.arguments.length, 3, id)
  const [key, options, callback] = registration.arguments
  assert.ok(ts.isStringLiteral(key) && key.text === 'run')
  const config = fields(options)
  const orderKey = config.get('key')
  const priority = config.get('priority')
  assert.equal(config.size, 2, id)
  assert.ok(orderKey && ts.isStringLiteral(orderKey) && priority && ts.isNumericLiteral(priority), id)
  assert.ok(ts.isArrowFunction(callback), id)
  const text = source.getFullText()
  const anchor = text.indexOf(item.anchor.text)
  assert.ok(anchor >= 0 && anchor === text.lastIndexOf(item.anchor.text), id)
  assert.equal(anchor, callback.getStart(source), id + ' anchored callback')
  const callbackSpan = span(source, callback)
  assert.equal(item.position.line, callbackSpan.line, id)
  assert.ok(item.position.column === undefined || item.position.column === callbackSpan.column, id)
  if (scope) {
    assert.equal(scope.file, fixtureFile, id)
    for (const [key, value] of Object.entries(callbackSpan)) {
      assert.equal(scope[key], value, id + ' analyzer callback span ' + key)
    }
    assert.equal(scope.kind, 'direct-effects', id)
    assert.equal(scope.check, 'ordered-continuation', id)
    assert.equal(scope.phase, 'handler', id)
    assert.equal(scope.conditionalOn, 'admitted-invocation', id)
  }
  return {
    binding,
    component,
    registration: span(source, registration),
    callback: callbackSpan,
    routeKey: key.text,
    orderKey: orderKey.text,
    priority: Number(priority.text),
  }
}

function traceIndex(trace, kind, predicate = () => true) {
  return exact(
    trace.flatMap((event, index) => (event.kind === kind && predicate(event) ? [index] : [])),
    () => true,
    'exact ' + kind + ' event',
  )
}

function ordered(...positions) {
  assert.ok(
    positions.every((position, i) => i === 0 || positions[i - 1] < position),
    'unexpected deployment event order: ' + positions.join(', '),
  )
}

function episode(trace, root) {
  const installed = traceIndex(trace, 'root', (event) => event.instance === root.instance)
  const declaration = traceIndex(trace, 'declare', (event) => event.component === root.component)
  const begun = traceIndex(trace, 'begin', (event) => event.instance === root.instance)
  ordered(declaration, installed, begun)
  return { installed, begun, generation: trace[begun].generation, view: trace[begun].view }
}

/** Join events captured by the controlled runner. This is not a verifier for external traces. */
export function joinContinuationRun(observation, source) {
  const { id, input, result, receipts, trace } = observation
  const at = (kind, predicate) => traceIndex(trace, kind, predicate)
  const forGeneration = (kind, generation) => at(kind, (event) => event.generation === generation)
  const forCall = (kind, call) => at(kind, (event) => event.call === call)
  assert.ok(id === source.component && deploymentIds.includes(id), id)
  const awaits = awaitedContinuationCases.includes(id)
  assert.ok(input === 1 || (input === 0 && awaits), id)
  assert.deepEqual(receipts, continuationReuseReceipts(trace), id + ' recorded receipts')
  const roots = trace.filter(({ kind }) => kind === 'root')
  assert.equal(roots.length, 3, id)
  for (const field of ['root', 'instance', 'component']) {
    assert.equal(new Set(roots.map((root) => root[field])).size, roots.length, id)
  }
  const [provider, terminal, owner] = roots.map((root) => episode(trace, root))
  ordered(provider.begun, terminal.installed, terminal.begun, owner.installed, owner.begun)
  assert.equal(new Set([provider.generation, terminal.generation, owner.generation]).size, 3, id)
  const ownerRegisteredAt = forGeneration('own', owner.generation)
  const terminalRegisteredAt = forGeneration('own', terminal.generation)
  const registration = trace[ownerRegisteredAt]
  const tail = trace[terminalRegisteredAt]
  assert.equal(registration.resource, 'registry', id)
  assert.equal(registration.orderKey, source.orderKey, id)
  assert.equal(registration.priority, source.priority, id)
  assert.equal(tail.resource, 'registry', id)
  assert.equal(tail.orderKey, 'terminal', id)
  assert.notEqual(tail.token, registration.token, id)

  const routedAt = at('route')
  const route = trace[routedAt]
  assert.equal(route.mode, 'ordered', id)
  assert.equal(route.caller, null, id)
  assert.equal(route.work, null, id)
  assert.equal(route.result, 'value', id)
  assert.equal(route.generation, provider.generation, id)
  const serviceBinding = [route.service, provider.generation]
  const providedAt = forGeneration('provide', provider.generation)
  assert.equal(trace[providedAt].service, route.service, id)
  const providerPublishedAt = forGeneration('publish', provider.generation)
  const tailPublishedAt = forGeneration('publish', terminal.generation)
  ordered(
    provider.begun,
    providedAt,
    providerPublishedAt,
    terminal.begun,
    terminalRegisteredAt,
    tailPublishedAt,
    owner.begun,
    ownerRegisteredAt,
    routedAt,
  )
  assert.deepEqual(registration.binding, serviceBinding, id)
  assert.deepEqual(tail.binding, serviceBinding, id)
  assert.deepEqual(owner.view, [serviceBinding], id)
  assert.deepEqual(terminal.view, [serviceBinding], id)

  const { request } = route
  const forRequest = (kind) => at(kind, (event) => event.request === request)
  const selectionAt = forRequest('select')
  const selection = trace[selectionAt]
  assert.equal(selection.result, 'value', id)
  assert.equal(selection.position, registration.position, id)
  assert.equal(selection.position, tail.position, id)
  const isRollback = id === rollback
  assert.deepEqual(
    selection.registrations,
    isRollback ? [tail.token] : [registration.token, tail.token],
    id,
  )
  const completedRouteAt = forRequest('route-end')
  assert.equal(trace[completedRouteAt].successful, true, id)

  function admitted(generation, token) {
    const callAt = at('call', (event) => event.request === request && event.registration === token)
    const { call, owner, registry, pins } = trace[callAt]
    assert.equal(owner, generation, id)
    assert.equal(registry, provider.generation, id)
    assert.deepEqual(pins, [generation, provider.generation], id)
    ordered(routedAt, selectionAt, callAt, completedRouteAt)
    return call
  }

  const terminalCall = admitted(terminal.generation, tail.token)
  const summary = {
    input,
    root: roots[2].root,
    component: roots[2].component,
    instance: roots[2].instance,
    generation: owner.generation,
    registration: registration.token,
    service: route.service,
    provider: provider.generation,
    position: selection.position,
    request,
  }
  const frame = (index, call) => (event) =>
    event.request === request && event.index === index && event.call === call
  if (isRollback) {
    assert.ok(
      !trace.some((event) => event.kind === 'publish' && event.generation === owner.generation),
      id,
    )
    const faultAt = forGeneration('fault', owner.generation)
    const closedAt = at('close', (event) => event.generations.includes(owner.generation))
    const undidAt = at(
      'undo',
      (event) => event.generation === owner.generation && event.token === registration.token,
    )
    const terminalEnteredAt = at('ordered-enter', frame(0, terminalCall))
    ordered(
      ownerRegisteredAt,
      faultAt,
      closedAt,
      undidAt,
      routedAt,
      completedRouteAt,
      terminalEnteredAt,
    )
    assert.ok(!trace.some((event) => event.kind === 'call' && event.owner === owner.generation), id)
    assert.deepEqual(
      result,
      { phase: 'failed', outcome: 'returned', value: { kind: 'value', value: 1 }, log: [1] },
      id,
    )
    assert.deepEqual(receipts, [], id)
    return { ...summary, outcome: 'registration-rolled-back' }
  }

  const publishedAt = forGeneration('publish', owner.generation)
  assert.ok(
    !trace.some(
      (event, index) =>
        index < routedAt && event.kind === 'close' && event.generations.includes(owner.generation),
    ),
    id,
  )
  const call = admitted(owner.generation, registration.token)
  const currentFrame = frame(0, call)
  const enteredAt = at('ordered-enter', currentFrame)
  const ackAt = forCall('ack', call)
  ordered(ownerRegisteredAt, publishedAt, routedAt, completedRouteAt, enteredAt, ackAt)
  if (input === 0) {
    assert.deepEqual(
      result,
      { phase: 'active', outcome: 'returned', value: { kind: 'value', value: 0 }, log: [] },
      id,
    )
    assert.deepEqual(receipts, [], id)
    assert.ok(!trace.some((event) => event.kind === 'ordered-next' && event.request === request), id)
    const discardedAt = at('ordered-discard', frame(1, terminalCall))
    assert.ok(enteredAt < discardedAt, id)
    return { ...summary, call, outcome: 'short-circuited' }
  }

  const receipt = exact(receipts, () => true, id + ' one duplicate refusal')
  const { firstWork: work } = receipt
  assert.equal(receipt.owner, owner.generation, id)
  assert.equal(receipt.registration, registration.token, id)
  assert.equal(receipt.request, request, id)
  assert.equal(receipt.index, 0, id)
  assert.equal(receipt.call, call, id)
  assert.equal(receipt.beforeAck, true, id)
  assert.equal(receipt.firstCompletedBeforeRefusal, awaits, id)
  assert.equal(result.phase, 'active', id)
  assert.equal(result.outcome, 'threw', id)
  assert.deepEqual(result.log, [1], id)
  const matchesWork = (event) => currentFrame(event) && event.work === work
  const forwardedAt = at('ordered-next', matchesWork)
  const terminalEnteredAt = at('ordered-enter', frame(1, terminalCall))
  const terminalAckAt = forCall('ack', terminalCall)
  const forwardFinishedAt = at(
    'invocation',
    ({ call: eventCall, action }) =>
      eventCall === call && action.kind === 'operation-finish' && action.ticket === work,
  )
  const refusedAt = at('ordered-next-refused', matchesWork)
  ordered(enteredAt, forwardedAt, terminalEnteredAt, terminalAckAt, forwardFinishedAt, ackAt)
  if (awaits) ordered(forwardFinishedAt, refusedAt, ackAt)
  else ordered(forwardedAt, refusedAt, forwardFinishedAt)
  return {
    ...summary,
    call,
    work,
    refusalBeforeAck: true,
    firstCompletedBeforeRefusal: awaits,
    outcome: awaits ? 'repeat-after-completed-forward' : 'repeat-before-forward-completion',
  }
}

export function joinContinuationDeployments({
  manifestDigest,
  cases,
  scopes,
  observations,
  expressionRuntimeSha256,
}) {
  assert.equal(manifestDigest, pins.manifest, 'deployment join requires the frozen manifest')
  const manifest = readFileSync(new URL('manifest.json', import.meta.url))
  assert.equal(digest(manifest), pins.manifest)
  const frozen = new Map(JSON.parse(manifest).cases.map((item) => [item.id, item]))
  const bytes = readFileSync(fixtureFile)
  assert.equal(digest(bytes), pins.source, 'deployment join requires the frozen source')
  const helperFile = realpathSync(fileURLToPath(new URL('helpers.ts', import.meta.url)))
  const helpers = readFileSync(helperFile)
  assert.equal(digest(helpers), pins.helpers)
  const index = sourceIndex(bytes.toString('utf8'))
  const scripts = expressionRuntimeSha256
    ? new Map([
        [fixtureFile, index.source],
        [
          helperFile,
          ts.createSourceFile(helperFile, helpers.toString('utf8'), ts.ScriptTarget.Latest, true),
        ],
      ])
    : undefined
  if (scripts) assert.match(expressionRuntimeSha256, /^[a-f0-9]{64}$/)
  const groups = []
  const selected = cases.some(({ split }) => split === 'development') ? deploymentIds : []
  assert.equal(
    observations.length,
    selected.reduce((n, id) => n + (awaitedContinuationCases.includes(id) ? 2 : 1), 0),
    'complete controlled development runs',
  )
  for (const observation of observations) {
    assertCorpusContinuationCapture(observation, expressionRuntimeSha256)
  }
  for (const id of selected) {
    const item = exact(cases, (row) => row.id === id, 'frozen development case ' + id)
    const label = frozen.get(id)
    for (const field of ['anchor', 'split', 'property', 'phase', 'truth']) {
      assert.deepEqual(item[field], label[field], id + ' frozen ' + field)
    }
    const scope = scopes.get(id)
    const source = exactSource(item, scope, index)
    const variants = observations.filter((run) => run.id === id)
    const inputs = awaitedContinuationCases.includes(id) ? [0, 1] : [1]
    assert.deepEqual(
      variants.map(({ input }) => input),
      inputs,
      id,
    )
    groups.push({
      id,
      split: item.split,
      file: 'benchmarks/corpora/lifecycle/continuations.ts',
      sourceDigest: pins.source,
      source,
      staticVerdict: scope?.verdict ?? 'unrecognized',
      hasStaticCandidatePath: !!scope?.evidence?.continuationCandidate,
      runs: variants.map((observation) => ({
        ...joinContinuationRun(observation, source),
        ...(scripts && {
          expressionEvidence: joinContinuationExpressions(
            observation,
            scripts,
            fixtureFile,
            source.callback,
            scope?.evidence?.continuationCandidate,
          ),
        }),
      })),
    })
  }
  const runs = groups.flatMap((group) => group.runs)
  const outcomes = runs.map(({ outcome }) => outcome)
  const inspected = runs.flatMap(({ expressionEvidence }) =>
    expressionEvidence ? [expressionEvidence] : [],
  )
  const count = (result) => outcomes.filter((outcome) => outcome === result).length
  return {
    evidence: 'observed-controlled-deployment',
    split: 'development',
    ...(scripts && { expressionRuntimeSha256 }),
    summary: {
      ...(scripts && {
        expressionRuns: inspected.length,
        observedExpressionPairs: inspected.filter(
          ({ attempts }) => attempts.length === 2 && attempts.every(({ completePath }) => completePath),
        ).length,
        exactStaticCandidateMatches: inspected.filter(
          ({ candidateAgreement }) => candidateAgreement === 'exact',
        ).length,
      }),
      cases: groups.length,
      repeatAfterCompletedForward: count('repeat-after-completed-forward'),
      repeatBeforeForwardCompletion: count('repeat-before-forward-completion'),
      shortCircuits: count('short-circuited'),
      rolledBackRegistrations: count('registration-rolled-back'),
      staticUnknownWithObservedRepeat: groups.filter(
        ({ staticVerdict, runs }) =>
          staticVerdict === 'unknown' && runs.some(({ outcome }) => outcome.startsWith('repeat-')),
      ).length,
      staticCandidateWithObservedRepeat: groups.filter(
        ({ hasStaticCandidatePath, runs }) =>
          hasStaticCandidatePath && runs.some(({ outcome }) => outcome.startsWith('repeat-')),
      ).length,
    },
    cases: groups,
  }
}
