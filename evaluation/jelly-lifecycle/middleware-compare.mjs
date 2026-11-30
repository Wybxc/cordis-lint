import assert from 'node:assert/strict'
import { createHash } from 'node:crypto'
import { readFileSync, realpathSync, writeFileSync } from 'node:fs'
import { relative, resolve } from 'node:path'
import { parseArgs } from 'node:util'
import { fileURLToPath } from 'node:url'
import ts from 'typescript'
import {
  analyzeEffectsSource,
  auditJellyCoverage,
  inspectJellyProject,
} from '../../packages/eslint-plugin-cordis/lib/analyzer/index.js'
import {
  jellySourceSpan,
  jellySpanKey,
} from '../../packages/eslint-plugin-cordis/lib/analyzer/jelly-coverage.js'
import { analyzeJelly } from '../../packages/eslint-plugin-cordis/lib/analyzer/jelly-engine.js'
import {
  inspectMiddlewareCoverage,
  refineMiddleware,
} from '../../packages/eslint-plugin-cordis/lib/analyzer/jelly-middleware-coverage.js'
import { parseProject } from '../../packages/eslint-plugin-cordis/lib/analyzer/project.js'
import { runAgentOrderedMiddlewareEvidence } from '../../verification/conformance/agent-ordered-middleware-evidence.mjs'

const script = fileURLToPath(import.meta.url)
const root = realpathSync(fileURLToPath(new URL('../../', import.meta.url)))
const authored = 'examples/agent-harness/app.ts'
const entry = authored
const config = resolve(root, 'examples/agent-harness/tsconfig.json')
const sourceKeys = ['Authorize', 'Audit', 'Invoke']
const roles = ['permission', 'audit', 'invoke']
const priorities = [100, 10, 0]
const hash = (input) => createHash('sha256').update(input).digest('hex')
const relativeSpan = (span) => ({ ...span, file: relative(root, span.file) })
const same = (left, right) => jellySpanKey(left) === jellySpanKey(right)
const span = (node) => jellySourceSpan(node)

function one(rows, predicate, description) {
  const matches = rows.filter(predicate)
  assert.equal(matches.length, 1, description)
  return matches[0]
}

function nodes(root, predicate) {
  const found = []
  function visit(node) {
    if (predicate(node)) found.push(node)
    ts.forEachChild(node, visit)
  }
  visit(root)
  return found
}

function authoredSubjects(source) {
  const bindings = nodes(source, ts.isVariableDeclaration)
  const text = (node) => node?.getText(source)
  const name = (node) => text(node.name)
  const declaration = (symbol) => one(bindings, (node) => name(node) === symbol, symbol).initializer
  const call = (body, name, receiverPredicate = () => true) =>
    one(
      nodes(body, ts.isCallExpression),
      ({ expression }) =>
        ts.isPropertyAccessExpression(expression) &&
        text(expression.name) === name &&
        receiverPredicate(expression.expression),
      'exact ' + name + ' call',
    )
  const service = declaration('Tools')
  assert.ok(ts.isCallExpression(service))
  const additionalOperations = service.arguments[1]
  assert.ok(ts.isObjectLiteralExpression(additionalOperations))
  const executable = one(
    additionalOperations.properties,
    (node) => name(node) === 'pipeline',
    'ordered operation',
  ).initializer
  assert.ok(ts.isCallExpression(executable))
  assert.equal(text(executable.expression), 'executable')
  assert.equal(text(executable.arguments[0]), 'orderedContinuations()')
  const checkedProjection = (symbol, phase) => {
    const projection = declaration(symbol)
    assert.ok(ts.isCallExpression(projection))
    assert.equal(text(projection.expression), 'select')
    assert.equal(text(projection.arguments[0]), 'Tools')
    const rights = projection.arguments[1]
    assert.ok(ts.isObjectLiteralExpression(rights))
    assert.equal(rights.properties.length, 1)
    const [right] = rights.properties
    assert.equal(name(right), phase)
    assert.ok(ts.isArrayLiteralExpression(right.initializer))
    assert.deepEqual(
      right.initializer.elements.map(({ text }) => text),
      ['pipeline'],
    )
    return span(projection)
  }
  const registrationProjection = checkedProjection('PipelineRegister', 'activate')
  const dispatchProjection = checkedProjection('PipelineRun', 'invoke')
  const registrars = sourceKeys.map((symbol, index) => {
    const component = declaration(symbol)
    assert.ok(ts.isCallExpression(component))
    const activation = component.arguments[1]
    assert.ok(ts.isArrowFunction(activation))
    const site = call(
      activation,
      'pipeline',
      (receiver) => ts.isCallExpression(receiver) && text(receiver.arguments[0]) === 'PipelineRegister',
    )
    const [selector, order, handler] = site.arguments
    assert.ok(ts.isObjectLiteralExpression(order) && ts.isArrowFunction(handler))
    assert.equal(selector.text, 'tool')
    const field = (key) => one(order.properties, (property) => name(property) === key, key).initializer
    assert.equal(field('key').text, roles[index])
    assert.equal(Number(field('priority').text), priorities[index])
    const nextName = text(handler.parameters[1].name)
    const continuations = nodes(handler, ts.isCallExpression).filter(
      ({ expression }) => ts.isIdentifier(expression) && text(expression) === nextName,
    )
    assert.equal(continuations.length, index < 2 ? 1 : 0)
    const [next] = continuations
    if (next) assert.equal(next.arguments.length, index === 0 ? 1 : 0)
    return {
      kind: 'middleware-registration',
      role: roles[index],
      priority: priorities[index],
      site: span(site),
      target: span(handler),
      component: span(component),
      activation: span(activation),
      projection: registrationProjection,
      use: span(site.expression.expression),
      order: span(order),
      selector: span(selector),
      ...(next && { next: span(next), explicitInput: next.arguments.length > 0 }),
    }
  })
  const driver = declaration('Driver')
  assert.ok(ts.isCallExpression(driver))
  const registerRun = call(driver.arguments[1], 'run')
  const run = registerRun.arguments[0]
  assert.ok(ts.isArrowFunction(run))
  const scopeSite = call(run, 'withScope')
  const scopeEntry = scopeSite.arguments[0]
  assert.ok(ts.isArrowFunction(scopeEntry))
  const invocation = call(
    scopeEntry,
    'pipeline',
    (receiver) => ts.isCallExpression(receiver) && text(receiver.arguments[0]) === 'PipelineRun',
  )
  assert.equal(invocation.arguments[0].text, 'tool')
  const dispatch = {
    kind: 'middleware-dispatch',
    role: roles[0],
    site: span(invocation),
    scopeSite: span(scopeSite),
    scopeEntry: span(scopeEntry),
    service: span(service),
    projection: dispatchProjection,
    use: span(invocation.expression.expression),
    selector: span(invocation.arguments[0]),
    target: registrars[0].target,
  }
  const advances = registrars.slice(0, -1).map(({ role, explicitInput, next }, index) => ({
    kind: 'middleware-next',
    role,
    successor: roles[index + 1],
    explicitInput,
    site: next,
    target: registrars[index + 1].target,
  }))
  return { registrars, dispatch, advances, expected: [...registrars, dispatch, ...advances] }
}

function projectGraph(rows, subjects) {
  return subjects.map(({ kind, role, site, target }) => {
    const row = rows.find((candidate) => same(candidate.site, site))
    return {
      kind,
      role,
      site: relativeSpan(site),
      target: relativeSpan(target),
      matched: row?.targets.some((candidate) => same(candidate, target)) ?? false,
      targets: (row?.targets ?? []).map(relativeSpan),
      status: row?.status,
      external: row?.external,
    }
  })
}

async function measure(run) {
  const start = performance.now()
  return { result: await run(), elapsedMs: Number((performance.now() - start).toFixed(1)) }
}

function summarize(result) {
  return {
    verdict: result.verdict,
    ...(result.missing && { missing: result.missing }),
    slots: result.slots.map(({ kind, status, demand }) => ({
      kind,
      status,
      ...(demand && { site: relativeSpan(demand.site) }),
    })),
  }
}

function verifyGrounds({ middleware }, authored) {
  assert.equal(middleware.length, 1)
  const [{ flow, demands }] = middleware
  assert.equal(flow.key, 'tool')
  assert.equal(flow.member, 'pipeline')
  assert.equal(flow.registrations.length, authored.registrars.length)
  for (const key of ['site', 'scopeSite', 'scopeEntry', 'service', 'projection', 'use', 'selector']) {
    assert.ok(same(flow[key], authored.dispatch[key]), 'exact authored dispatch ' + key)
  }
  for (const [index, registration] of flow.registrations.entries()) {
    const role = authored.registrars[index]
    for (const key of ['site', 'component', 'activation', 'projection', 'use', 'selector', 'order']) {
      assert.ok(same(registration[key], role[key]), 'exact registration ' + key)
    }
    assert.ok(same(registration.entry, role.target))
    assert.equal(registration.orderKey, role.role)
    assert.equal(registration.priority, role.priority)
    if (role.next) {
      assert.ok(same(registration.next.site, role.next))
      assert.equal(registration.next.explicitInput, role.explicitInput)
    } else assert.equal(registration.next, undefined)
  }
  assert.equal(demands.length, authored.expected.length)
  for (const { kind, role, site, target } of authored.expected) {
    const demand = one(
      demands,
      (candidate) => candidate.relation === kind && same(candidate.site, site),
      'independent coverage slot ' + kind + ' ' + role,
    )
    assert.equal(demand.evidence.kind, 'known')
    assert.ok(same(demand.evidence.target, target))
  }
  return flow
}

export async function compareAgentMiddleware(engineDir, { candidateOutput } = {}) {
  const parsed = parseProject(config)
  const program = ts.createProgram({
    rootNames: parsed.fileNames,
    options: parsed.options,
    projectReferences: parsed.projectReferences,
  })
  assert.deepEqual(ts.getPreEmitDiagnostics(program), [])
  const source = program.getSourceFile(resolve(root, authored))
  assert.ok(source)
  const subjects = authoredSubjects(source)
  const { expected, dispatch, advances } = subjects
  const a = await measure(() => analyzeEffectsSource(program, source))
  const property = a.result.obligations.filter(({ check }) => check === 'ordered-continuation')
  assert.equal(property.length, subjects.registrars.length)
  for (const [index, { target }] of subjects.registrars.entries()) {
    const first = source.getLineAndCharacterOfPosition(target.start)
    const last = source.getLineAndCharacterOfPosition(target.end)
    const obligation = one(
      property,
      ({ line, column, endLine, endColumn }) =>
        line === first.line + 1 &&
        column === first.character + 1 &&
        endLine === last.line + 1 &&
        endColumn === last.character + 1,
      'authored affine obligation at installed handler',
    )
    assert.equal(obligation.verdict, 'verified')
    assert.equal(obligation.conditionalOn, 'admitted-invocation')
    assert.equal(obligation.evidence.continuationUpperBound, index < 2 ? 1 : 0)
  }

  const grounds = inspectMiddlewareCoverage(program, resolve(root, entry))
  const flow = verifyGrounds(grounds, subjects)
  const b = await measure(() =>
    analyzeJelly({
      engineDir,
      baseDir: root,
      projectConfig: config,
      entries: [entry],
      queries: expected.map(({ site }) => site),
      timeoutSeconds: 90,
    }),
  )
  const c = await measure(() =>
    inspectJellyProject(config, {
      engineDir,
      baseDir: root,
      entry,
      middleware: true,
      timeoutSeconds: 90,
    }),
  )
  const candidates = c.result
  assert.deepEqual(b.result.engine, candidates.engine.engine)
  assert.equal(b.result.diagnostics.incomplete, false)
  assert.equal(candidates.engine.diagnostics.incomplete, false)
  assert.deepEqual(b.result.modeledCalls, [])
  assert.deepEqual(b.result.middlewareDeliveries, [])
  const raw = projectGraph(b.result.raw, expected)
  assert.deepEqual(projectGraph(candidates.engine.raw, expected), raw)
  const augmented = projectGraph(candidates.engine.augmented, expected)
  const delivery = one(
    candidates.engine.middlewareDeliveries,
    (row) => same(row.site, flow.site),
    'exact scoped middleware group',
  )
  assert.equal(delivery.status, 'flowed')
  assert.deepEqual(
    delivery.registrations.map(({ status, nextStatus }) => [status, nextStatus]),
    [
      ['flowed', 'flowed'],
      ['flowed', 'flowed'],
      ['flowed', undefined],
    ],
  )
  for (const { site, target, kind } of [dispatch, ...advances]) {
    one(
      candidates.engine.modeledCalls,
      (row) => row.kind === kind && same(row.site, site) && same(row.entry, target),
      'typed ' + kind,
    )
    const observation = one(
      candidates.engine.augmented,
      (row) => same(row.site, site),
      'observed ' + kind,
    )
    assert.ok(observation.targets.some((entry) => same(entry, target)))
  }
  for (const { site } of subjects.registrars) {
    assert.equal(
      candidates.engine.modeledCalls.some((row) => same(row.site, site)),
      false,
      'registration is a passive callback operand',
    )
  }

  function refine(engine) {
    return refineMiddleware(grounds.middleware, auditJellyCoverage(grounds.demands, engine))[0]
  }
  const rawJudgment = refine(b.result)
  assert.equal(rawJudgment.verdict, 'unknown')
  const d = await measure(() => refine(candidates.engine))
  assert.equal(d.result.verdict, 'verified')
  assert.equal(d.result.conditionalOn, 'runtime-selects-exact-middleware-plan')
  assert.equal(d.result.slots.length, expected.length)
  assert.ok(d.result.slots.every(({ status }) => status === 'covered'))
  assert.deepEqual(candidates.middleware, [d.result])

  function patchRegistration(index, patch) {
    return candidates.engine.middlewareDeliveries.map((row) =>
      row === delivery
        ? {
            ...row,
            registrations: row.registrations.map((entry, i) =>
              i === index ? { ...entry, ...patch } : entry,
            ),
          }
        : row,
    )
  }
  const changes = [
    ...[dispatch, ...advances].map(({ kind, role, site }) => [
      'remove the typed ' + kind + ' at ' + role,
      {
        modeledCalls: candidates.engine.modeledCalls.filter(
          (row) => row.kind !== kind || !same(row.site, site),
        ),
      },
    ]),
    [
      'leave a registered operand unresolved',
      {
        middlewareDeliveries: patchRegistration(1, { status: 'open' }),
      },
    ],
    [
      'substitute a priority from a different handler',
      {
        middlewareDeliveries: patchRegistration(1, { priority: priorities[0] }),
      },
    ],
    [
      'substitute the explicit forwarding convention',
      {
        middlewareDeliveries: patchRegistration(0, {
          next: { ...delivery.registrations[0].next, explicitInput: false },
        }),
      },
    ],
    [
      'mark the engine incomplete',
      {
        diagnostics: { ...candidates.engine.diagnostics, incomplete: true },
      },
    ],
  ]
  const controls = changes.map(([change, patch]) => {
    const result = refine({ ...candidates.engine, ...patch })
    assert.equal(result.verdict, 'unknown', change)
    return { change, ...summarize(result) }
  })

  const outOfProject = 'evaluation/jelly-lifecycle/agent-entry.mjs'
  const unsupported = inspectMiddlewareCoverage(program, resolve(root, outOfProject))
  assert.equal(unsupported.flows.length, 0)
  const outside = refineMiddleware(
    unsupported.middleware,
    auditJellyCoverage(unsupported.demands, candidates.engine),
  )
  assert.equal(outside.length, 1)
  assert.equal(outside[0].verdict, 'unknown')
  assert.equal(outside[0].missing, 'source')
  controls.push({
    change: 'same graph with a source entry outside the TypeScript program',
    ...summarize(outside[0]),
  })

  const runtime = await runAgentOrderedMiddlewareEvidence()
  assert.equal(runtime.sourceSha256, hash(source.text))
  const orders = new Map(runtime.registrations.map(({ token, orderKey }) => [token, orderKey]))
  for (const request of runtime.requests) {
    assert.deepEqual(
      request.selection.registrations.map((token) => orders.get(token)),
      roles,
    )
    for (const { receipt } of request.advances) {
      assert.equal(advances[receipt.index].role, roles[receipt.index])
      assert.equal(advances[receipt.index].successor, roles[receipt.index + 1])
    }
  }
  if (candidateOutput) writeFileSync(candidateOutput, JSON.stringify(candidates) + '\n')
  return {
    schema: 1,
    entry,
    node: process.version,
    typescript: ts.version,
    jelly: b.result.engine,
    inputDigests: Object.fromEntries(
      [authored, 'examples/agent-harness/domain.ts', relative(root, config)].map((file) => [
        file,
        hash(readFileSync(resolve(root, file))),
      ]),
    ),
    A: {
      continuationBounds: property.map(({ verdict, conditionalOn, evidence }) => ({
        verdict,
        conditionalOn,
        upperBound: evidence.continuationUpperBound,
      })),
      orderedRoutes: 'unknown',
      elapsedMs: a.elapsedMs,
    },
    B: {
      orderedRoutes: 'unknown',
      elapsedMs: b.elapsedMs,
      diagnostics: b.result.diagnostics,
      graph: raw,
      slots: summarize(rawJudgment).slots,
    },
    C: {
      orderedRoutes: 'unknown',
      elapsedMs: c.elapsedMs,
      diagnostics: candidates.engine.diagnostics,
      graph: augmented,
      typedRoles: delivery.registrations.map(({ orderKey, status, nextStatus }) => ({
        orderKey,
        status,
        ...(nextStatus && { nextStatus }),
      })),
    },
    D: {
      ...summarize(d.result),
      conditionalOn: d.result.conditionalOn,
      assumptions: d.result.assumptions,
      elapsedMs: d.elapsedMs,
      controls,
    },
    runtime,
  }
}

if (process.argv[1] && realpathSync(process.argv[1]) === script) {
  const { values } = parseArgs({
    options: {
      jelly: { type: 'string' },
      output: { type: 'string' },
      'candidate-output': { type: 'string' },
    },
  })
  if (!values.jelly) throw new TypeError('Supply --jelly <checkout> for the pinned Jelly engine.')
  const report = await compareAgentMiddleware(resolve(values.jelly), {
    candidateOutput: values['candidate-output'],
  })
  const json = JSON.stringify(report, null, 2) + '\n'
  if (values.output) writeFileSync(values.output, json)
  else process.stdout.write(json)
}
