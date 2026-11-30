import assert from 'node:assert/strict'
import { createHash } from 'node:crypto'
import { readFileSync, realpathSync, writeFileSync } from 'node:fs'
import { createRequire } from 'node:module'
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
import { parseProject } from '../../packages/eslint-plugin-cordis/lib/analyzer/project.js'
import { runManagedProcessSourceEvidence } from '../../verification/conformance/managed-process-source.mjs'

const script = fileURLToPath(import.meta.url)
const root = realpathSync(fileURLToPath(new URL('../../', import.meta.url)))
const entry = 'examples/managed-process/app.ts'
const config = resolve(root, 'examples/managed-process/tsconfig.json')
const driverFile = realpathSync(createRequire(import.meta.url).resolve('cordis-safe/process'))
const hash = (file) => createHash('sha256').update(readFileSync(file)).digest('hex')
const same = (left, right) => jellySpanKey(left) === jellySpanKey(right)
const relativeSpan = (span) => ({ ...span, file: relative(root, span.file) })

function one(rows, predicate, label) {
  const matches = rows.filter(predicate)
  assert.equal(matches.length, 1, label)
  return matches[0]
}

function find(root, match, label) {
  const matches = []
  function visit(node) {
    if (match(node)) matches.push(node)
    ts.forEachChild(node, visit)
  }
  visit(root)
  assert.equal(matches.length, 1, label)
  return matches[0]
}

function endpoints(source) {
  const call = find(
    source,
    (node) => ts.isCallExpression(node) && node.expression.getText() === 'child.acquire',
    'authored acquisition',
  )
  const [token, factoryCall] = call.arguments
  assert.equal(token.getText(), 'ProcessResource')
  assert.ok(ts.isCallExpression(factoryCall) && factoryCall.expression.getText() === 'processDriver')

  const driver = ts.createSourceFile(
    driverFile,
    readFileSync(driverFile, 'utf8'),
    ts.ScriptTarget.Latest,
    true,
    ts.ScriptKind.JS,
  )
  const factory = one(
    driver.statements,
    (node) => ts.isFunctionDeclaration(node) && node.name?.text === 'processDriver',
    'installed driver factory',
  )
  function literal(expression) {
    assert.ok(ts.isCallExpression(expression) && expression.expression.getText() === 'Object.freeze')
    const [record] = expression.arguments
    assert.ok(ts.isObjectLiteralExpression(record))
    return record
  }
  const returned = factory.body.statements.at(-1)
  assert.ok(ts.isReturnStatement(returned))
  const record = literal(returned.expression)
  const method = (name) =>
    one(record.properties, (node) => ts.isMethodDeclaration(node) && node.name.getText() === name, name)
  const acquire = method('acquire')
  const release = method('release')
  const lease = find(
    acquire,
    (node) => ts.isVariableDeclaration(node) && node.name.getText() === 'lease',
    'private lease allocation',
  )
  assert.equal(acquire.body.statements.at(-1).getText(), 'return lease;')
  return {
    site: jellySourceSpan(call),
    acquire: jellySourceSpan(acquire),
    release: jellySourceSpan(release),
    lease: jellySourceSpan(literal(lease.initializer)),
    factory: {
      site: jellySourceSpan(factoryCall),
      entry: jellySourceSpan(factory),
      record: jellySourceSpan(record),
      freeze: jellySourceSpan(returned.expression),
      leaseFreeze: jellySourceSpan(lease.initializer),
      argument: 1,
    },
  }
}

function graph(rows, roles) {
  return roles.map(({ site, relation, evidence: { target } }) => {
    const row = one(rows, (candidate) => same(candidate.site, site), relation)
    return {
      relation,
      site: relativeSpan(site),
      expected: relativeSpan(target),
      matched: row.targets.some((candidate) => same(candidate, target)),
      targets: row.targets.map(relativeSpan),
      status: row.status,
    }
  })
}

async function measure(run) {
  const start = performance.now()
  return { result: await run(), elapsedMs: Number((performance.now() - start).toFixed(1)) }
}

function summarize({ status, slots }) {
  return { status, slots: slots.map(({ relation, status }) => ({ relation, status })) }
}

export function processDriverCoverageInputs(
  source = ts.createSourceFile(
    resolve(root, entry),
    readFileSync(resolve(root, entry), 'utf8'),
    ts.ScriptTarget.Latest,
    true,
  ),
) {
  const pair = endpoints(source)
  const { site, acquire, release, lease, factory } = pair
  const demands = [
    {
      site: factory.site,
      callers: [site],
      relation: 'javascript',
      evidence: { kind: 'known', target: factory.entry },
    },
    { site, callers: [], relation: 'resource-acquire', evidence: { kind: 'known', target: acquire } },
    {
      site,
      callers: [acquire],
      relation: 'private-release',
      evidence: { kind: 'known', target: release, lease },
    },
  ]
  return { pair, demands }
}

export async function compareManagedProcess(engineDir, { candidateOutput } = {}) {
  const parsed = parseProject(config)
  const program = ts.createProgram({
    rootNames: parsed.fileNames,
    options: parsed.options,
    projectReferences: parsed.projectReferences,
  })
  assert.deepEqual(ts.getPreEmitDiagnostics(program), [])
  const source = program.getSourceFile(resolve(root, entry))
  assert.ok(source)
  const { pair, demands } = processDriverCoverageInputs(source)
  const { site, acquire, release, lease, factory } = pair
  function position(offset) {
    const { line, character } = source.getLineAndCharacterOfPosition(offset)
    return { line: line + 1, column: character + 1 }
  }
  function location({ start, end, file }) {
    const { line: endLine, column: endColumn } = position(end)
    return { file, ...position(start), endLine, endColumn }
  }
  const audit = (engine) => auditJellyCoverage(demands, engine)

  const a = await measure(() => analyzeEffectsSource(program, source))
  const { conditionalOn, verdict, evidence } = one(
    a.result.obligations,
    ({ kind, phase, check, evidence }) =>
      kind === 'direct-effects' &&
      phase === 'local-scope' &&
      check === 'async-work-ownership' &&
      Boolean(evidence?.builtInDriver),
    'standalone source result for the authored process driver',
  )
  assert.equal(verdict, 'verified')
  assert.equal(conditionalOn, 'admitted-invocation')
  assert.equal(evidence.ownership, 'framework-resource')
  assert.equal(evidence.admission, 'conditional-on-success')
  assert.equal(evidence.builtInDriver.kind, 'node-child-process')
  assert.equal(evidence.builtInDriver.assumption, 'standard-node-child-process-intrinsics')
  assert.equal(evidence.builtInDriver.completion, 'successful-release-observes-direct-child-close')
  assert.deepEqual(evidence.site, location(site))
  assert.deepEqual(evidence.builtInDriver.factory, location(factory.site))

  const b = await measure(() =>
    analyzeJelly({
      engineDir,
      baseDir: root,
      projectConfig: config,
      entries: [entry],
      queries: [factory.site, site],
      timeoutSeconds: 90,
    }),
  )
  const c = await measure(() =>
    inspectJellyProject(config, { engineDir, baseDir: root, entry, timeoutSeconds: 90 }),
  )
  const { engine, coverage } = c.result
  assert.deepEqual(b.result.engine, engine.engine)
  assert.equal(b.result.diagnostics.incomplete, false)
  assert.equal(engine.diagnostics.incomplete, false)
  assert.deepEqual(b.result.modeledCalls, [])
  assert.deepEqual(b.result.resourceTransfers, [])
  const ordinary = demands.slice(0, 2)
  const raw = graph(b.result.raw, ordinary)
  const modeled = graph(engine.augmented, ordinary)
  assert.deepEqual(graph(engine.raw, ordinary), raw)
  assert.deepEqual(
    raw.map(({ matched }) => matched),
    [true, false],
  )
  assert.deepEqual(
    modeled.map(({ matched }) => matched),
    [true, true],
  )
  const modeledAcquire = one(
    engine.modeledCalls,
    (row) => row.kind === 'resource-acquire' && same(row.site, site),
    'typed managed acquisition',
  )
  assert.ok(same(modeledAcquire.entry, acquire))
  const transfer = one(
    engine.resourceTransfers,
    (row) => same(row.site, site),
    'private cleanup transfer for the exact installed driver',
  )
  assert.deepEqual(transfer, { ...pair, status: 'fulfilled-candidate', values: [lease] })

  const d = await measure(() => audit(engine))
  assert.equal(d.result.status, 'covered')
  for (const slot of d.result.slots) {
    const actual = one(
      coverage.slots,
      (row) =>
        row.relation === slot.relation &&
        same(row.site, slot.site) &&
        row.callers.map(jellySpanKey).join() === slot.callers.map(jellySpanKey).join(),
      slot.relation,
    )
    assert.deepEqual(actual, slot)
  }
  const controls = [
    [
      'typed acquisition absent',
      { modeledCalls: engine.modeledCalls.filter((row) => row !== modeledAcquire) },
    ],
    [
      'ordinary factory target absent',
      {
        augmented: engine.augmented.map((row) =>
          same(row.site, factory.site) ? { ...row, targets: [] } : row,
        ),
      },
    ],
    [
      'driver record substituted for private lease',
      { resourceTransfers: [{ ...transfer, values: [factory.record] }] },
    ],
    ['wrong cleanup function', { resourceTransfers: [{ ...transfer, release: acquire }] }],
    ['incomplete solver', { diagnostics: { ...engine.diagnostics, incomplete: true } }],
  ].map(([change, patch]) => {
    const result = summarize(audit({ ...engine, ...patch }))
    assert.equal(result.status, 'unknown', change)
    assert.ok(
      result.slots.some(({ status }) => status === 'unknown'),
      change,
    )
    return { change, ...result }
  })

  const runtime = runManagedProcessSourceEvidence()
  assert.equal(runtime.sourceDigests.app, hash(resolve(root, entry)))
  assert.equal(runtime.sourceDigests.driver, hash(driverFile))
  for (const [observed, expected] of [
    [runtime.acquire, site],
    [runtime.factory, factory.site],
  ]) {
    const { kind, ...origin } = observed
    assert.deepEqual(origin, { file: 'app', ...position(expected.start) }, kind)
  }
  if (candidateOutput) writeFileSync(candidateOutput, JSON.stringify(c.result) + '\n')
  return {
    schema: 1,
    entry,
    node: process.version,
    typescript: ts.version,
    jelly: b.result.engine,
    inputDigests: { ...runtime.sourceDigests, tsconfig: hash(config) },
    A: { verdict, conditionalOn, evidence, elapsedMs: a.elapsedMs },
    B: {
      lifetime: 'unknown',
      graph: raw,
      exactSlots: summarize(audit(b.result)),
      diagnostics: b.result.diagnostics,
      elapsedMs: b.elapsedMs,
    },
    C: {
      lifetime: 'unknown',
      graph: modeled,
      typedAcquisition: { site: relativeSpan(site), target: relativeSpan(acquire) },
      privateTransfer: {
        status: transfer.status,
        release: relativeSpan(release),
        lease: relativeSpan(lease),
        driverRecord: relativeSpan(factory.record),
        argument: factory.argument,
      },
      diagnostics: engine.diagnostics,
      elapsedMs: c.elapsedMs,
    },
    D: {
      exactSlots: summarize(d.result),
      lifetime: 'unknown',
      controls,
      elapsedMs: d.elapsedMs,
    },
    runtime: {
      independentOfStaticResults: true,
      scenarios: runtime.scenarios.map(({ summary, trace }) => ({
        ...summary,
        traceEvents: trace.length,
      })),
      controls: runtime.probes,
    },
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
  const report = await compareManagedProcess(resolve(values.jelly), {
    candidateOutput: values['candidate-output'],
  })
  const json = JSON.stringify(report, null, 2) + '\n'
  if (values.output) writeFileSync(values.output, json)
  else process.stdout.write(json)
}
