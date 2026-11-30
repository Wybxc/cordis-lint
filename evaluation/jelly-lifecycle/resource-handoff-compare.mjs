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
  inspectResourceHandoffCoverage,
  refineResourceHandoffs,
} from '../../packages/eslint-plugin-cordis/lib/analyzer/jelly-resource-handoff.js'
import { inspectStartupCoverage } from '../../packages/eslint-plugin-cordis/lib/analyzer/jelly-startup-coverage.js'
import { parseProject } from '../../packages/eslint-plugin-cordis/lib/analyzer/project.js'
import { runNativeResourceHandoffEvidence } from '../../verification/conformance/native-resource-handoff-evidence.mjs'

const script = fileURLToPath(import.meta.url)
const root = realpathSync(fileURLToPath(new URL('../../', import.meta.url)))
const authored = 'examples/lifecycle-effects/app.ts'
const entry = 'examples/lifecycle-effects/main.ts'
const config = resolve(root, 'examples/lifecycle-effects/tsconfig.json')
const hash = (input) => createHash('sha256').update(input).digest('hex')
const relativeSpan = (span) => ({ ...span, file: relative(root, span.file) })
const same = (left, right) => jellySpanKey(left) === jellySpanKey(right)

function one(rows, test, description) {
  const matches = rows.filter(test)
  assert.equal(matches.length, 1, description)
  return matches[0]
}

function nodes(root, matches) {
  const found = []
  function visit(node) {
    if (matches(node)) found.push(node)
    ts.forEachChild(node, visit)
  }
  visit(root)
  return found
}

function authoredEndpoints(source) {
  const name = (node) => node.name?.getText(source)
  function call(root, member) {
    return one(
      nodes(root, ts.isCallExpression),
      ({ expression }) => expression.getText(source) === member,
      member,
    )
  }
  const declaration = one(
    nodes(source, ts.isVariableDeclaration),
    (node) => name(node) === 'Database',
    'Notebook Database declaration',
  )
  assert.ok(ts.isCallExpression(declaration.initializer))
  const activation = declaration.initializer.arguments[1]
  assert.ok(ts.isArrowFunction(activation))
  const start = call(activation, 'ctx.start')
  const task = start.arguments[0]
  assert.ok(ts.isArrowFunction(task))
  const scope = call(task, 'startup.acquire')
  const [driver] = scope.arguments
  assert.ok(ts.isObjectLiteralExpression(driver))
  const acquire = one(
    driver.properties,
    (node) => ts.isMethodDeclaration(node) && name(node) === 'acquire',
    'authored startup driver',
  )
  one(
    driver.properties,
    (node) => ts.isShorthandPropertyAssignment(node) && name(node) === 'release',
    'startup release operand',
  )
  const lease = one(
    nodes(acquire, ts.isVariableDeclaration),
    (node) => name(node) === 'lease',
    'authored lease',
  ).initializer
  assert.ok(ts.isObjectLiteralExpression(lease))
  const release = one(
    nodes(activation, ts.isFunctionDeclaration),
    (node) => name(node) === 'release',
    'authored cleanup function',
  )
  const compensate = call(acquire, 'release')
  assert.equal(compensate.getText(source), 'release(lease)')
  call(release, 'connection.close')
  return [
    { kind: 'startup-task', relation: 'startup-task', site: start, entry: task },
    { kind: 'startup-acquire', relation: 'startup-acquire', site: scope, entry: acquire },
    { kind: 'startup-release', relation: 'startup-release', site: scope, entry: release, lease },
    { kind: 'compensation', relation: 'javascript', site: compensate, entry: release },
  ].map(({ site, entry, lease, ...role }) => ({
    ...role,
    site: jellySourceSpan(site),
    entry: jellySourceSpan(entry),
    ...(lease && { lease: jellySourceSpan(lease) }),
  }))
}

function projectGraph(rows, subjects) {
  return subjects.map(({ kind, site, entry }) => {
    const row = rows.find((candidate) => same(candidate.site, site))
    return {
      kind,
      site: relativeSpan(site),
      target: relativeSpan(entry),
      matched: row?.targets.some((target) => same(target, entry)) ?? false,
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

function summarize({ slots, verdict, missing }) {
  return {
    verdict,
    ...(missing && { missing }),
    slots: slots.map(({ kind, status }) => ({ kind, status })),
  }
}

export async function compareNotebookResourceHandoff(engineDir, { candidateOutput } = {}) {
  const parsed = parseProject(config)
  const program = ts.createProgram({
    rootNames: parsed.fileNames,
    options: parsed.options,
    projectReferences: parsed.projectReferences,
  })
  assert.deepEqual(ts.getPreEmitDiagnostics(program), [])
  const source = program.getSourceFile(resolve(root, authored))
  assert.ok(source)
  const subjects = authoredEndpoints(source)
  const [task, acquire, release, compensation] = subjects

  const a = await measure(() => analyzeEffectsSource(program, source))
  const authoredJudgment = one(
    a.result.obligations,
    ({ kind, check }) => kind === 'direct-effects' && check === 'native-resource-handoff',
    'standalone handoff judgment for Notebook SQLite',
  )
  assert.equal(authoredJudgment.verdict, 'verified')
  assert.equal(authoredJudgment.conditionalOn, 'native-resource-opened')
  assert.equal(authoredJudgment.evidence.disposition, 'protected-transfer')
  assert.equal(authoredJudgment.evidence.contract, 'node-sqlite-database-sync')

  const startup = inspectStartupCoverage(program)
  const grounds = inspectResourceHandoffCoverage(program, startup.demands, [authoredJudgment])
  assert.equal(grounds.handoffs.length, 1)
  assert.equal(grounds.demands.length, subjects.length)
  for (const [i, role] of subjects.entries()) {
    const demand = grounds.demands[i]
    assert.equal(demand.relation, role.relation)
    assert.ok(same(demand.site, role.site))
    assert.equal(demand.evidence.kind, 'known')
    assert.ok(same(demand.evidence.target, role.entry))
    if (role.lease) assert.ok(same(demand.evidence.lease, role.lease))
    else assert.equal(demand.evidence.lease, undefined)
  }

  const b = await measure(() =>
    analyzeJelly({
      engineDir,
      baseDir: root,
      projectConfig: config,
      entries: [entry],
      queries: [task.site, acquire.site, compensation.site],
      timeoutSeconds: 90,
    }),
  )
  const c = await measure(() =>
    inspectJellyProject(config, {
      engineDir,
      baseDir: root,
      entry,
      startups: true,
      timeoutSeconds: 90,
    }),
  )
  const candidates = c.result
  assert.deepEqual(b.result.engine, candidates.engine.engine)
  assert.equal(b.result.diagnostics.incomplete, false)
  assert.equal(candidates.engine.diagnostics.incomplete, false)
  assert.deepEqual(b.result.modeledCalls, [])
  assert.deepEqual(b.result.startupDeliveries, [])
  const raw = projectGraph(b.result.raw, subjects)
  assert.deepEqual(projectGraph(candidates.engine.raw, subjects), raw)
  assert.deepEqual(raw.at(-1).targets, [relativeSpan(compensation.entry)])
  const modeled = projectGraph(candidates.engine.augmented, subjects)
  const startupDelivery = one(
    candidates.engine.startupDeliveries,
    ({ site }) => same(site, task.site),
    'exact scoped task delivery',
  )
  const driver = one(
    startupDelivery.drivers,
    ({ site }) => same(site, acquire.site),
    'exact scoped resource driver',
  )
  assert.equal(startupDelivery.status, 'flowed')
  assert.equal(driver.acquireStatus, 'flowed')
  assert.equal(driver.releaseStatus, 'flowed')
  assert.ok(same(startupDelivery.entry, task.entry))
  assert.ok(same(driver.acquire, acquire.entry))
  assert.ok(same(driver.release, release.entry))
  assert.ok(same(driver.lease, release.lease))
  assert.deepEqual(driver.values, [release.lease])
  assert.deepEqual(modeled.at(-1).targets, [relativeSpan(compensation.entry)])

  function refine(engine) {
    return refineResourceHandoffs(grounds.handoffs, auditJellyCoverage(grounds.demands, engine))[0]
  }
  const rawCheck = refine(b.result)
  assert.equal(rawCheck.verdict, 'unknown')
  assert.deepEqual(
    rawCheck.slots.filter(({ status }) => status === 'covered').map(({ kind }) => kind),
    ['compensation'],
  )
  const d = await measure(() => refine(candidates.engine))
  assert.equal(d.result.verdict, 'verified')
  assert.deepEqual(
    d.result.slots.map(({ kind }) => kind),
    subjects.map(({ kind }) => kind),
  )
  assert.ok(d.result.slots.every(({ status }) => status === 'covered'))
  assert.deepEqual(candidates.resourceHandoffs, [d.result])

  const patchedDelivery = (replacement) =>
    candidates.engine.startupDeliveries.map((row) =>
      row === startupDelivery
        ? { ...row, drivers: row.drivers.map((item) => (item === driver ? replacement : item)) }
        : row,
    )
  const patchedCompensation = (targets) =>
    candidates.engine.augmented.map((row) =>
      same(row.site, compensation.site) ? { ...row, targets } : row,
    )
  const changes = [
    ...[task, acquire].map(({ kind, site }) => [
      'typed ' + kind + ' edge removed',
      kind,
      {
        modeledCalls: candidates.engine.modeledCalls.filter(
          (row) => row.kind !== kind || !same(row.site, site),
        ),
      },
    ]),
    [
      'paired release opened',
      'startup-release',
      { startupDeliveries: patchedDelivery({ ...driver, releaseStatus: 'open' }) },
    ],
    [
      'paired release associated with a different allocation',
      'startup-release',
      {
        startupDeliveries: patchedDelivery({ ...driver, lease: task.entry, values: [task.entry] }),
      },
    ],
    ['ordinary compensation edge removed', 'compensation', { augmented: patchedCompensation([]) }],
    [
      'ordinary compensation edge also points to another function',
      'compensation',
      { augmented: patchedCompensation([compensation.entry, acquire.entry]) },
    ],
  ]
  const controls = changes.map(([change, missing, patch]) => {
    const result = refine({ ...candidates.engine, ...patch })
    assert.equal(result.verdict, 'unknown', change)
    assert.equal(result.missing, missing, change)
    return { change, verdict: result.verdict, missing: result.missing }
  })
  const oracle = runNativeResourceHandoffEvidence()
  assert.equal(oracle.notebook.sourceSha256, hash(source.text))
  if (candidateOutput) writeFileSync(candidateOutput, JSON.stringify(candidates) + '\n')
  const { conditionalOn, evidence, verdict } = authoredJudgment
  const { contract, assumptions, disposition } = evidence
  return {
    schema: 1,
    node: process.version,
    typescript: ts.version,
    jelly: b.result.engine,
    inputDigests: Object.fromEntries(
      [authored, entry, relative(root, config), 'packages/cordis-safe/lib/effects/runtime.js'].map(
        (file) => [file, hash(readFileSync(resolve(root, file)))],
      ),
    ),
    A: { verdict, conditionalOn, contract, assumptions, disposition, elapsedMs: a.elapsedMs },
    B: {
      property: 'unknown',
      elapsedMs: b.elapsedMs,
      graph: raw,
      exactRoles: summarize(rawCheck).slots,
      diagnostics: b.result.diagnostics,
    },
    C: {
      property: 'unknown',
      elapsedMs: c.elapsedMs,
      graph: modeled,
      startupDelivery: {
        task: startupDelivery.status,
        acquire: driver.acquireStatus,
        release: driver.releaseStatus,
        lease: relativeSpan(driver.lease),
      },
      diagnostics: candidates.engine.diagnostics,
    },
    D: {
      ...summarize(d.result),
      conditionalOn,
      contract,
      assumptions,
      elapsedMs: d.elapsedMs,
      controls,
    },
    oracle,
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
  const report = await compareNotebookResourceHandoff(resolve(values.jelly), {
    candidateOutput: values['candidate-output'],
  })
  const json = JSON.stringify(report, null, 2) + '\n'
  if (values.output) writeFileSync(values.output, json)
  else process.stdout.write(json)
}
