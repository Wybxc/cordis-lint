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
} from '../../packages/eslint-plugin-cordis/lib/analyzer/index.js'
import { analyzeJelly } from '../../packages/eslint-plugin-cordis/lib/analyzer/jelly-engine.js'
import {
  inspectMulticastCoverage,
  refineMulticasts,
} from '../../packages/eslint-plugin-cordis/lib/analyzer/jelly-multicast-coverage.js'
import { parseProject } from '../../packages/eslint-plugin-cordis/lib/analyzer/project.js'

const root = realpathSync(fileURLToPath(new URL('../../', import.meta.url)))
const entry = 'evaluation/jelly-lifecycle/multicast-entry.mjs'
const authored = 'examples/lifecycle-effects/app.ts'
const inputHash = '674c4a9f15aa5f8a2d1f42a4ed0a147538871c73b30aa5767e89be88fd3ea32e'
const config = resolve(root, 'examples/lifecycle-effects/tsconfig.json')

const hash = (bytes) => createHash('sha256').update(bytes).digest('hex')
const relativeSpan = (span) => ({ ...span, file: relative(root, span.file) })
const sameSpan = (left, right) =>
  left?.file === right.file &&
  left.start === right.start &&
  left.end === right.end &&
  left.sha256 === right.sha256

function single(rows, predicate, label) {
  const matched = rows.filter(predicate)
  assert.equal(matched.length, 1, label)
  return matched[0]
}

function authoredSubjects(source) {
  assert.equal(hash(source.text), inputHash, 'The Notebook multicast source is pinned.')
  const file = realpathSync(source.fileName)
  const span = (node) => ({ file, sha256: inputHash, start: node.getStart(source), end: node.end })
  const bindings = new Map()
  const calls = []
  function visit(node) {
    if (ts.isVariableDeclaration(node) && ts.isIdentifier(node.name)) {
      bindings.set(node.name.text, node.initializer)
    }
    if (ts.isCallExpression(node)) calls.push(node)
    ts.forEachChild(node, visit)
  }
  visit(source)
  const emission = single(
    calls,
    ({ expression }) => expression.getText(source) === 'scope.self(Notes).created',
  )
  const subscribers = ['Observer', 'NoteAudit'].map((name) => {
    const component = bindings.get(name)
    assert.ok(ts.isCallExpression(component))
    const activation = component.arguments[1]
    assert.ok(ts.isArrowFunction(activation))
    const registration = single(
      calls,
      (candidate) =>
        activation.pos <= candidate.pos &&
        candidate.end <= activation.end &&
        candidate.expression.getText(source) === 'ctx.use(Notes).created',
      name,
    )
    const callback = registration.arguments[0]
    assert.ok(ts.isArrowFunction(callback))
    return { name, component: span(component), site: span(registration), entry: span(callback) }
  })
  return { emission: span(emission), subscribers }
}

async function measure(run) {
  const start = performance.now()
  return { result: await run(), elapsedMs: Number((performance.now() - start).toFixed(1)) }
}

function observedTargets(graph, emission, subscribers) {
  const dispatch = single(graph, ({ site }) => sameSpan(site, emission), 'Emission query')
  return subscribers.map(({ name, entry }) => ({
    name,
    target: relativeSpan(entry),
    matched: dispatch.targets.some((target) => sameSpan(target, entry)),
  }))
}

function observedRegistrations(graph, subscribers) {
  return subscribers.map(({ name, site, entry }) => {
    const registration = single(graph, (candidate) => sameSpan(candidate.site, site), name)
    return {
      name,
      site: relativeSpan(site),
      matched: registration.targets.some((candidate) => sameSpan(candidate, entry)),
    }
  })
}

function oracle() {
  const run = spawnSync(process.execPath, [resolve(root, entry)], {
    encoding: 'utf8',
    timeout: 30_000,
    maxBuffer: 2 * 1024 * 1024,
  })
  if (run.error) throw run.error
  assert.equal(run.status, 0, run.stderr)
  return JSON.parse(run.stdout)
}

export async function compareNotebookMulticast(engineDir) {
  const parsed = parseProject(config)
  const program = ts.createProgram({
    rootNames: parsed.fileNames,
    options: parsed.options,
    projectReferences: parsed.projectReferences,
  })
  assert.deepEqual(ts.getPreEmitDiagnostics(program), [])
  const source = program.getSourceFile(resolve(root, authored))
  assert.ok(source)
  const { emission, subscribers } = authoredSubjects(source)
  const lines = subscribers.map(({ site }) => source.getLineAndCharacterOfPosition(site.start).line + 1)

  const a = await measure(() => analyzeEffectsSource(program, source))
  const ownership = a.result.obligations
    .filter(({ check, line }) => check === 'scope-lifetime' && lines.includes(line))
    .map(({ check, verdict, line }) => ({ check, verdict, line }))
  assert.equal(ownership.length, subscribers.length)
  assert.ok(ownership.every(({ verdict }) => verdict === 'unknown'))

  const b = await measure(() =>
    analyzeJelly({
      engineDir,
      baseDir: root,
      projectConfig: config,
      entries: [entry],
      queries: [emission, ...subscribers.map(({ site }) => site)],
      timeoutSeconds: 90,
    }),
  )
  const c = await measure(() =>
    inspectJellyProject(config, {
      engineDir,
      baseDir: root,
      entry,
      multicast: true,
      timeoutSeconds: 90,
    }),
  )

  const { engine } = c.result
  assert.deepEqual(engine.engine, b.result.engine)
  assert.equal(b.result.diagnostics.incomplete, false)
  assert.equal(engine.diagnostics.incomplete, false)
  const baseline = observedTargets(b.result.raw, emission, subscribers)
  const augmented = observedTargets(engine.augmented, emission, subscribers)
  const passive = observedRegistrations(b.result.raw, subscribers)
  assert.deepEqual(observedTargets(engine.raw, emission, subscribers), baseline)
  assert.ok(baseline.every(({ matched }) => !matched))
  assert.ok(passive.every(({ matched }) => matched))
  assert.ok(augmented.every(({ matched }) => matched))

  const grounds = inspectMulticastCoverage(program)
  const row = single(engine.multicastDeliveries, ({ site }) => sameSpan(site, emission), 'Typed fanout')
  for (const { site, entry, component } of subscribers) {
    const registration = single(row.registrations, (candidate) => sameSpan(candidate.site, site))
    assert.ok(sameSpan(registration.entry, entry) && sameSpan(registration.component, component))
  }
  assert.equal(row.status, 'flowed')
  assert.equal(row.registrations.length, subscribers.length)
  assert.ok(
    row.registrations.every(
      ({ status, deliveryStatus }) => status === 'flowed' && deliveryStatus === 'flowed',
    ),
  )

  const refine = (graph) =>
    refineMulticasts(grounds.multicasts, auditJellyCoverage(grounds.demands, graph))
  const d = await measure(() => refine(engine))
  const selected = single(d.result, ({ source }) => sameSpan(source.site, emission))
  assert.equal(selected.verdict, 'verified')
  assert.equal(selected.conditionalOn, 'runtime-admits-exact-multicast-listeners')
  assert.deepEqual(selected.assumptions, [
    'exact-cordis-api',
    'runtime-admits-exact-multicast-listeners',
  ])
  assert.equal(selected.slots.length, 2 * subscribers.length)
  for (const { site, entry } of subscribers) {
    for (const [relation, call] of [
      ['multicast-registration', site],
      ['multicast-dispatch', emission],
    ]) {
      single(
        selected.slots,
        ({ demand, status }) =>
          demand.relation === relation &&
          status === 'covered' &&
          sameSpan(demand.site, call) &&
          sameSpan(demand.evidence.target, entry),
        relation,
      )
    }
  }
  assert.deepEqual(
    single(c.result.multicast, ({ source }) => sameSpan(source.site, emission)),
    selected,
  )

  const controls = subscribers.flatMap(({ name, site, entry }) => {
    const registration = single(row.registrations, (candidate) => sameSpan(candidate.site, site))
    const other = single(subscribers, (candidate) => !sameSpan(candidate.entry, entry))
    return [
      { changed: 'remove typed evidence for ' + name, replacement: undefined },
      {
        changed: 'substitute another target for ' + name,
        replacement: { ...registration, entry: other.entry },
      },
    ].map(({ changed, replacement }) => {
      const registrations = row.registrations.flatMap((item) =>
        item === registration ? (replacement ? [replacement] : []) : [item],
      )
      const graph = {
        ...engine,
        multicastDeliveries: engine.multicastDeliveries.map((item) =>
          item === row ? { ...row, registrations } : item,
        ),
      }
      const result = single(refine(graph), ({ source }) => sameSpan(source.site, emission))
      assert.equal(result.verdict, 'unknown', changed)
      return { changed, verdict: result.verdict }
    })
  })

  return {
    schema: 1,
    node: process.version,
    typescript: ts.version,
    jelly: b.result.engine,
    inputDigests: Object.fromEntries(
      [authored, entry, 'packages/cordis-safe/lib/effects/runtime.js'].map((file) => [
        file,
        hash(readFileSync(resolve(root, file))),
      ]),
    ),
    emission: relativeSpan(emission),
    A: { multicast: 'not-analyzed', selectedHandlerScopeOwnership: ownership, elapsedMs: a.elapsedMs },
    B: {
      incoming: baseline,
      passiveRegistrationTargets: passive,
      verdict: 'unknown',
      elapsedMs: b.elapsedMs,
    },
    C: { incoming: augmented, verdict: 'unknown', elapsedMs: c.elapsedMs },
    D: {
      verdict: selected.verdict,
      conditionalOn: selected.conditionalOn,
      slots: selected.slots.map(({ demand, status }) => ({ relation: demand.relation, status })),
      elapsedMs: d.elapsedMs,
    },
    controls,
    runtimeOracle: oracle(),
  }
}

const script = fileURLToPath(import.meta.url)
if (process.argv[1] && existsSync(process.argv[1]) && realpathSync(process.argv[1]) === script) {
  const { values } = parseArgs({ options: { jelly: { type: 'string' }, output: { type: 'string' } } })
  assert.ok(values.jelly, 'Pass --jelly /path/to/the/pinned/checkout.')
  const result = JSON.stringify(await compareNotebookMulticast(resolve(values.jelly)), null, 2) + '\n'
  if (values.output) writeFileSync(values.output, result)
  else process.stdout.write(result)
}
