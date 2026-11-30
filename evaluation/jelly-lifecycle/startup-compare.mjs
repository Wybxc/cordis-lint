import assert from 'node:assert/strict'
import { spawnSync } from 'node:child_process'
import { createHash } from 'node:crypto'
import { once } from 'node:events'
import { mkdtempSync, readFileSync, realpathSync, rmSync, writeFileSync } from 'node:fs'
import { tmpdir } from 'node:os'
import { join, relative, resolve } from 'node:path'
import { parseArgs } from 'node:util'
import { fileURLToPath } from 'node:url'
import ts from 'typescript'
import {
  analyzeEffectsSource,
  auditJellyCoverage,
  inspectJellyProject,
} from '../../packages/eslint-plugin-cordis/lib/analyzer/index.js'
import { analyzeJelly } from '../../packages/eslint-plugin-cordis/lib/analyzer/jelly-engine.js'
import { parseProject } from '../../packages/eslint-plugin-cordis/lib/analyzer/project.js'

const script = fileURLToPath(import.meta.url)
const root = realpathSync(fileURLToPath(new URL('../../', import.meta.url)))
const entry = 'examples/lifecycle-effects/main.ts'
const authored = 'examples/lifecycle-effects/app.ts'
const config = resolve(root, 'examples/lifecycle-effects/tsconfig.json')
const route = '/notes'
const absent = [404, { error: 'route unavailable' }]
const hash = (input) => createHash('sha256').update(input).digest('hex')

const sameSpan = (left, right) =>
  left?.file === right.file &&
  left.start === right.start &&
  left.end === right.end &&
  left.sha256 === right.sha256
const relativeSpan = (span) => ({ ...span, file: relative(root, span.file) })

function single(rows, condition, description) {
  const matches = rows.filter(condition)
  assert.equal(matches.length, 1, description)
  return matches[0]
}

function descendants(root, matches) {
  const result = []
  function visit(node) {
    if (matches(node)) result.push(node)
    ts.forEachChild(node, visit)
  }
  visit(root)
  return result
}

function authoredSubjects(source) {
  const file = realpathSync(source.fileName)
  const sha256 = hash(source.text)
  const span = (node) => ({ file, sha256, start: node.getStart(source), end: node.getEnd() })
  const variables = descendants(source, ts.isVariableDeclaration)
  const component = single(variables, (node) => node.name.getText(source) === 'Database').initializer
  const notes = single(variables, (node) => node.name.getText(source) === 'Notes').initializer
  assert.ok(ts.isCallExpression(component) && ts.isCallExpression(notes))
  assert.equal(notes.expression.getText(source), 'withIdentity')
  const service = notes.arguments[1]
  assert.ok(ts.isCallExpression(service))
  assert.equal(service.expression.getText(source), 'defineService')
  const activation = component.arguments[1]
  assert.ok(ts.isArrowFunction(activation))
  const [start, acquire, provide] = ['ctx.start', 'startup.acquire', 'startup.provide'].map((name) =>
    single(
      descendants(activation, ts.isCallExpression),
      ({ expression }) => expression.getText(source) === name,
      name,
    ),
  )
  const task = start.arguments[0]
  assert.ok(ts.isArrowFunction(task) && ts.isObjectLiteralExpression(acquire.arguments[0]))
  const acquireMethod = single(
    acquire.arguments[0].properties,
    (node) => ts.isMethodDeclaration(node) && node.name.getText(source) === 'acquire',
  )
  const releaseMethod = single(
    descendants(activation, ts.isFunctionDeclaration),
    (node) => node.name?.getText(source) === 'release',
  )
  single(
    acquire.arguments[0].properties,
    (node) => ts.isShorthandPropertyAssignment(node) && node.name.text === 'release',
  )
  const lease = single(
    descendants(acquireMethod, ts.isVariableDeclaration),
    (node) => node.name.getText(source) === 'lease',
  ).initializer
  assert.ok(ts.isObjectLiteralExpression(lease))
  assert.equal(provide.arguments[0].getText(source), 'Notes')
  return {
    component: span(component),
    activation: span(activation),
    lease: span(lease),
    slots: [
      { kind: 'startup-task', site: span(start), target: span(task) },
      { kind: 'startup-acquire', site: span(acquire), target: span(acquireMethod) },
      { kind: 'startup-release', site: span(acquire), target: span(releaseMethod) },
      { kind: 'startup-provision', site: span(provide), target: span(service) },
    ],
  }
}

function receiptPositions(trace, generation, role) {
  const owned = trace.filter((row) => row.generation === generation)
  const reservation = single(owned, ({ kind }) => kind === 'startup-lease')
  const job = single(owned, ({ kind }) => kind === 'startup-job-end')
  assert.equal(job.job, reservation.job)
  assert.equal(job.successful, role === 'ready')
  const startActions = owned.filter(({ kind }) => kind === 'startup')
  assert.ok(startActions.every(({ ticket }) => ticket === reservation.ticket))
  assert.deepEqual(
    startActions.map(({ action }) => action),
    role === 'ready'
      ? ['start', 'acquired', 'prepared', 'claim', 'released']
      : role === 'refused'
        ? ['start', 'refused']
        : ['start', 'acquired', 'claim', 'released'],
  )
  const publish = owned.filter(({ kind }) => kind === 'publish')
  const provision = owned.filter(({ kind }) => kind === 'startup-provide')
  assert.equal(publish.length, role === 'ready' ? 1 : 0)
  assert.equal(provision.length, publish.length)
  const at = (predicate) => trace.indexOf(single(owned, predicate))
  const ordered = (positions) =>
    assert.ok(positions.every((position, index) => index === 0 || positions[index - 1] < position))
  const close = at(({ kind }) => kind === 'close')
  const finish = at(({ kind }) => kind === 'finish')
  const positions = (actions) =>
    actions.map((action) => at((row) => row.kind === 'startup' && row.action === action))
  const [start, ...completion] = positions(startActions.map(({ action }) => action))
  if (role === 'ready') {
    const [acquired, prepared, claim, released] = completion
    ordered([
      trace.indexOf(reservation),
      start,
      acquired,
      prepared,
      trace.indexOf(provision[0]),
      trace.indexOf(job),
      trace.indexOf(publish[0]),
      close,
      claim,
      released,
      finish,
    ])
  } else if (role === 'refused') {
    const [refused] = completion
    ordered([
      trace.indexOf(reservation),
      start,
      refused,
      trace.indexOf(job),
      at(({ kind }) => kind === 'fault'),
      close,
      finish,
    ])
  } else {
    const [acquired, claim, released] = completion
    ordered([
      trace.indexOf(reservation),
      start,
      close,
      acquired,
      trace.indexOf(job),
      claim,
      released,
      finish,
    ])
  }
  return {
    role,
    generation,
    ticket: reservation.ticket,
    token: reservation.token,
    actions: startActions.map(({ action }) => action),
    close,
    finish,
    published: publish.length === 1,
  }
}

async function observeNotebook(directory) {
  const { createNotesApplication } = await import('../../examples/lifecycle-effects/app.ts')
  const { DatabaseSync } = await import('node:sqlite')
  const gates = Array.from({ length: 3 }, () => ({
    entered: Promise.withResolvers(),
    resume: Promise.withResolvers(),
  }))
  const [ready, refused, late] = gates
  const failure = new Error('Notebook readiness refused during the second attempt')
  const filename = join(directory, 'notes.sqlite')
  const effects = []
  const app = createNotesApplication({
    filename,
    notebooks: [{ path: route, tenant: 'startup' }],
    traceLifecycle: true,
    onOpen: (generation) => effects.push([generation, 'open']),
    onClose: (generation) => effects.push([generation, 'close']),
    async beforeReady(generation, signal) {
      const { entered, resume } = gates[generation - 1]
      entered.resolve(signal)
      await resume.promise
      if (generation === 2) throw failure
    },
  })
  const { runtime, server, database } = app
  const state = () => runtime.inspect().instances.find(({ component }) => component === 'SQLite notes')
  const handles = [...app.notebooks, database, app.http]
  const pending = []
  const http = []
  async function request(options) {
    const response = await fetch('http://127.0.0.1:' + server.address().port + route, options)
    const result = [response.status, await response.json()]
    http.push(result)
    return result
  }
  try {
    const listening = once(server, 'listening')
    server.listen(0, '127.0.0.1')
    await listening
    await ready.entered.promise
    assert.equal(state().phase, 'starting')
    const initial = state().generation
    assert.deepEqual(await request(), absent)
    ready.resume.resolve()
    await runtime.settle()
    assert.deepEqual(await request(), [200, { before: 1, generation: 1, notes: [], searchable: false }])
    const note = { id: 1, tenant: 'startup', text: 'persisted through startup compensation' }
    assert.deepEqual(
      await request({
        method: 'POST',
        headers: { 'content-type': 'application/json' },
        body: JSON.stringify({ text: note.text }),
      }),
      [201, note],
    )

    const failing = runtime.restart(database)
    pending.push(failing)
    await refused.entered.promise
    const failed = state().generation
    assert.deepEqual(await request(), absent)
    refused.resume.resolve()
    await failing
    assert.equal(state().failure, failure)
    assert.deepEqual(await request(), absent)

    const changing = runtime.restart(database)
    pending.push(changing)
    const signal = await late.entered.promise
    const obsolete = state().generation
    assert.equal(signal.aborted, false)
    runtime.requestDispose(database)
    let disposed = false
    const disposing = runtime.dispose(database).then(() => {
      disposed = true
    })
    pending.push(disposing)
    assert.equal(signal.aborted, true)
    assert.deepEqual(await request(), absent)
    assert.equal(disposed, false)
    assert.deepEqual(effects, [
      [1, 'open'],
      [1, 'close'],
      [2, 'open'],
      [2, 'close'],
      [3, 'open'],
    ])
    late.resume.resolve()
    await Promise.all(pending)
    assert.deepEqual(await request(), absent)
    assert.deepEqual(effects, [
      [1, 'open'],
      [1, 'close'],
      [2, 'open'],
      [2, 'close'],
      [3, 'open'],
      [3, 'close'],
    ])

    const saved = new DatabaseSync(filename, { readOnly: true })
    try {
      assert.deepEqual(
        saved
          .prepare('SELECT id, tenant, text FROM notes')
          .all()
          .map((row) => ({ ...row })),
        [note],
      )
    } finally {
      saved.close()
    }
    for (const handle of handles) await runtime.dispose(handle)
    assert.deepEqual(runtime.inspect(), { instances: [], cleanupFailures: [] })
    const trace = runtime.takeLifecycleTrace()
    const roles = [
      ['ready', initial],
      ['refused', failed],
      ['late', obsolete],
    ].map(([role, generation]) => receiptPositions(trace, generation, role))
    assert.equal(new Set(roles.map(({ token }) => token)).size, roles.length)
    return { receipts: trace.length, roles, effects, http, trace }
  } finally {
    for (const { resume } of gates) resume.resolve()
    await Promise.allSettled(pending)
    if (server.listening) {
      const closed = once(server, 'close')
      server.close()
      await closed
    }
    for (const handle of handles) await runtime.dispose(handle)
  }
}

async function observeStartup(directory) {
  const notebook = await observeNotebook(directory)
  const { runStructuredStartupEvidence } =
    await import('../../verification/conformance/structured-startup-evidence.mjs')
  const api = await import('../../packages/cordis-safe/lib/index.js')
  const structured = await runStructuredStartupEvidence(api)
  return {
    notebook,
    blueGreen: {
      receipts: structured.trace.length,
      stages: structured.stages,
      actions: structured.actions,
      replayProbes: structured.probes,
    },
  }
}

function oracleProbe() {
  const run = spawnSync(process.execPath, [script, '--runtime-oracle'], {
    encoding: 'utf8',
    timeout: 90_000,
    maxBuffer: 4 * 1024 * 1024,
  })
  if (run.error) throw run.error
  assert.equal(run.status, 0, run.stderr + run.stdout)
  return JSON.parse(run.stdout)
}

async function measure(run) {
  const start = performance.now()
  return { result: await run(), elapsedMs: Number((performance.now() - start).toFixed(1)) }
}

function projectGraph(rows, subjects) {
  return subjects.slots.map(({ kind, site, target }) => {
    const row = rows.find((entry) => sameSpan(entry.site, site))
    return {
      kind,
      site: relativeSpan(site),
      target: relativeSpan(target),
      matched: row?.targets.some((candidate) => sameSpan(candidate, target)) ?? false,
      targets: (row?.targets ?? []).map(relativeSpan),
    }
  })
}

function callbackMatches(graph) {
  const callbacks = graph.filter(({ kind }) => kind === 'startup-task' || kind === 'startup-acquire')
  return { matched: callbacks.filter(({ matched }) => matched).length, expected: callbacks.length }
}

export async function compareNotebookStartup(engineDir, { candidateOutput } = {}) {
  const { inspectStartupCoverage, refineStartups } =
    await import('../../packages/eslint-plugin-cordis/lib/analyzer/jelly-startup-coverage.js')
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
  const [task, acquire, release, publication] = subjects.slots
  const a = await measure(() => analyzeEffectsSource(program, source))
  const grounds = inspectStartupCoverage(program)
  const sourceStartup = a.result.obligations.filter(
    ({ phase, line }) =>
      phase === 'startup-scope' &&
      line === source.getLineAndCharacterOfPosition(task.site.start).line + 1,
  )
  assert.ok(sourceStartup.length)
  assert.ok(sourceStartup.every(({ verdict }) => verdict === 'unknown'))

  const b = await measure(() =>
    analyzeJelly({
      engineDir,
      baseDir: root,
      projectConfig: config,
      entries: [entry],
      queries: [task.site, acquire.site, publication.site],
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
  const augmented = c.result
  assert.deepEqual(b.result.engine, augmented.engine.engine)
  assert.equal(b.result.diagnostics.incomplete, false)
  assert.equal(augmented.engine.diagnostics.incomplete, false)
  const raw = projectGraph(b.result.raw, subjects)
  const modeled = projectGraph(augmented.engine.augmented, subjects)
  assert.deepEqual(projectGraph(augmented.engine.raw, subjects), raw)
  assert.deepEqual(callbackMatches(raw), { matched: 1, expected: 2 })
  assert.deepEqual(callbackMatches(modeled), { matched: 2, expected: 2 })
  const declared = single(grounds.startups, (item) => sameSpan(item.site, task.site))
  const flow = single(grounds.flows, (item) => sameSpan(item.site, task.site))
  assert.ok(
    sameSpan(flow.component, subjects.component) &&
      sameSpan(flow.activation, subjects.activation) &&
      sameSpan(flow.entry, task.target),
  )
  const [expectedDriver] = flow.drivers
  assert.equal(flow.drivers.length, 1)
  assert.ok(
    sameSpan(expectedDriver.site, acquire.site) &&
      sameSpan(expectedDriver.acquire, acquire.target) &&
      sameSpan(expectedDriver.release, release.target) &&
      sameSpan(expectedDriver.lease, subjects.lease),
  )
  assert.equal(flow.provisions.length, 1)
  assert.ok(
    sameSpan(flow.provisions[0].site, publication.site) &&
      sameSpan(flow.provisions[0].service, publication.target),
  )
  const row = single(augmented.engine.startupDeliveries, (item) => sameSpan(item.site, task.site))
  const driver = single(row.drivers, (item) => sameSpan(item.site, acquire.site))
  assert.equal(row.status, 'flowed')
  assert.equal(driver.acquireStatus, 'flowed')
  assert.equal(driver.releaseStatus, 'flowed')
  assert.ok(
    sameSpan(driver.acquire, acquire.target) &&
      sameSpan(driver.release, release.target) &&
      sameSpan(driver.lease, subjects.lease) &&
      driver.values.some((value) => sameSpan(value, subjects.lease)),
  )
  const staged = single(row.provisions, (item) => sameSpan(item.site, publication.site))
  assert.equal(staged.status, 'flowed')
  assert.ok(sameSpan(staged.service, publication.target))

  function refine(graph) {
    const coverage = auditJellyCoverage(grounds.demands, graph)
    const [item] = refineStartups([declared], coverage)
    return item
  }
  const d = await measure(() => refine(augmented.engine))
  assert.equal(d.result.verdict, 'verified')
  assert.equal(d.result.conditionalOn, 'runtime-admits-exact-startup')
  assert.deepEqual(d.result.assumptions, [
    'exact-cordis-api',
    'non-thenable-fresh-startup-lease',
    'standard-promise-semantics',
  ])
  assert.equal(d.result.slots.length, subjects.slots.length)
  for (const { kind, site, target } of subjects.slots) {
    single(
      d.result.slots,
      ({ demand, status }) =>
        demand.relation === kind &&
        status === 'covered' &&
        sameSpan(demand.site, site) &&
        sameSpan(demand.evidence.target, target),
      kind,
    )
  }
  const production = single(augmented.startups, (item) => sameSpan(item.source.site, task.site))
  assert.deepEqual(production, d.result)

  const mutations = [
    { changed: 'startup-task', expectedGap: 'startup-task', replacement: { ...row, status: 'open' } },
    {
      changed: 'startup-acquire',
      expectedGap: 'startup-acquire',
      replacement: { ...row, drivers: [{ ...driver, acquireStatus: 'open' }] },
    },
    {
      changed: 'startup-release',
      expectedGap: 'startup-release',
      replacement: { ...row, drivers: [{ ...driver, releaseStatus: 'open' }] },
    },
    {
      changed: 'startup-provision',
      expectedGap: 'startup-provision',
      replacement: { ...row, provisions: [{ ...staged, status: 'open' }] },
    },
    {
      changed: 'wrong lease allocation',
      expectedGap: 'startup-release',
      replacement: { ...row, drivers: [{ ...driver, lease: task.target, values: [task.target] }] },
    },
    {
      changed: 'wrong staged service',
      expectedGap: 'startup-provision',
      replacement: { ...row, provisions: [{ ...staged, service: subjects.component }] },
    },
  ]
  const controls = mutations.map(({ changed, expectedGap, replacement }) => {
    const graph = {
      ...augmented.engine,
      startupDeliveries: augmented.engine.startupDeliveries.map((item) =>
        item === row ? replacement : item,
      ),
    }
    const result = refine(graph)
    assert.equal(result.verdict, 'unknown', changed)
    assert.equal(result.missing, expectedGap, changed)
    return { changed, verdict: result.verdict, missing: result.missing }
  })

  const oracle = oracleProbe()
  if (candidateOutput) writeFileSync(candidateOutput, JSON.stringify(augmented) + '\n')
  return {
    schema: 1,
    node: process.version,
    typescript: ts.version,
    jelly: b.result.engine,
    inputDigests: Object.fromEntries(
      [
        authored,
        entry,
        'packages/cordis-safe/lib/effects/runtime.js',
        'packages/cordis-safe/lib/effects/startup-scope.js',
      ].map((file) => [file, hash(readFileSync(resolve(root, file)))]),
    ),
    A: {
      verdict: a.result.verdict,
      elapsedMs: a.elapsedMs,
      startup: sourceStartup.map(({ check, verdict }) => ({ check, verdict })),
    },
    B: {
      property: 'unknown',
      elapsedMs: b.elapsedMs,
      callbackTargets: callbackMatches(raw),
      graph: raw,
      diagnostics: b.result.diagnostics,
    },
    C: {
      property: 'unknown',
      elapsedMs: c.elapsedMs,
      callbackTargets: callbackMatches(modeled),
      graph: modeled,
      typedDelivery: {
        task: row.status,
        acquire: driver.acquireStatus,
        release: driver.releaseStatus,
        provision: staged.status,
      },
      diagnostics: augmented.engine.diagnostics,
    },
    D: {
      verdict: d.result.verdict,
      conditionalOn: d.result.conditionalOn,
      assumptions: d.result.assumptions,
      elapsedMs: d.elapsedMs,
      controls,
      slots: d.result.slots.map(({ kind, status }) => ({ kind, status })),
    },
    oracle,
  }
}

if (process.argv[1] && realpathSync(process.argv[1]) === script) {
  if (process.argv[2] === '--runtime-oracle') {
    const directory = mkdtempSync(join(tmpdir(), 'cordis-notebook-startup-'))
    try {
      process.stdout.write(JSON.stringify(await observeStartup(directory)) + '\n')
    } finally {
      rmSync(directory, { recursive: true, force: true })
    }
  } else {
    const { values } = parseArgs({
      options: {
        jelly: { type: 'string' },
        output: { type: 'string' },
        'candidate-output': { type: 'string' },
      },
    })
    if (!values.jelly) throw new TypeError('Supply --jelly <checkout> for the pinned Jelly engine.')
    const result = await compareNotebookStartup(resolve(values.jelly), {
      candidateOutput: values['candidate-output'],
    })
    const encoded = JSON.stringify(result, null, 2) + '\n'
    if (values.output) writeFileSync(values.output, encoded)
    else process.stdout.write(encoded)
  }
}
