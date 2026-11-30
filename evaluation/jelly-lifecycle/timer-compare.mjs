import assert from 'node:assert/strict'
import { spawnSync } from 'node:child_process'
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
import { analyzeJelly } from '../../packages/eslint-plugin-cordis/lib/analyzer/jelly-engine.js'
import { parseProject } from '../../packages/eslint-plugin-cordis/lib/analyzer/project.js'

const script = fileURLToPath(import.meta.url)
const root = realpathSync(fileURLToPath(new URL('../../', import.meta.url)))
const entry = 'examples/lifecycle-effects/main.ts'
const authored = 'examples/lifecycle-effects/app.ts'
const config = resolve(root, 'examples/lifecycle-effects/tsconfig.json')
const hash = (input) => createHash('sha256').update(input).digest('hex')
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
  function initializer(name) {
    const node = single(variables, (node) => node.name.getText(source) === name, name).initializer
    assert.ok(ts.isCallExpression(node))
    return node
  }
  function call(root, name) {
    return single(
      descendants(root, ts.isCallExpression),
      ({ expression }) => expression.getText(source) === name,
      name,
    )
  }
  const component = initializer('Observer')
  const activation = component.arguments[1]
  assert.ok(ts.isArrowFunction(activation))
  const interval = call(activation, 'ctx.interval')
  const [delay, task, options] = interval.arguments
  assert.ok(ts.isArrowFunction(task))
  assert.equal(options.getText(source), '{ ref: false }')

  const use = call(task, 'scope.use')
  assert.equal(use.arguments[0].getText(source), 'Notes')
  const member = 'generation'
  const operation = call(task, 'scope.use(Notes).generation')
  const signal = single(
    descendants(task, ts.isPropertyAccessExpression),
    (node) => node.getText(source) === 'scope.signal',
    'timer invocation signal',
  )

  const notes = initializer('Notes')
  assert.equal(notes.expression.getText(source), 'withIdentity')
  const service = call(notes, 'defineService')
  const provision = call(initializer('Database'), 'startup.provide')
  assert.equal(provision.arguments[0].getText(source), 'Notes')
  const implementations = provision.arguments[1]
  assert.ok(ts.isObjectLiteralExpression(implementations))
  const implementation = single(
    implementations.properties,
    (node) => ts.isPropertyAssignment(node) && node.name.getText(source) === member,
    'SQLite generation implementation',
  ).initializer
  assert.ok(ts.isArrowFunction(implementation))

  return {
    origin: {
      site: span(interval),
      component: span(component),
      activation: span(activation),
      delay: span(delay),
      options: span(options),
      entry: span(task),
      signals: [span(signal)],
      kind: 'interval',
      ref: false,
    },
    operation: {
      site: span(operation),
      use: span(use),
      service: span(service),
      provision: span(provision),
      member,
      entry: span(implementation),
    },
  }
}

function assertOrdered(positions, description) {
  assert.ok(
    positions.every((position, index) => index === 0 || positions[index - 1] < position),
    description,
  )
}

function timerReceipts(trace, ownership) {
  const { generation, token, timer } = ownership
  const at = (condition, description) => trace.indexOf(single(trace, condition, description))
  const forOwner = (kind) => (row) => row.kind === kind && row.generation === generation
  const ownedAt = trace.indexOf(ownership)
  const begin = single(trace, forOwner('begin'), 'timer owner activation')
  const publish = trace.findIndex(forOwner('publish'))
  const close = at((row) => row.kind === 'close' && row.generations.includes(generation), 'Close')
  const clean = at(forOwner('clean'), 'timer owner cleanup')
  const claim = at((row) => forOwner('claim')(row) && row.token === token, 'exact timer claim')
  const undo = at((row) => forOwner('undo')(row) && row.token === token, 'exact timer undo')
  const finish = at(forOwner('finish'), 'timer owner finish')
  const calls = trace.filter((row) => row.kind === 'timer-call' && row.owner === generation)

  assertOrdered([trace.indexOf(begin), ownedAt, close, clean, claim, undo, finish], 'timer retirement')
  if (publish >= 0) assertOrdered([ownedAt, publish, close], 'ownership before publication')
  if (timer.mode === 'timeout') assert.ok(calls.length <= 1)
  let previousAck = publish
  const deliveries = calls.map((call) => {
    assert.notEqual(publish, -1, 'unpublished timer admitted a callback')
    assert.equal(call.timer, token, 'timer uses the exact owned token')
    assert.equal(call.registry, generation, 'timer uses its own registry generation')
    assert.deepEqual(call.providers, begin.view, 'timer captured the committed dependency view')
    assert.equal(new Set(call.pins).size, call.pins.length, 'timer pins contain a duplicate')
    assert.deepEqual(
      new Set(call.pins),
      new Set([generation, ...call.providers.map(([, provider]) => provider), ...call.ancestors]),
      'timer pins contain exactly the owner, captured providers and ancestors',
    )
    const admitted = trace.indexOf(call)
    const ack = at((row) => row.kind === 'ack' && row.call === call.call, 'exact acknowledgement')
    const actions = trace.filter((row) => row.kind === 'invocation' && row.call === call.call)
    const actionAt = (kind) =>
      trace.indexOf(single(actions, ({ action }) => action.kind === kind, kind))
    assertOrdered(
      [previousAck, admitted, actionAt('body-end'), actionAt('scope-closed'), ack, clean],
      'one in-flight body through scope close and ACK before cleanup',
    )
    assert.ok(admitted < close, 'no admission after Close')
    previousAck = ack
    return { call: call.call, admitted, ack, actions }
  })
  return {
    generation,
    instance: begin.instance,
    token,
    timer,
    providers: begin.view,
    ownedAt,
    publish,
    close,
    clean,
    claim,
    undo,
    finish,
    deliveries,
  }
}

function summarizeNotebook({ trace, batches, probes }) {
  assert.deepEqual(batches, [
    ['timer', [1]],
    ['shutdown', [2]],
    ['timer', [3]],
  ])
  const ownership = trace.filter(({ kind, timer }) => kind === 'own' && timer)
  assert.equal(ownership.length, 2)
  const [old, replacement] = ownership.map((row) => timerReceipts(trace, row))
  assert.equal(old.instance, replacement.instance, 'restart retains the Observer instance')
  assert.notEqual(old.generation, replacement.generation)
  assert.notEqual(old.token, replacement.token)
  assert.deepEqual(old.timer, { mode: 'interval', delay: 1 })
  assert.deepEqual(replacement.timer, old.timer)
  assert.equal(old.providers.length, 1)
  assert.equal(replacement.providers.length, 1)
  const [[service, oldProvider]] = old.providers
  const [[replacementService, newProvider]] = replacement.providers
  assert.equal(service, replacementService)
  assert.notEqual(oldProvider, newProvider, 'restart must bind a fresh SQLite generation')
  const begin = (generation) =>
    single(trace, (row) => row.kind === 'begin' && row.generation === generation, 'provider begin')
  assert.equal(begin(oldProvider).instance, begin(newProvider).instance)

  const productiveCall = (timer) => {
    const delivery = single(
      timer.deliveries,
      ({ actions }) => actions.some(({ action }) => action.kind === 'call-start'),
      'productive batch with a scoped SQLite operation',
    )
    const start = single(delivery.actions, ({ action }) => action.kind === 'call-start')
    assert.deepEqual(start.action.provider, timer.providers[0])
    const finish = single(
      delivery.actions,
      ({ action }) => action.kind === 'operation-finish' && action.ticket === start.action.ticket,
    )
    assertOrdered(
      [delivery.admitted, trace.indexOf(start), trace.indexOf(finish), delivery.ack],
      'operation started and finished inside admitted timer call',
    )
    return delivery
  }
  const oldCall = productiveCall(old)
  const newCall = productiveCall(replacement)
  const signal = single(oldCall.actions, ({ action }) => action.kind === 'signal')
  const at = (condition, description) => trace.indexOf(single(trace, condition, description))
  const providerClose = at(({ kind, generation }) => kind === 'close' && generation === oldProvider)
  const providerClean = at(({ kind, generation }) => kind === 'clean' && generation === oldProvider)
  const providerFinish = at(({ kind, generation }) => kind === 'finish' && generation === oldProvider)
  const newProviderPublish = at(
    ({ kind, generation }) => kind === 'publish' && generation === newProvider,
  )
  assertOrdered(
    [
      old.publish,
      oldCall.admitted,
      providerClose,
      old.close,
      trace.indexOf(signal),
      oldCall.ack,
      old.claim,
      old.undo,
      old.finish,
      providerClean,
      providerFinish,
      newProviderPublish,
      replacement.publish,
      newCall.admitted,
    ],
    'old batch drains before exact retirement and replacement admission',
  )
  return {
    receipts: trace.length,
    batches,
    old,
    replacement,
    providerClose,
    providerClean,
    providerFinish,
    newProviderPublish,
    negativeReplayInputs: probes.map(({ reason }) => reason),
  }
}

function summarizeFence({ trace, ledger, probes }) {
  const ownership = trace.filter(({ kind, timer }) => kind === 'own' && timer)
  assert.equal(ownership.length, 3)
  assert.equal(new Set(ownership.map(({ token }) => token)).size, 3)
  const [retired, unpublished, peer] = ownership.map((row) => timerReceipts(trace, row))
  for (const timer of [retired, unpublished, peer]) {
    assert.deepEqual(timer.timer, { mode: 'timeout', delay: 1 })
  }
  assert.ok(retired.publish >= 0, 'the selected native timer was armed')
  assert.equal(retired.deliveries.length, 0)
  assert.equal(unpublished.publish, -1, 'the rejected timer was never armed')
  assert.equal(unpublished.deliveries.length, 0)
  const fault = trace.indexOf(
    single(
      trace,
      ({ kind, generation }) => kind === 'fault' && generation === unpublished.generation,
      'unpublished timer owner fault',
    ),
  )
  assertOrdered([unpublished.ownedAt, fault, unpublished.close], 'failure before retirement')
  assert.equal(peer.deliveries.length, 1)
  assert.deepEqual(
    ledger.filter(([kind]) => kind === 'body'),
    [['body', 'peer']],
  )
  return {
    receipts: trace.length,
    ledger,
    retired,
    unpublished,
    peer,
    negativeReplayInputs: probes.map(({ reason }) => reason),
  }
}

async function observeTimers() {
  const api = await import('../../packages/cordis-safe/lib/index.js')
  const { createNotesApplication } = await import('../../examples/lifecycle-effects/app.ts')
  const { runManagedNotebookTimerEvidence, runManagedTimerFenceEvidence } =
    await import('../../verification/conformance/managed-timer-evidence.mjs')
  return {
    notebook: summarizeNotebook(await runManagedNotebookTimerEvidence(createNotesApplication)),
    fence: summarizeFence(await runManagedTimerFenceEvidence(api)),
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

function sameSpan(left, right) {
  return (
    !!left &&
    !!right &&
    left.file === right.file &&
    left.start === right.start &&
    left.end === right.end &&
    left.sha256 === right.sha256
  )
}

function projectGraph(rows, subjects) {
  return subjects.map(({ relation, site, entry }) => {
    const row = rows.find((row) => sameSpan(row.site, site))
    return {
      relation,
      site: relativeSpan(site),
      target: relativeSpan(entry),
      matched: row?.targets.some((candidate) => sameSpan(candidate, entry)) ?? false,
      targets: (row?.targets ?? []).map(relativeSpan),
      status: row?.status,
      external: row?.external,
    }
  })
}

export async function compareNotebookTimers(engineDir, { candidateOutput } = {}) {
  const { inspectTimerCoverage, refineTimers } =
    await import('../../packages/eslint-plugin-cordis/lib/analyzer/jelly-timer-coverage.js')
  const parsed = parseProject(config)
  const program = ts.createProgram({
    rootNames: parsed.fileNames,
    options: parsed.options,
    projectReferences: parsed.projectReferences,
  })
  assert.deepEqual(ts.getPreEmitDiagnostics(program), [])
  const source = program.getSourceFile(resolve(root, authored))
  assert.ok(source)
  const { origin, operation } = authoredSubjects(source)
  const subjects = [
    { relation: 'timer-task', site: origin.site, entry: origin.entry },
    { relation: 'timer-operation', site: operation.site, entry: operation.entry },
  ]
  const a = await measure(() => analyzeEffectsSource(program, source))
  const baseline = a.result.obligations.filter(
    ({ phase, line }) =>
      phase === 'handler' &&
      line >= source.getLineAndCharacterOfPosition(origin.entry.start).line + 1 &&
      line <= source.getLineAndCharacterOfPosition(origin.entry.end).line + 1,
  )
  assert.ok(baseline.some(({ check }) => check === 'scope-lifetime'))
  assert.ok(baseline.every(({ verdict }) => verdict === 'unknown'))

  const b = await measure(() =>
    analyzeJelly({
      engineDir,
      baseDir: root,
      projectConfig: config,
      entries: [entry],
      queries: subjects.map(({ site }) => site),
      timeoutSeconds: 90,
    }),
  )
  const c = await measure(() =>
    inspectJellyProject(config, {
      engineDir,
      baseDir: root,
      entry,
      timers: true,
      timeoutSeconds: 90,
    }),
  )
  const candidates = c.result
  assert.deepEqual(b.result.engine, candidates.engine.engine)
  assert.equal(b.result.diagnostics.incomplete, false)
  assert.equal(candidates.engine.diagnostics.incomplete, false)
  const raw = projectGraph(b.result.raw, subjects)
  const modeled = projectGraph(candidates.engine.augmented, subjects)
  assert.deepEqual(projectGraph(candidates.engine.raw, subjects), raw)
  assert.deepEqual(
    raw.map(({ matched }) => matched),
    [true, false],
  )
  assert.deepEqual(
    modeled.map(({ matched }) => matched),
    [true, true],
  )

  const grounds = inspectTimerCoverage(program)
  const expected = { ...origin, operations: [operation] }
  const ground = single(grounds.flows, ({ site }) => sameSpan(site, origin.site), 'source timer')
  assert.deepEqual(ground, expected)
  const declared = single(
    grounds.timers,
    ({ site }) => sameSpan(site, origin.site),
    'timer verdict input',
  )
  const observed = single(
    candidates.engine.timerDeliveries,
    ({ site }) => sameSpan(site, origin.site),
    'Jelly timer delivery',
  )
  assert.equal(observed.status, 'flowed')
  const delivered = single(
    observed.operations,
    ({ site }) => sameSpan(site, operation.site),
    'Jelly timer operation',
  )
  assert.equal(delivered.status, 'flowed')
  for (const key of ['site', 'entry', 'component', 'activation', 'delay', 'options']) {
    assert.ok(sameSpan(observed[key], origin[key]), key)
  }
  for (const key of ['site', 'use', 'service', 'provision', 'entry']) {
    assert.ok(sameSpan(delivered[key], operation[key]), key)
  }
  assert.equal(observed.kind, origin.kind)
  assert.equal(observed.ref, origin.ref)
  assert.equal(delivered.member, operation.member)
  assert.deepEqual(observed.signals, origin.signals)

  function refine(graph) {
    const coverage = auditJellyCoverage(grounds.demands, graph)
    return refineTimers([declared], coverage)[0]
  }
  const d = await measure(() => refine(candidates.engine))
  assert.equal(d.result.verdict, 'verified')
  assert.equal(d.result.conditionalOn, 'runtime-admits-exact-timer')
  assert.deepEqual(d.result.assumptions, [
    'exact-cordis-api',
    'runtime-validated-timer-delay',
    'runtime-selects-authored-provider',
  ])
  assert.equal(d.result.slots.length, subjects.length)
  for (const { relation, site, entry } of subjects) {
    single(
      d.result.slots,
      ({ demand, status }) =>
        demand.relation === relation &&
        status === 'covered' &&
        sameSpan(demand.site, site) &&
        sameSpan(demand.evidence.target, entry),
      relation,
    )
  }
  const production = single(candidates.timers, (item) => sameSpan(item.source.site, origin.site))
  assert.deepEqual(production, d.result)

  const changes = [
    ['task delivery opened', 'timer-task', { ...observed, status: 'open' }],
    ['timer delay changed', 'timer-task', { ...observed, delay: origin.entry }],
    ['timer ref changed', 'timer-task', { ...observed, ref: true }],
    [
      'provider delivery opened',
      'timer-operation',
      { ...observed, operations: [{ ...delivered, status: 'open' }] },
    ],
    [
      'provider member changed',
      'timer-operation',
      { ...observed, operations: [{ ...delivered, member: 'list' }] },
    ],
    [
      'provider provision changed',
      'timer-operation',
      { ...observed, operations: [{ ...delivered, provision: origin.component }] },
    ],
  ]
  function expectUnknown(changed, missing, changes) {
    const result = refine({ ...candidates.engine, ...changes })
    assert.equal(result.verdict, 'unknown', changed)
    assert.equal(result.missing, missing, changed)
    return { changed, verdict: result.verdict, missing: result.missing }
  }
  const controls = changes.map(([changed, missing, replacement]) =>
    expectUnknown(changed, missing, {
      timerDeliveries: candidates.engine.timerDeliveries.map((row) =>
        row === observed ? replacement : row,
      ),
    }),
  )
  controls.push(
    expectUnknown('typed provider edge removed', 'timer-operation', {
      modeledCalls: candidates.engine.modeledCalls.filter(
        ({ kind, site }) => kind !== 'timer-operation' || !sameSpan(site, operation.site),
      ),
    }),
  )

  const oracle = oracleProbe()
  if (candidateOutput) writeFileSync(candidateOutput, JSON.stringify(candidates) + '\n')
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
    A: {
      property: 'unknown',
      elapsedMs: a.elapsedMs,
      timer: baseline.map(({ check, verdict }) => ({ check, verdict })),
    },
    B: {
      property: 'unknown',
      elapsedMs: b.elapsedMs,
      graph: raw,
      diagnostics: b.result.diagnostics,
    },
    C: {
      property: 'unknown',
      elapsedMs: c.elapsedMs,
      graph: modeled,
      typedDelivery: {
        task: observed.status,
        operation: delivered.status,
        kind: observed.kind,
        ref: observed.ref,
        signals: observed.signals.map(relativeSpan),
      },
      diagnostics: candidates.engine.diagnostics,
    },
    D: {
      verdict: d.result.verdict,
      conditionalOn: d.result.conditionalOn,
      assumptions: d.result.assumptions,
      elapsedMs: d.elapsedMs,
      controls,
      slots: d.result.slots.map(({ demand, status }) => ({ relation: demand.relation, status })),
    },
    oracle,
  }
}

if (process.argv[1] && realpathSync(process.argv[1]) === script) {
  if (process.argv[2] === '--runtime-oracle') {
    process.stdout.write(JSON.stringify(await observeTimers()) + '\n')
  } else {
    const { values } = parseArgs({
      options: {
        jelly: { type: 'string' },
        output: { type: 'string' },
        'candidate-output': { type: 'string' },
      },
    })
    if (!values.jelly) throw new TypeError('Supply --jelly <checkout> for the pinned Jelly engine.')
    const result = await compareNotebookTimers(resolve(values.jelly), {
      candidateOutput: values['candidate-output'],
    })
    const encoded = JSON.stringify(result, null, 2) + '\n'
    if (values.output) writeFileSync(values.output, encoded)
    else process.stdout.write(encoded)
  }
}
