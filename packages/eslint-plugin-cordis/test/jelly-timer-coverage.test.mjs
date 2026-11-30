import assert from 'node:assert/strict'
import { mkdtempSync, readFileSync, rmSync, writeFileSync } from 'node:fs'
import { dirname, join } from 'node:path'
import { test } from 'node:test'
import { fileURLToPath } from 'node:url'
import ts from 'typescript'
import { auditJellyCoverageFacts } from '../lib/analyzer/jelly-coverage.js'
import { inspectTimerCoverage, refineTimers } from '../lib/analyzer/jelly-timer-coverage.js'

const fixture = `
import { defineComponent, defineService, operation } from 'cordis-safe'

const Notes = defineService('notes', { generation: operation<() => number>() })
defineComponent({ name: 'database', exports: [Notes] }, ctx => {
  ctx.start(async startup => {
    startup.provide(Notes, { generation: () => 1 })
  })
})
interface Config {
  readonly delay?: number
  record(generation: number, signal: AbortSignal): Promise<void>
}
defineComponent({ name: 'observer', requires: [Notes] }, (ctx, config: Config) => {
  ctx.interval(config.delay ?? 10, async scope => {
    if (scope.signal.aborted) return
    await config.record(scope.use(Notes).generation(), scope.signal)
  }, { ref: false })
})
`

function fromSource(context, input) {
  const directory = mkdtempSync(join(fileURLToPath(new URL('.', import.meta.url)), '.jelly-timer-'))
  context.after(() => rmSync(directory, { recursive: true, force: true }))
  const file = join(directory, 'timer.ts')
  writeFileSync(file, input)
  const program = ts.createProgram([file], {
    module: ts.ModuleKind.NodeNext,
    target: ts.ScriptTarget.ES2022,
    strict: true,
    types: ['node'],
  })
  assert.deepEqual(
    ts.getPreEmitDiagnostics(program).map(({ messageText }) => messageText),
    [],
  )
  return inspectTimerCoverage(program)
}

function sourceText(text, span) {
  return text.slice(span.start, span.end)
}

test('timer coverage binds authored ownership, delay, options and provider operation', (context) => {
  const { demands, flows, timers } = fromSource(context, fixture)
  assert.equal(timers.length, 1)
  assert.equal(flows.length, 1)
  const [flow] = flows
  const [operation] = flow.operations
  assert.equal(flow.kind, 'interval')
  assert.equal(flow.ref, false)
  assert.match(sourceText(fixture, flow.component), /^defineComponent\(\{ name: 'observer'/)
  assert.match(sourceText(fixture, flow.activation), /^\(ctx, config: Config\) =>/)
  assert.match(sourceText(fixture, flow.site), /^ctx\.interval\(/)
  assert.match(sourceText(fixture, flow.entry), /^async scope =>/)
  assert.equal(sourceText(fixture, flow.delay), 'config.delay ?? 10')
  assert.equal(sourceText(fixture, flow.options), '{ ref: false }')
  assert.deepEqual(
    flow.signals.map((span) => sourceText(fixture, span)),
    ['scope.signal', 'scope.signal'],
  )
  assert.equal(sourceText(fixture, operation.site), 'scope.use(Notes).generation()')
  assert.equal(sourceText(fixture, operation.use), 'scope.use(Notes)')
  assert.equal(
    sourceText(fixture, operation.service),
    "defineService('notes', { generation: operation<() => number>() })",
  )
  assert.equal(
    sourceText(fixture, operation.provision),
    'startup.provide(Notes, { generation: () => 1 })',
  )
  assert.equal(sourceText(fixture, operation.entry), '() => 1')
  assert.deepEqual(
    demands.map(({ relation }) => relation),
    ['timer-task', 'timer-operation'],
  )
  assert.deepEqual(demands[0].callers, [flow.component, flow.activation, flow.delay, flow.options])
  assert.deepEqual(demands[0].evidence, {
    kind: 'known',
    target: flow.entry,
    timer: { kind: 'interval', ref: false },
  })
  assert.deepEqual(demands[1].callers, [
    flow.site,
    flow.entry,
    operation.use,
    operation.service,
    operation.provision,
  ])
  assert.deepEqual(demands[1].evidence, {
    kind: 'known',
    target: operation.entry,
    member: 'generation',
  })

  const audit = auditJellyCoverageFacts(demands, demands)
  const [verified] = refineTimers(timers, audit)
  assert.equal(verified.verdict, 'verified')
  assert.equal(verified.conditionalOn, 'runtime-admits-exact-timer')
  assert.deepEqual(verified.assumptions, [
    'exact-cordis-api',
    'runtime-validated-timer-delay',
    'runtime-selects-authored-provider',
  ])
  for (const missing of demands) {
    const without = demands.filter((demand) => demand !== missing)
    const [result] = refineTimers(timers, auditJellyCoverageFacts(demands, without))
    assert.equal(result.verdict, 'unknown')
    assert.equal(result.missing, missing.relation)
  }
  for (const [index, replacement] of [
    [0, { ...demands[0].evidence, timer: { kind: 'timeout', ref: false } }],
    [0, { ...demands[0].evidence, timer: { kind: 'interval', ref: true } }],
    [0, { ...demands[0].evidence, target: flow.activation }],
    [1, { ...demands[1].evidence, member: 'other' }],
    [1, { ...demands[1].evidence, target: flow.entry }],
  ]) {
    const retained = demands.map((fact, position) =>
      position === index ? { ...fact, evidence: replacement } : fact,
    )
    const [result] = refineTimers(timers, auditJellyCoverageFacts(demands, retained))
    assert.equal(result.verdict, 'unknown')
    assert.equal(result.missing, demands[index].relation)
  }
  const [incomplete] = refineTimers(timers, auditJellyCoverageFacts(demands, demands, true))
  assert.equal(incomplete.verdict, 'unknown')
  assert.equal(incomplete.missing, 'timer-task')
  const [empty] = refineTimers([{ ...timers[0], demands: [] }], audit)
  assert.equal(empty.verdict, 'unknown')
  assert.equal(empty.missing, 'source')
})

test('timeout coverage accepts zero and omitted options without requiring a provider operation', (context) => {
  const { demands, flows, timers } = fromSource(
    context,
    fixture.replace(/ctx\.interval\([\s\S]*?, \{ ref: false \}\)/, 'ctx.timeout(0, () => {})'),
  )
  const [flow] = flows
  assert.equal(flow.kind, 'timeout')
  assert.equal(flow.ref, true)
  assert.equal(flow.options, undefined)
  assert.equal(flow.operations.length, 0)
  assert.equal(flow.signals.length, 0)
  assert.equal(demands.length, 1)
  assert.deepEqual(demands[0].callers, [flow.component, flow.activation, flow.delay])
  assert.equal(refineTimers(timers, auditJellyCoverageFacts(demands, demands))[0].verdict, 'verified')
})

test('timer source stays open for unsupported options, delay, scope and ambiguous providers', (context) => {
  for (const input of [
    fixture.replace('config.delay ?? 10', '0'),
    fixture.replace('config.delay ?? 10', '2_147_483_648'),
    fixture.replace('readonly delay?', 'delay?'),
    fixture.replace('{ ref: false }', '{ get ref() { return false } }'),
    fixture.replace('scope.use(Notes).generation()', 'scope.use(Notes).generation.call(null)'),
    fixture.replace(
      'if (scope.signal.aborted) return',
      'const alias = scope; if (alias.signal.aborted) return',
    ),
    fixture +
      `defineComponent({ name: 'competing', exports: [Notes] }, ctx => {
      ctx.provide(Notes, { generation: () => 2 })
    })`,
  ]) {
    const { demands, flows, timers } = fromSource(context, input)
    assert.equal(flows.length, 0)
    assert.equal(demands.length, 1)
    assert.equal(demands[0].evidence.kind, 'open')
    const [result] = refineTimers(timers, auditJellyCoverageFacts(demands, demands))
    assert.equal(result.verdict, 'unknown')
    assert.equal(result.missing, 'source')
  }
})

test('timer source coverage authenticates the Notebook Observer route', () => {
  const root = fileURLToPath(new URL('../../../', import.meta.url))
  const configFile = join(root, 'examples/lifecycle-effects/tsconfig.json')
  const app = join(dirname(configFile), 'app.ts')
  const { config } = ts.readConfigFile(configFile, ts.sys.readFile)
  const parsed = ts.parseJsonConfigFileContent(config, ts.sys, dirname(configFile))
  const program = ts.createProgram(parsed.fileNames, parsed.options)
  assert.deepEqual(
    ts.getPreEmitDiagnostics(program).map(({ messageText }) => messageText),
    [],
  )
  const text = readFileSync(app, 'utf8')
  const { demands, flows, timers } = inspectTimerCoverage(program)
  assert.equal(timers.length, 1, JSON.stringify(timers))
  assert.equal(flows.length, 1, JSON.stringify(timers))
  const [flow] = flows
  assert.equal(flow.kind, 'interval')
  assert.equal(flow.ref, false)
  assert.equal(sourceText(text, flow.delay), 'config.flushEveryMs ?? 1000')
  assert.equal(sourceText(text, flow.options), '{ ref: false }')
  assert.equal(flow.operations.length, 1)
  assert.equal(flow.signals.length, 1)
  assert.equal(sourceText(text, flow.signals[0]), 'scope.signal')
  const [operation] = flow.operations
  assert.equal(sourceText(text, operation.site), 'scope.use(Notes).generation()')
  assert.match(sourceText(text, operation.service), /^defineService\('notes database'/)
  assert.match(sourceText(text, operation.provision), /^startup\.provide\(Notes, \{/)
  assert.equal(sourceText(text, operation.entry), '() => generation')
  assert.equal(demands.length, 2)
})
