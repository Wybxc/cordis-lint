import assert from 'node:assert/strict'
import { spawnSync } from 'node:child_process'
import { mkdtempSync, rmSync, writeFileSync } from 'node:fs'
import { join } from 'node:path'
import test from 'node:test'
import { fileURLToPath } from 'node:url'
import { analyzeEffectsSource } from 'eslint-plugin-cordis/analyzer'
import ts from 'typescript'

const directory = fileURLToPath(new URL('.', import.meta.url))
const preamble = `
import assert from 'node:assert/strict'
import { callback, createLifecycleRuntime, defineComponent, defineService } from 'cordis-safe'
const Routes = defineService('routes', { run: callback<[string], string, string>() })
const Host = defineComponent({ name: 'host', exports: [Routes] }, ctx => ctx.provide(Routes))
`

function fixture(context, source) {
  const root = mkdtempSync(join(directory, '.cordis-test-async-ownership-'))
  context.after(() => rmSync(root, { recursive: true, force: true }))
  const file = join(root, 'main.ts')
  writeFileSync(file, source)
  const program = ts.createProgram([file], {
    module: ts.ModuleKind.NodeNext,
    target: ts.ScriptTarget.ES2022,
    types: ['node'],
    strict: true,
  })
  assert.deepEqual(
    ts.getPreEmitDiagnostics(program).map((issue) => issue.messageText),
    [],
  )
  const report = analyzeEffectsSource(program, program.getSourceFile(file))
  return {
    file,
    root,
    report,
    facts: report.obligations.filter(({ check }) => check === 'async-work-ownership'),
  }
}

test('actual invocation aliases distinguish acknowledged child work from ordinary promise joins', (context) => {
  const { facts, report } = fixture(
    context,
    preamble +
      `
function stop(): never { throw new Error('never schedules') }
function stopLength(): 'length' { return stop() }
function stopSignal(): 'signal' { return stop() }
defineComponent({ name: 'worker', requires: [Routes] }, ctx => {
  const routes = ctx.use(Routes)
  routes.run('managed helper', (_, scope) => {
    const current = scope
    const { withScope: fork } = current
    const submit = (begin: typeof fork, body: (child: typeof scope) => Promise<void>) => begin(body)
    void submit(fork, async child => { child.use(Routes) })
    return 'managed'
  })
  routes.run('local native join', async (_, scope) => {
    const current = scope
    const joined = () => current.use(Routes)
    await Promise.resolve().then(joined)
    return 'joined'
  })
  routes.run('opaque asynchronous tail', async (_, scope) => {
    const raw = () => scope.use(Routes)
    void Promise.resolve().then(raw)
    return 'possibly detached'
  })
  routes.run('shadowed intrinsic', (_, scope) => {
    const Promise = { resolve: () => ({ then: (_body: unknown) => 0 }) }
    void Promise.resolve().then(() => scope.use(Routes))
    return 'not standard'
  })
  routes.run('forged scope', (_, scope) => {
    const fake = ({ withScope(_body: unknown) {} }) as unknown as typeof scope
    fake.withScope(async child => { child.use(Routes) })
    return 'forged'
  })
  routes.run('reassigned scope', (_, scope) => {
    scope = ({ withScope(_body: unknown) {} }) as unknown as typeof scope
    scope.withScope(async child => { child.use(Routes) })
    return 'reassigned'
  })
  routes.run('throwing default before scheduling', (_, scope) => {
    const { signal: { reason = stop() } } = scope
    void Promise.resolve().then(() => scope.use(Routes))
    return 'unreachable'
  })
  routes.run('throwing scope parameter default', (_, { use, signal: { reason = stop() } }) => {
    queueMicrotask(() => use(Routes))
    return 'unreachable'
  })
  routes.run('throwing computed scope parameter', (_, { [stopSignal()]: _signal, use }) => {
    queueMicrotask(() => use(Routes))
    return 'unreachable'
  })
  routes.run('throwing request parameter', ({ [stopLength()]: _length }, scope) => {
    queueMicrotask(() => scope.use(Routes))
    return 'unreachable'
  })
  routes.run('conditionally owned despite a parameter default', (_, { withScope, signal: { reason = stop() } }) => {
    void withScope(async child => { child.use(Routes) })
    return 'conditionally admitted'
  })
  routes.run('scope method reassigned at entry', (_, {
    withScope,
    signal: { reason = (withScope = ((_: unknown) => Promise.resolve()) as typeof withScope) },
  }) => {
    void withScope(async child => { child.use(Routes) })
    return 'no authenticated method here'
  })
  routes.run('disjoint lifecycle signal', (_, scope) => {
    void Promise.resolve().then(() => scope.signal.aborted)
    return 'signal only'
  })
})
`,
  )
  assert.deepEqual(
    facts.map(({ verdict, evidence }) => [verdict, evidence.kind, evidence.ownership ?? null]),
    [
      ['verified', 'async-work-ownership', 'framework-child'],
      ['verified', 'async-work-ownership', 'source-joined'],
      ['unknown', 'direct-effect-source', null],
      ['unknown', 'direct-effect-source', null],
      ['unknown', 'direct-effect-source', null],
      ['unknown', 'direct-effect-source', null],
      ['unknown', 'direct-effect-source', null],
      ['unknown', 'direct-effect-source', null],
      ['unknown', 'direct-effect-source', null],
      ['verified', 'async-work-ownership', 'framework-child'],
      ['unknown', 'direct-effect-source', null],
    ],
  )
  assert.equal(facts[0].evidence.admission, 'conditional-on-success')
  assert.equal(facts[0].evidence.helpers.length, 1)
  assert.notEqual(facts[0].line, facts[0].evidence.site.line)
  assert.ok(Object.isFrozen(facts[0].evidence.site))
  assert.ok(Object.isFrozen(facts[0].evidence.helpers))
  assert.ok(
    report.obligations.some(({ phase, verdict }) => phase === 'local-scope' && verdict === 'unknown'),
  )
  assert.ok(!report.diagnostics.some(({ stableCode }) => stableCode === 'CL6008'))
})

test('synchronous raw microtask reaches a revoked scope while detached withScope drains', (context) => {
  const fixtureSource =
    preamble +
    `
let release!: () => void
const gate = new Promise<void>(resolve => { release = resolve })
let entered!: () => void
const start = new Promise<void>(resolve => { entered = resolve })
let lateFailure!: (value: unknown) => void
const late = new Promise<unknown>(resolve => { lateFailure = resolve })
let completed = false

const Layer = defineComponent({ name: 'layer', requires: [Routes] }, ctx => {
  const routes = ctx.use(Routes)
  routes.run('raw', (_, { use }) => {
    const borrow = use
    const work = () => borrow(Routes)
    void Promise.resolve().then(work)
    return 'raw'
  })
  routes.run('owned', (_, scope) => {
    const { withScope: fork } = scope
    void fork(async child => {
      entered()
      await gate
      child.use(Routes)
      completed = true
    })
    return 'owned'
  })
})
const runtime = createLifecycleRuntime({ roots: [Host, Layer] })
const host = runtime.install(Host, undefined)
const layer = runtime.install(Layer, undefined)
try {
  await runtime.settle()
  const routes = runtime.bind(Routes)
  process.once('unhandledRejection', lateFailure)
  assert.deepEqual(await routes.run('raw', ''), { kind: 'value', value: 'raw' })
  assert.match(String(await late), /Invocation scope is closed/)
  let acknowledged = false
  const held = routes.run('owned', '').then(result => {
    acknowledged = true
    return result
  })
  await start
  assert.equal(acknowledged, false)
  assert.equal(completed, false)
  release()
  assert.deepEqual(await held, { kind: 'value', value: 'owned' })
  assert.equal(completed, true)
  console.log('unowned callback revoked; managed child drained')
} finally {
  await runtime.dispose(layer)
  await runtime.dispose(host)
}
`
  const item = fixture(context, fixtureSource)
  const refusals = item.report.diagnostics.filter(({ stableCode }) => stableCode === 'CL6008')
  assert.equal(refusals.length, 1)
  const raw = item.facts.find(({ verdict }) => verdict === 'refuted')
  assert.equal(raw.evidence.property, 'detached-invocation-authority')
  assert.equal(raw.evidence.assumption, 'standard-scheduler-intrinsics')
  assert.equal(raw.evidence.sites.length, 2)
  assert.ok(item.facts.some(({ evidence }) => evidence.ownership === 'framework-child'))
  const completed = spawnSync(process.execPath, [item.file], {
    cwd: item.root,
    encoding: 'utf8',
    timeout: 5_000,
  })
  assert.ifError(completed.error)
  assert.equal(completed.status, 0, completed.stderr)
  assert.match(completed.stdout, /unowned callback revoked; managed child drained/)
})
