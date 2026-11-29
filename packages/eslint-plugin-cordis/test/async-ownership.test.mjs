import assert from 'node:assert/strict'
import { spawnSync } from 'node:child_process'
import { mkdtempSync, rmSync, writeFileSync } from 'node:fs'
import { join } from 'node:path'
import test from 'node:test'
import { fileURLToPath } from 'node:url'
import { analyzeEffectsSource } from 'eslint-plugin-cordis/analyzer'
import ts from 'typescript'
import { asyncOwnershipSites } from '../lib/analyzer/effects-async.js'
import { NativeProvenance } from '../lib/analyzer/native-provenance.js'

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
  const sourceFile = program.getSourceFile(file)
  const report = analyzeEffectsSource(program, sourceFile)
  return {
    file,
    root,
    program,
    sourceFile,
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

test('inline function expressions and arrows own the same genuine fork', (context) => {
  const cases = [
    ['arrows', ' (input, scope) =>', '() => input'],
    ['named handler', 'function registered(input, scope)', '() => input'],
    ['named child', '(input, scope) =>', 'function child() { return input }'],
    [
      'named handler and child',
      'function registered(input, scope)',
      'function child() { return input }',
    ],
  ]
  const registrations = cases
    .map(
      ([key, callback, child]) =>
        `routes.run(${JSON.stringify(key)}, ${callback} { return scope.withScope(${child}) })`,
    )
    .join('\n')
  const item = fixture(
    context,
    preamble +
      `
const Layer = defineComponent({ name: 'layer', requires: [Routes] }, function activate(ctx) {
  const routes = ctx.use(Routes)
  ${registrations}
})
const runtime = createLifecycleRuntime({ roots:[Host, Layer], traceLifecycle: true })
const host = runtime.install(Host, undefined)
const layer = runtime.install(Layer, undefined)
try {
  for (const key of ${JSON.stringify(cases.map(([key]) => key))}) {
    assert.deepEqual(await runtime.bind(Routes).run(key, 'same result'), {
      kind: 'value', value:'same result',
    })
  }
  const tape = runtime.takeLifecycleTrace()
  const calls = tape.filter(entry => entry.kind === 'call')
  const children = tape.filter(entry => entry.kind === 'local-scope')
  assert.equal(calls.length, 4)
  assert.deepEqual(children.map(({ parent }) => parent), calls.map(({ call }) => call))
  console.log('four equivalent invocation-to-child receipts')
} finally {
  await runtime.dispose(layer)
  await runtime.dispose(host)
}
`,
  )
  assert.deepEqual(
    item.facts.map(({ verdict, evidence }) => [verdict, evidence.ownership, evidence.admission]),
    cases.map(() => ['verified', 'framework-child', 'conditional-on-success']),
  )
  const completed = spawnSync(process.execPath, [item.file], {
    cwd: item.root,
    encoding: 'utf8',
    timeout: 5_000,
  })
  assert.ifError(completed.error)
  assert.equal(completed.status, 0, completed.stderr)
  assert.match(completed.stdout, /four equivalent invocation-to-child receipts/)
})

test('an ordinary callback must have the exact scoped entry and unobserved self identity', (context) => {
  const item = fixture(
    context,
    preamble +
      `
import type { CallScope } from 'cordis-safe'
type Scope = CallScope<typeof Routes, never>
type Request = Pick<Scope, 'withScope'>
const Alias = function addressable(_input: string, scope: Scope) {
  return scope.withScope(() => 'external')
}
const Custom = defineService('custom', { run: callback<[], Request, string>() })
const Layer = defineComponent({ name: 'layer', requires: [Routes] }, ctx => {
  const routes = ctx.use(Routes)
  routes.run('self-recursion', function self(input, scope): Promise<string> {
    if (input) return self('', { withScope: async () => 'recursive unmanaged' } as unknown as Scope)
    return scope.withScope(() => 'self-recursion')
  })
  routes.run('self-shorthand', function self(_input, scope) {
    void { self }
    return scope.withScope(() => 'self identity')
  })
  routes.run('arguments', function identity(_input, scope) {
    void arguments[1]
    return scope.withScope(() => 'dynamic argument access')
  })
  routes.run('named alias', Alias)
})
const HostOfCustom = defineComponent({ name: 'custom', exports: [Custom] }, ctx => {
  ctx.provide(Custom)
  ctx.use(Custom).run(function wrong(this: void, request, _scope) {
    return request.withScope(() => 'unmanaged')
  })
})
const runtime = createLifecycleRuntime({ roots: [Host, Layer, HostOfCustom], traceLifecycle: true })
const host = runtime.install(Host, undefined)
const handle = runtime.install(Layer, undefined)
const custom = runtime.install(HostOfCustom, undefined)
try {
  assert.deepEqual(await runtime.bind(Routes).run('self-recursion','reentry'), {
    kind: 'value', value: 'recursive unmanaged',
  })
  assert.deepEqual(await runtime.bind(Custom).run({
    withScope: async body => body({} as Scope),
  }), { kind: 'value', value: 'unmanaged' })
  assert.equal(runtime.takeLifecycleTrace().filter(({kind}) => kind === 'local-scope').length, 0)
  console.log('a TypeScript this parameter does not receive a runtime scope')
} finally {
  await runtime.dispose(custom)
  await runtime.dispose(handle)
  await runtime.dispose(host)
}
`,
  )
  assert.deepEqual(
    item.facts.map(({ verdict }) => verdict),
    ['unknown', 'unknown', 'unknown', 'unknown', 'unknown'],
  )
  assert.ok(!item.report.diagnostics.some(({ stableCode }) => stableCode === 'CL6008'))
  const completed = spawnSync(process.execPath, [item.file], {
    cwd: item.root,
    encoding: 'utf8',
    timeout: 5_000,
  })
  assert.ifError(completed.error)
  assert.equal(completed.status, 0, completed.stderr)
  assert.match(completed.stdout, /does not receive a runtime scope/)
})

test('captured host configuration exposes completion and no-retention as separate obligations', (context) => {
  const { facts, report } = fixture(
    context,
    preamble +
      `
interface HostOptions {
  onFlush?: (input: string, generation?: unknown) => Promise<string>
  record: (input: string, borrowed: unknown) => Promise<string>
}

defineComponent({ name: 'notebook', requires: [Routes] }, (ctx, config: HostOptions) => {
  const captured = config
  const routes = ctx.use(Routes)
  routes.run('awaited', async (input, scope) => {
    const { onFlush: flush } = captured
    const operations = scope.use(Routes)
    await flush?.(input, await operations.run('ordinary business result', input))
    return 'awaited'
  })
  routes.run('borrowed', (input, scope) => {
    const capture = captured.record
    const invoke = (fn: typeof capture) => fn(input, scope.use(Routes))
    return invoke(capture)
  })
  routes.run('omitted scope', input => {
    captured.onFlush?.(input)
    return 'discarded without an invocation parameter'
  })
  routes.run('promise alias', (input, _scope) => {
    const pending = captured.onFlush?.(input)
    return pending ?? 'possibly joined'
  })
  ctx.interval(1000, async scope => {
    await config.onFlush?.('timer', scope.signal)
  }, {ref: false})
  routes.run('discarded', (input, _scope) => {
    void captured.onFlush?.(input)
    return 'discarded'
  })
})

defineComponent({ name: 'audit', requires: [Routes] },
  (ctx, record: HostOptions['record']) => {
    ctx.use(Routes).run('audit', (input, scope) => record(input, scope.use(Routes)))
  },
)
`,
  )
  const host = facts.filter(({ evidence }) => evidence.kind === 'host-contract')
  assert.deepEqual(
    host.map(({ verdict, evidence }) => [
      verdict,
      evidence.configurationPath,
      evidence.completion,
      evidence.contracts,
      evidence.borrowed.length,
    ]),
    [
      ['unknown', ['onFlush'], 'awaited', ['host-completion'], 0],
      ['unknown', ['record'], 'returned', ['host-completion', 'borrow-no-retention'], 1],
      ['unknown', ['onFlush'], 'discarded', ['host-completion'], 0],
      ['unknown', ['onFlush'], 'opaque', ['host-completion'], 0],
      ['unknown', ['onFlush'], 'awaited', ['host-completion'], 0],
      ['unknown', ['onFlush'], 'discarded', ['host-completion'], 0],
      ['unknown', [], 'returned', ['host-completion', 'borrow-no-retention'], 1],
    ],
  )
  const sites = host.map(({ evidence }) => evidence.site)
  assert.notEqual(host[1].line, sites[1].line)
  assert.ok(Object.isFrozen(sites[1]))
  assert.ok(Object.isFrozen(host[1].evidence.configurationPath))
  assert.ok(Object.isFrozen(host[1].evidence.contracts))
  assert.ok(Object.isFrozen(host[1].evidence.borrowed[0]))
  const lifetime = report.obligations.filter(
    ({ check, evidence }) => check === 'scope-lifetime' && evidence.kind === 'host-contract',
  )
  assert.deepEqual(
    lifetime.map(({ verdict, evidence }) => [verdict, evidence.contracts]),
    [
      ['unknown', ['borrow-no-retention']],
      ['unknown', ['borrow-no-retention']],
    ],
  )
  assert.deepEqual(lifetime[1].evidence.site, sites.at(-1))
})

test('configuration origin does not follow shadowing or authorize a detached-scheduler witness', (context) => {
  const { facts, report } = fixture(
    context,
    preamble +
      `
interface HostOptions {
  flush?: () => void
}
declare function unrelated(value: unknown): void

defineComponent({ name: 'notebook', requires: [Routes] }, (ctx, config: HostOptions) => {
  const routes = ctx.use(Routes)
  routes.run('shadow', (_, _scope) => {
    const config = { flush() {} }
    config.flush()
    return 'ordinary local object'
  })
  routes.run('raw data', (_, _scope) => {
    queueMicrotask(() => unrelated(config))
    return 'no invocation authority'
  })
  routes.run('opaque prefix', (_, scope) => {
    const callback = config.flush
    queueMicrotask(() => scope.use(Routes))
    return 'lookup may have thrown before enqueueing'
  })
})

defineComponent({ name: 'rebound', requires: [Routes] }, (ctx, config: HostOptions) => {
  config = { flush() {} }
  ctx.use(Routes).run('rebound', (_, _scope) => {
    config.flush?.()
    return 'ordinary replacement'
  })
})

defineComponent({ name: 'default', requires: [Routes] },
  (ctx, config: HostOptions = { flush() {} }) => {
    ctx.use(Routes).run('default', (_, _scope) => {
      config.flush?.()
      return 'configuration may originate in source'
    })
  },
)
`,
  )
  assert.deepEqual(
    facts.map(({ verdict, evidence }) => [verdict, evidence.kind]),
    [['unknown', 'direct-effect-source']],
  )
  assert.ok(!report.diagnostics.some(({ stableCode }) => stableCode === 'CL6008'))
})

test('one rooted fork fact follows fresh record storage and joined helper forwarding', (context) => {
  const item = fixture(
    context,
    preamble +
      `
let release!: () => void
const gate = new Promise<void>(resolve => { release = resolve })
let reportDetached!: (message: string) => void
const detachedFailure = new Promise<string>(resolve => { reportDetached = resolve })

const Layer = defineComponent({ name: 'worker', requires: [Routes] }, ctx => {
  const routes = ctx.use(Routes)
  routes.run('joined', async (input, scope) => {
    const box = { source: scope }
    const { source: current } = box
    const methods = { fork: current.withScope }
    const { fork: launch } = methods
    const unsupportedInitializer = scope.use(Routes)
    const submit = async (run: typeof launch, body: () => Promise<string>) => {
      await Promise.resolve()
      return run(body)
    }
    const body = async () => input + ' through child'
    return await submit(launch, body)
  })
  routes.run('detached', (input, scope) => {
    const launch = scope.withScope
    const submit = async (run: typeof launch, body: () => string) => {
      await gate
      return run(body)
    }
    const pending = submit(launch, () => 'unexpectedly started')
    void pending.catch(error => reportDetached(String(error)))
    return input
  })
})

const runtime = createLifecycleRuntime({ roots: [Host, Layer], traceLifecycle: true })
const host = runtime.install(Host, undefined)
const layer = runtime.install(Layer, undefined)
try {
  await runtime.settle()
  const routes = runtime.bind(Routes)
  assert.deepEqual(await routes.run('joined', 'request'), { kind: 'value', value: 'request through child' })
  assert.equal(runtime.takeLifecycleTrace().filter(event => event.kind === 'local-scope').length, 1)
  assert.deepEqual(await routes.run('detached', 'returned'), { kind: 'value', value: 'returned' })
  release()
  assert.match(await detachedFailure, /Invocation scope is closed/)
  assert.equal(runtime.takeLifecycleTrace().filter(event => event.kind === 'local-scope').length, 0)
} finally {
  await runtime.dispose(layer)
  await runtime.dispose(host)
}
`,
  )
  const handlers = new Map()
  function find(node) {
    if (ts.isCallExpression(node) && ts.isStringLiteral(node.arguments[0] ?? node)) {
      const key = node.arguments[0].text
      const handler = node.arguments[1]
      if (handler && ts.isArrowFunction(handler)) handlers.set(key, handler)
    }
    ts.forEachChild(node, find)
  }
  find(item.sourceFile)
  const provenance = new NativeProvenance(item.program.getTypeChecker())
  const resolutions = []
  const inspect = (key) => {
    const handler = handlers.get(key)
    return asyncOwnershipSites(handler, handler.parameters[1], {
      program: item.program,
      provenance,
      typedFrameworkWork: () => false,
      onResolvedValue: (fact) => resolutions.push(fact),
    })
  }
  const sites = inspect('joined')
  assert.equal(sites.length, 1)
  const [fork] = sites
  assert.deepEqual([fork.verdict, fork.ownership], ['verified', 'framework-child'])
  assert.equal(fork.authority.root, handlers.get('joined').parameters[1])
  assert.deepEqual(
    fork.authority.steps.map(({ kind, at }) => [kind, at.getText()]),
    [
      ['alias', 'current'],
      ['with-scope', 'current.withScope'],
      ['alias', 'launch'],
      ['alias', 'run'],
    ],
  )
  assert.equal(fork.child.getText(), "async () => input + ' through child'")
  assert.equal(fork.helpers[0].getText(), 'submit(launch, body)')
  assert.ok(
    resolutions.some(
      ({ node, kind, helpers }) =>
        node.getText() === 'body' && kind === 'closure' && helpers[0] === fork.helpers[0],
    ),
  )
  assert.deepEqual(
    resolutions.find(({ node, kind }) => node.getText() === 'methods' && kind === 'record')?.fields,
    ['fork'],
  )
  assert.ok(resolutions.every(({ node }) => node.getText() !== 'scope.use(Routes)'))
  const [detached] = inspect('detached')
  assert.equal(detached?.verdict, 'unknown')
  assert.equal(detached.node.getText(), "submit(launch, () => 'unexpectedly started')")
  assert.equal(item.facts.filter(({ evidence }) => evidence.ownership === 'framework-child').length, 1)

  const actual = spawnSync(process.execPath, [item.file], {
    cwd: item.root,
    encoding: 'utf8',
    timeout: 5000,
  })
  assert.ifError(actual.error)
  assert.equal(actual.status, 0, actual.stderr)
})

test('caught detached borrows are reported when the borrow is evaluated first', (context) => {
  const item = fixture(
    context,
    preamble +
      `
const outcomes: string[] = []
let complete!: () => void
const ended = () => new Promise<void>(resolve => { complete = resolve })
const sink = {
  get resolve(): (value: unknown) => void {
    throw new Error('opaque callee lookup first')
  },
}
function stopDeferred(): never { throw new Error('deferred parameter default first') }
const Layer = defineComponent({ name: 'worker', requires: [Routes] }, ctx => {
  const routes = ctx.use(Routes)
  routes.run('caught', (_, scope) => {
    const { use: borrow } = scope
    const later = () => {
      try {
        const value = borrow(Routes).run('extra', 'never reached')
        outcomes.push(String(value))
      } catch (error) {
        outcomes.push(String(error))
      } finally {
        complete()
      }
    }
    queueMicrotask(later)
    return 'caught'
  })
  routes.run('opaque', (_, scope) => {
    const borrow = scope.use
    const later = () => {
      try { sink.resolve(borrow(Routes)) }
      catch (error) { outcomes.push(String(error)) }
      finally { complete() }
    }
    queueMicrotask(later)
    return 'opaque'
  })
  routes.run('parameter', (_, scope) => {
    const borrow = scope.use
    const later = (_value = stopDeferred()) => borrow(Routes)
    queueMicrotask(later)
    return 'parameter'
  })
})
const runtime = createLifecycleRuntime({ roots: [Host, Layer] })
const host = runtime.install(Host, undefined)
const layer = runtime.install(Layer, undefined)
try {
  await runtime.settle()
  for (const key of ['caught', 'opaque', 'parameter']) {
    const done = ended()
    if (key === 'parameter') process.once('uncaughtException', error => {
      outcomes.push(String(error))
      complete()
    })
    assert.deepEqual(await runtime.bind(Routes).run(key, 'request'), { kind: 'value', value: key })
    await done
  }
  assert.match(outcomes[0], /Invocation scope is closed/)
  assert.equal(outcomes[1], 'Error: opaque callee lookup first')
  assert.equal(outcomes[2], 'Error: deferred parameter default first')
} finally {
  await runtime.dispose(layer)
  await runtime.dispose(host)
}
`,
  )
  assert.deepEqual(
    item.facts.map(({ verdict }) => verdict),
    ['refuted', 'unknown', 'unknown'],
  )
  assert.equal(item.report.diagnostics.filter(({ stableCode }) => stableCode === 'CL6008').length, 1)
  const actual = spawnSync(process.execPath, [item.file], {
    cwd: item.root,
    encoding: 'utf8',
    timeout: 5000,
  })
  assert.ifError(actual.error)
  assert.equal(actual.status, 0, actual.stderr)
})
