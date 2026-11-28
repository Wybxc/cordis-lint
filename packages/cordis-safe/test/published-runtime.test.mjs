import assert from 'node:assert/strict'
import { test } from 'node:test'
import { fileURLToPath } from 'node:url'
import ts from 'typescript'
import {
  callback,
  createLifecycleRuntime,
  defineComponent,
  defineService,
  operation,
  published,
  select,
} from '../lib/index.js'

test('startup reads seal deeply copied JSON and never expose operational or unselected fields', async () => {
  const Policy = defineService('policy', { rules: published(), secret: published(), live: operation() })
  const Rules = select(Policy, { startup: ['rules'] })
  const Router = defineService('router', { lookup: callback() })
  const source = { version: 1, allows: [{ tool: 'query' }] }
  const Provider = defineComponent({ name: 'provider', exports: [Policy] }, (ctx) => {
    ctx.provide(Policy, { rules: source, secret: 'only full grants', live: () => source.version })
  })
  let escaped
  let saved
  const Consumer = defineComponent({ name: 'consumer', requires: [Rules] }, (ctx) => {
    ctx.start((startup) => {
      escaped = startup.read(Rules)
      assert.deepEqual(Object.keys(escaped), ['rules'])
      assert.equal(escaped.live, undefined)
      assert.equal(escaped.secret, undefined)
      saved = escaped.rules
      assert.equal(saved, escaped.rules)
      assert.equal(Object.isFrozen(saved), true)
      assert.equal(Object.isFrozen(saved.allows), true)
      assert.equal(Object.isFrozen(saved.allows[0]), true)
    })
  })
  const Full = defineComponent({ name: 'full', requires: [Policy], exports: [Router] }, (ctx) => {
    ctx.start((startup) => {
      const all = startup.read(Policy)
      assert.deepEqual(Object.keys(all), ['rules', 'secret'])
      assert.equal(all.secret, 'only full grants')
    })
    ctx.provide(Router)
    ctx.use(Router).lookup((_, scope) => {
      const live = scope.use(Policy)
      assert.deepEqual(Object.keys(live), ['live'])
      return live.live()
    })
  })
  const runtime = createLifecycleRuntime({ roots: [Provider, Consumer, Full], traceLifecycle: true })
  const provider = runtime.install(Provider, undefined)
  source.version = 2
  source.allows[0].tool = 'write'
  const consumer = runtime.install(Consumer, undefined)
  const full = runtime.install(Full, undefined)
  await runtime.settle()
  assert.equal(saved.version, 1)
  assert.equal(saved.allows[0].tool, 'query')
  assert.throws(() => escaped.rules, /startup scope is closed/)
  assert.deepEqual(await runtime.bind(Router).lookup(null), { kind: 'value', value: 2 })
  assert.deepEqual(Object.keys(runtime.bind(Policy)), [])

  const trace = runtime.takeLifecycleTrace()
  const rules = trace.find(({ kind, startup }) => kind === 'projection' && startup?.length)
  const sealed = trace.filter(({ kind }) => kind === 'snapshot-seal')
  const reads = trace.filter(({ kind }) => kind === 'snapshot-read')
  assert.equal(sealed.length, 2)
  assert.equal(reads.length, 3)
  assert.deepEqual(
    reads.slice(0, 2).map(({ authority }) => authority),
    [
      { projection: rules.projection, member: rules.startup[0] },
      { projection: rules.projection, member: rules.startup[0] },
    ],
  )
  assert.equal(reads[2].authority, undefined)
  for (const read of reads) {
    const seal = sealed.find(
      ({ generation, member, service }) =>
        generation === read.provider && member === read.member && service === read.service,
    )
    assert.equal(read.value, seal.value)
    assert.ok(trace.indexOf(seal) < trace.indexOf(read))
  }
  assert.equal(reads[0].value, '{"allows":[{"tool":"query"}],"version":1}')
  const publish = trace.find(
    (event) => event.kind === 'publish' && event.generation === sealed[0].generation,
  )
  assert.ok(trace.indexOf(sealed[1]) < trace.indexOf(publish))
  await Promise.all([runtime.dispose(full), runtime.dispose(consumer), runtime.dispose(provider)])
})

test('a startup snapshot façade cannot be used by a foreign task or after its provider view is replaced', async () => {
  const Policy = defineService('policy', { config: published() })
  const Read = select(Policy, { startup: ['config'] })
  const enter = Promise.withResolvers()
  const proceed = Promise.withResolvers()
  const seen = []
  let escaped
  let rejected = 0
  const Provider = (epoch, priority) =>
    defineComponent({ name: `p${epoch}`, exports: [{ service: Policy, priority }] }, (ctx) =>
      ctx.provide(Policy, { config: { epoch } }),
    )
  const Blue = Provider(1, 1)
  const Green = Provider(2, 2)
  const Subscriber = defineComponent({ name: 'subscriber', requires: [Read] }, (ctx) => {
    ctx.start(async (startup) => {
      const facade = startup.read(Read)
      const { epoch } = facade.config
      seen.push(epoch)
      if (epoch !== 1) return
      escaped = facade
      enter.resolve()
      await proceed.promise
      assert.throws(() => facade.config)
      rejected++
    })
  })
  const Foreign = defineComponent({ name: 'foreign' }, (ctx) => {
    ctx.start(() => {
      assert.throws(() => escaped.config, /another task/)
      rejected++
    })
  })
  const runtime = createLifecycleRuntime({
    roots: [Blue, Green, Subscriber, Foreign],
    traceLifecycle: true,
  })
  const blue = runtime.install(Blue, undefined)
  const listener = runtime.install(Subscriber, undefined)
  await enter.promise
  const foreign = runtime.install(Foreign, undefined)
  await new Promise((resolve) => setImmediate(resolve))
  const green = runtime.install(Green, undefined)
  proceed.resolve()
  await runtime.settle()
  assert.equal(rejected, 2)
  assert.deepEqual(seen, [1, 2])
  const trace = runtime.takeLifecycleTrace()
  assert.deepEqual(
    trace.filter(({ kind }) => kind === 'snapshot-read').map(({ value }) => value),
    ['{"epoch":1}', '{"epoch":2}'],
  )
  assert.equal(
    trace.some(({ kind }) => kind === 'fault'),
    false,
  )
  await Promise.all([
    runtime.dispose(listener),
    runtime.dispose(foreign),
    runtime.dispose(blue),
    runtime.dispose(green),
  ])
})

test('late providers seal snapshots before publication and invalid provider data never seals', async () => {
  const Legacy = defineService('legacy', { snapshot: published() })
  const Structured = defineService('structured', { snapshot: published() })
  const Invalid = defineService('invalid', { snapshot: published() })
  const LegacyProvider = defineComponent({ name: 'legacy', exports: [Legacy] }, (ctx) => {
    ctx.provideAsync(Legacy, {
      acquire: () => ['legacy'],
      operations: (snapshot) => ({ snapshot }),
      release() {},
    })
  })
  const StructuredProvider = defineComponent({ name: 'structured', exports: [Structured] }, (ctx) => {
    ctx.start((startup) => startup.provide(Structured, { snapshot: ['structured'] }))
  })
  let invalidAccessorRan = false
  const InvalidProvider = defineComponent({ name: 'invalid', exports: [Invalid] }, (ctx) => {
    ctx.provide(Invalid, {
      snapshot: {
        get injected() {
          invalidAccessorRan = true
          return 123
        },
      },
    })
  })
  const Consumer = defineComponent({ name: 'consumer', requires: [Legacy, Structured] }, (ctx) => {
    ctx.start((startup) => {
      assert.deepEqual(startup.read(Legacy).snapshot, ['legacy'])
      assert.deepEqual(startup.read(Structured).snapshot, ['structured'])
    })
  })
  const runtime = createLifecycleRuntime({
    roots: [LegacyProvider, StructuredProvider, InvalidProvider, Consumer],
    traceLifecycle: true,
  })
  const handles = [LegacyProvider, StructuredProvider, InvalidProvider, Consumer].map((definition) =>
    runtime.install(definition, undefined),
  )
  await runtime.settle()
  const views = runtime.inspect().instances
  assert.equal(views.find(({ component }) => component === 'invalid').phase, 'failed')
  assert.equal(views.find(({ component }) => component === 'consumer').phase, 'active')
  assert.equal(invalidAccessorRan, false)
  const trace = runtime.takeLifecycleTrace()
  const seals = trace.filter(({ kind }) => kind === 'snapshot-seal')
  assert.equal(seals.length, 2)
  for (const seal of seals) {
    const provide = trace.findIndex(
      ({ kind, generation }) =>
        ['provide', 'startup-provide'].includes(kind) && generation === seal.generation,
    )
    const publish = trace.findIndex(
      ({ kind, generation }) => kind === 'publish' && generation === seal.generation,
    )
    assert.ok(provide < trace.indexOf(seal) && trace.indexOf(seal) < publish)
  }
  await Promise.all(handles.map((handle) => runtime.dispose(handle)))
})

test('ungranted or empty startup projections fail before reading any snapshot', async () => {
  const Policy = defineService('policy', { snapshot: published(), advance: operation() })
  assert.throws(() => select(Policy, { activate: ['snapshot'] }), /declared activate/)
  assert.throws(() => select(Policy, { invoke: ['snapshot'] }), /declared invoke/)
  assert.throws(() => select(Policy, { startup: ['advance'] }), /declared startup/)
  const NoReads = select(Policy, { invoke: ['advance'] })
  const Read = select(Policy, { startup: ['snapshot'] })
  const Unlisted = select(Policy, { startup: ['snapshot'] })
  const Provider = defineComponent({ name: 'provider', exports: [Policy] }, (ctx) => {
    ctx.provide(Policy, { snapshot: 42, advance() {} })
  })
  const consumers = [NoReads, Unlisted, Policy].map((ref, index) =>
    defineComponent({ name: `invalid ${index}`, requires: [NoReads, Read] }, (ctx) => {
      ctx.start((startup) => {
        startup.read(ref)
      })
    }),
  )
  const runtime = createLifecycleRuntime({ roots: [Provider, ...consumers], traceLifecycle: true })
  const handles = [Provider, ...consumers].map((definition) => runtime.install(definition, undefined))
  await runtime.settle()
  assert.deepEqual(
    runtime.inspect().instances.map(({ phase }) => phase),
    ['active', 'failed', 'failed', 'failed'],
  )
  assert.equal(
    runtime.takeLifecycleTrace().some(({ kind }) => kind === 'snapshot-read'),
    false,
  )
  await Promise.all(handles.map((handle) => runtime.dispose(handle)))
})

test('startup types preserve readonly data and distinguish host, invocation, activation and startup permissions', () => {
  const program = ts.createProgram([fileURLToPath(new URL('./published.types.ts', import.meta.url))], {
    module: ts.ModuleKind.NodeNext,
    target: ts.ScriptTarget.ES2022,
    noEmit: true,
    strict: true,
    skipLibCheck: true,
  })
  assert.deepEqual(
    ts
      .getPreEmitDiagnostics(program)
      .map(({ messageText }) => ts.flattenDiagnosticMessageText(messageText, '\n')),
    [],
  )
})
