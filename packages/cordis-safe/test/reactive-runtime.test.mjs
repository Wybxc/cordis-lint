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
  priorityRegister,
  select,
} from '../lib/index.js'

function components(build) {
  const Input = defineService('input', { prompt: priorityRegister() })
  const Output = defineService('derived', { read: operation() })
  const Router = defineService('router', { route: callback() })
  const Read = select(Input, { invoke: ['prompt'] })
  const Base = defineComponent({ name: 'base', exports: [Input] }, (ctx) => {
    ctx.provide(Input)
    ctx.use(Input).prompt('key', { value: { kind: 'A' }, priority: 0 })
  })
  const Overlay = defineComponent({ name: 'overlay', requires: [Input] }, (ctx, kind) => {
    ctx.use(Input).prompt('key', { value: { kind }, priority: 1 })
  })
  const Derived = defineComponent(
    { name: 'derived', requires: [Read], exports: [Output, Router] },
    (ctx) => {
      ctx.derive({ service: Read, member: 'prompt', keys: ['key'] }, Output, build)
      ctx.provide(Router)
      ctx.use(Router).route((gate, scope) => scope.use(Output).read(gate))
    },
  )
  return { Base, Overlay, Derived, Router }
}

function loaded(build) {
  const { Base, Overlay, Derived, Router } = components(build)
  const runtime = createLifecycleRuntime({
    roots: [Base, Overlay, Derived],
    traceReactive: true,
    traceLifecycle: true,
  })
  const base = runtime.install(Base, undefined)
  const derived = runtime.install(Derived, undefined)
  return {
    runtime,
    base,
    derived,
    overlay: (value) => runtime.install(Overlay, value),
    read: (gate) => runtime.bind(Router).route(gate),
  }
}

test('reactive observation rejects the old side of ABA and holds the replaced draft for work already admitted', async () => {
  const delayed = [Promise.withResolvers(), Promise.withResolvers()]
  const started = [Promise.withResolvers(), Promise.withResolvers()]
  const acquired = []
  const released = []
  const releaseObsolete = [Promise.withResolvers(), Promise.withResolvers()]
  const signals = []
  const { runtime, base, derived, overlay, read } = loaded(
    async ({ revision, observation }, attempt) => {
      assert.equal(observation.kind, 'value')
      assert.ok(Object.isFrozen(observation.value))
      const lease = await attempt.acquire({
        async acquire(signal) {
          signals[revision] = signal
          started[revision]?.resolve()
          if (delayed[revision]) await delayed[revision].promise
          acquired.push(revision)
          return { alive: true, revision }
        },
        release(lease) {
          assert.equal(lease.alive, true)
          lease.alive = false
          released.push(lease.revision)
          releaseObsolete[lease.revision]?.resolve()
        },
      })
      return {
        async read(gate) {
          gate?.entered.resolve()
          if (gate) await gate.leave.promise
          assert.equal(lease.alive, true)
          return `${observation.value.kind}:${lease.revision}`
        },
      }
    },
  )
  await started[0].promise
  await assert.rejects(read(), /No current derivation/)
  const b = overlay('B')
  await started[1].promise
  await runtime.dispose(b)
  await runtime.settle()
  assert.deepEqual(await read(), { kind: 'value', value: 'A:2' })
  assert.equal(signals[0].aborted, true)
  assert.equal(signals[1].aborted, true)
  delayed.forEach((gate) => gate.resolve())
  await Promise.all(releaseObsolete.map(({ promise }) => promise))
  assert.deepEqual(acquired, [2, 0, 1])
  assert.deepEqual(released, [0, 1])
  const gate = { entered: Promise.withResolvers(), leave: Promise.withResolvers() }
  const old = read(gate)
  await gate.entered.promise
  const c = overlay('C')
  await runtime.settle()
  assert.deepEqual(await read(), { kind: 'value', value: 'C:3' })
  assert.deepEqual(released, [0, 1])
  gate.leave.resolve()
  assert.deepEqual(await old, { kind: 'value', value: 'A:2' })
  assert.deepEqual(released, [0, 1, 2])
  await Promise.all([runtime.dispose(derived), runtime.dispose(c), runtime.dispose(base)])
  assert.deepEqual(released, [0, 1, 2, 3])
  const trace = runtime.takeReactiveTrace()
  const direct = runtime.takeLifecycleTrace()
  const watch = trace.find(({ kind }) => kind === 'watch')
  assert.deepEqual(
    trace.filter(({ kind }) => kind === 'publish').map(({ revision }) => revision),
    [2, 3],
  )
  const begin = direct.find(({ kind, generation }) => kind === 'begin' && generation === watch.owner)
  assert.ok(
    begin.view.some(([service, provider]) => service === watch.service && provider === watch.provider),
  )
  const revisions = trace.filter(({ kind }) => kind === 'revision')
  assert.deepEqual(revisions[1].tokens, watch.tokens)
  assert.notDeepEqual(revisions[0].tokens, watch.tokens)
  assert.ok(Object.isFrozen(watch.tokens))
  for (const token of new Set([watch, ...revisions].flatMap(({ tokens }) => tokens))) {
    assert.ok(
      direct.some(
        (event) =>
          event.kind === 'own' &&
          event.token === token &&
          event.resource === 'data' &&
          event.binding[0] === watch.service &&
          event.binding[1] === watch.provider,
      ),
    )
  }
  const index = (kind, draft, action) =>
    trace.findIndex(
      (event) =>
        event.kind === kind &&
        event.draft === draft &&
        (action === undefined || action === event.action),
    )
  assert.ok(
    index('retire', 2) < trace.findLastIndex((event) => event.kind === 'ack' && event.draft === 2),
  )
  assert.ok(
    trace.findLastIndex((event) => event.kind === 'ack' && event.draft === 2) <
      index('lease', 2, 'claim'),
  )
})

test('a refused current attempt is visible, retains last result and never retains escaped or duplicate lease authority', async () => {
  const refusal = new Error('driver refused')
  let escaped
  let duplicateDriverRan = false
  let releases = 0
  const { runtime, base, derived, overlay, read } = loaded(async ({ revision }, attempt) => {
    if (revision === 0) {
      escaped = attempt
      return {
        async read() {
          return 'last'
        },
      }
    }
    await assert.rejects(
      escaped.acquire({
        acquire() {
          throw new Error('escaped driver ran')
        },
        release() {},
      }),
      /scope is closed/,
    )
    if (revision === 1) {
      await attempt.acquire({
        acquire() {
          throw refusal
        },
        release() {},
      })
    }
    await attempt.acquire({
      acquire() {
        return 'owned'
      },
      release() {
        releases++
      },
    })
    await assert.rejects(
      attempt.acquire({
        acquire() {
          duplicateDriverRan = true
        },
        release() {},
      }),
      /only one lease/,
    )
    return {
      async read() {
        return 'inadmissible'
      },
    }
  })
  await runtime.settle()
  assert.deepEqual(await read(), { kind: 'value', value: 'last' })
  const overlayHandle = overlay('B')
  await runtime.settle()
  const failure = () =>
    runtime.inspect().instances.find(({ component }) => component === 'derived').derivationFailures[0]
  assert.deepEqual(failure(), { service: 'derived', revision: 1, error: refusal })
  assert.deepEqual(await read(), { kind: 'value', value: 'last' })
  await runtime.dispose(overlayHandle)
  await runtime.settle()
  assert.equal(failure().revision, 2)
  assert.match(failure().error.message, /only one lease/)
  assert.equal(duplicateDriverRan, false)
  assert.deepEqual(await read(), { kind: 'value', value: 'last' })
  await Promise.all([runtime.dispose(derived), runtime.dispose(base)])
  assert.equal(releases, 1)
})

test('unrelated data and rolled-back contributions do not create a watch revision', async () => {
  const snapshots = []
  const Input = defineService('shared source', { prompt: priorityRegister() })
  const Output = defineService('derived', { read: operation() })
  const Provider = defineComponent({ name: 'source provider', exports: [Input] }, (ctx) => {
    ctx.provide(Input)
  })
  const Consumer = defineComponent(
    { name: 'consumer', requires: [Input], exports: [Output] },
    (ctx) => {
      const keys = [['watched']]
      ctx.derive({ service: Input, member: 'prompt', keys }, Output, (snapshot) => {
        snapshots.push(snapshot)
        return { async read() {} }
      })
      keys[0][0] = 'wrong'
    },
  )
  const PerKey = defineComponent({ name: 'writes chosen key', requires: [Input] }, (ctx, key) => {
    ctx.use(Input).prompt([key], { value: key })
  })
  const Failed = defineComponent({ name: 'fails after contributing', requires: [Input] }, (ctx) => {
    ctx.use(Input).prompt(['watched'], { value: 'fault', priority: 10 })
    throw new Error('staging failure')
  })
  const runtime = createLifecycleRuntime({ roots: [Provider, Consumer, PerKey, Failed] })
  const provider = runtime.install(Provider, undefined)
  const consumer = runtime.install(Consumer, undefined)
  await runtime.settle()
  const wrongKey = runtime.install(PerKey, 'wrong')
  const failed = runtime.install(Failed, undefined)
  await runtime.settle()
  assert.deepEqual(snapshots, [{ revision: 0, observation: { kind: 'absent' } }])
  const rightKey = runtime.install(PerKey, 'watched')
  await runtime.settle()
  assert.deepEqual(snapshots[1], { revision: 1, observation: { kind: 'value', value: 'watched' } })
  await runtime.dispose(wrongKey)
  await runtime.settle()
  assert.equal(snapshots.length, 2)
  await Promise.all([consumer, provider, rightKey, failed].map((handle) => runtime.dispose(handle)))
})

test('reactive types require exact observed phase grants and async operational outputs', () => {
  const program = ts.createProgram([fileURLToPath(new URL('./reactive.types.ts', import.meta.url))], {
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
