import assert from 'node:assert/strict'
import { test } from 'node:test'
import { fileURLToPath } from 'node:url'
import ts from 'typescript'
import {
  createLifecycleRuntime,
  defineComponent,
  defineService,
  executable,
  orderedContinuations,
} from '../lib/index.js'

const value = (value) => ({ kind: 'value', value })
const http = () => defineService('http', { request: executable(orderedContinuations()) })

test('canceling a scheduled Next settles the immediate child and all unopened tail scopes', async () => {
  const Http = http()
  const controller = new AbortController()
  const abort = new Error('abort before downstream entry')
  let tailRuns = 0
  const App = defineComponent({ name: 'app', exports: [Http] }, (ctx) => {
    ctx.provide(Http)
    ctx.use(Http).request('/', { key: 'head', priority: 2 }, (_input, next) => {
      const queued = next()
      controller.abort(abort)
      return queued
    })
    for (const key of ['tail A', 'tail B']) {
      ctx.use(Http).request('/', { key }, () => {
        tailRuns++
        return value('unreachable')
      })
    }
  })
  const runtime = createLifecycleRuntime({ roots: [App], traceLifecycle: true })
  const app = runtime.install(App, undefined)
  await assert.rejects(runtime.bind(Http, { signal: controller.signal }).request('/', null), abort)
  assert.equal(tailRuns, 0)
  await runtime.dispose(app)
  assert.deepEqual(runtime.inspect().instances, [])
  const trace = runtime.takeLifecycleTrace()
  const queued = trace.find(({ kind }) => kind === 'ordered-next')
  const discards = trace.filter(({ kind }) => kind === 'ordered-discard')
  assert.equal(queued.index, 0)
  assert.deepEqual(
    discards.map(({ index }) => index),
    [1, 2],
  )
  const upstreamSignal = trace.findIndex(
    (event) =>
      event.kind === 'invocation' && event.call === queued.call && event.action.kind === 'signal',
  )
  const acknowledgments = discards.map(({ call }) =>
    trace.findIndex((event) => event.kind === 'ack' && event.call === call),
  )
  const finish = trace.findIndex(
    (event) =>
      event.kind === 'invocation' &&
      event.call === queued.call &&
      event.action.kind === 'operation-finish' &&
      event.action.ticket === queued.work,
  )
  assert.ok(trace.indexOf(queued) < upstreamSignal)
  assert.ok(upstreamSignal < trace.indexOf(discards[0]))
  assert.ok(trace.indexOf(discards[0]) < acknowledgments[0] && acknowledgments[0] < finish)
  assert.ok(trace.indexOf(discards[1]) < acknowledgments[1])
  assert.equal(
    trace.some(
      (event) =>
        event.kind === 'invocation' &&
        event.call === queued.call &&
        event.action.kind === 'operation-start' &&
        event.action.ticket === queued.work,
    ),
    false,
  )
})

test('detached Next waits for the actual entered tail, its resource release and outer ack', async () => {
  const Http = http()
  const Lease = defineService('lease', {})
  const entered = Promise.withResolvers()
  const resume = Promise.withResolvers()
  let releases = 0
  const App = defineComponent({ name: 'app', exports: [Http], resources: [Lease] }, (ctx) => {
    ctx.provide(Http)
    ctx.use(Http).request('/', { key: 'head', priority: 2 }, (_input, next) => {
      void next()
      return value('head')
    })
    ctx.use(Http).request('/', { key: 'tail' }, async (_input, _next, scope) => {
      await scope.acquire(Lease, {
        acquire: () => ({}),
        release() {
          releases++
        },
      })
      entered.resolve()
      await resume.promise
      return value('tail')
    })
  })
  const runtime = createLifecycleRuntime({ roots: [App], traceLifecycle: true })
  const app = runtime.install(App, undefined)
  let completed = false
  const call = runtime
    .bind(Http)
    .request('/', null)
    .then((result) => {
      completed = true
      return result
    })
  await entered.promise
  assert.equal(completed, false)
  assert.equal(releases, 0)
  const retiring = runtime.dispose(app)
  resume.resolve()
  assert.deepEqual(await call, value('head'))
  await retiring
  assert.equal(releases, 1)

  const trace = runtime.takeLifecycleTrace()
  const next = trace.find(({ kind }) => kind === 'ordered-next')
  const tail = trace.find(({ kind, index }) => kind === 'ordered-enter' && index === 1)
  const tailAck = trace.findIndex(({ kind, call }) => kind === 'ack' && call === tail.call)
  const finish = trace.findIndex(
    (event) =>
      event.kind === 'invocation' &&
      event.call === next.call &&
      event.action.kind === 'operation-finish' &&
      event.action.ticket === next.work,
  )
  assert.ok(trace.indexOf(tail) < tailAck && tailAck < finish)
  assert.equal(
    trace.some(({ kind }) => kind === 'ordered-discard'),
    false,
  )
})

test('an invalid host signal refuses the route before retaining any executable scope', async () => {
  const Http = http()
  const App = defineComponent({ name: 'app', exports: [Http] }, (ctx) => {
    ctx.provide(Http)
    ctx.use(Http).request('/', { key: 'owner' }, () => value('unused'))
  })
  const runtime = createLifecycleRuntime({ roots: [App], traceLifecycle: true })
  const app = runtime.install(App, undefined)
  const signal = { aborted: false, throwIfAborted() {} }
  await assert.rejects(runtime.bind(Http, { signal }).request('/', null), TypeError)
  assert.equal(runtime.inspect().instances[0].callsAndDependents, 0)
  await runtime.dispose(app)
  const trace = runtime.takeLifecycleTrace()
  assert.equal(
    trace.some(({ kind }) => kind === 'call'),
    false,
  )
  assert.equal(trace.find(({ kind }) => kind === 'route-end').successful, false)
})

test('ordered executable member types preserve request, reply and contribution scope', () => {
  const source = fileURLToPath(new URL('./executable.types.ts', import.meta.url))
  const program = ts.createProgram([source], {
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

test('a continuation belongs to its exact invocation even while the owner is still running', async () => {
  const Http = http()
  const entered = Promise.withResolvers()
  const resume = Promise.withResolvers()
  let escaped
  const App = defineComponent({ name: 'app', exports: [Http] }, (ctx) => {
    ctx.provide(Http)
    ctx.use(Http).request('/', { key: 'head', priority: 1 }, async (_input, next, scope) => {
      escaped = next
      entered.resolve()
      await resume.promise
      await scope.withScope(() => assert.throws(() => next(), /owning invocation/))
      const result = await next()
      assert.throws(() => next(), /already been used/)
      return result
    })
    ctx.use(Http).request('/', { key: 'tail' }, () => value('tail'))
    ctx.use(Http).request('/other', { key: 'only' }, () => {
      assert.throws(() => escaped(), /owning invocation/)
      return value('other')
    })
  })
  const runtime = createLifecycleRuntime({ roots: [App], traceLifecycle: true })
  const app = runtime.install(App, undefined)
  const { request } = runtime.bind(Http)
  const initial = request('/', null)
  await entered.promise
  assert.throws(() => escaped(), /owning invocation/)
  assert.deepEqual(await request('/other', null), value('other'))
  resume.resolve()
  assert.deepEqual(await initial, value('tail'))
  await runtime.dispose(app)
  const events = runtime.takeLifecycleTrace()
  const original = events.filter(({ kind }) => kind === 'ordered-next')
  const refused = events.filter(({ kind }) => kind === 'ordered-next-refused')
  assert.equal(original.length, 1)
  assert.deepEqual(refused, [{ ...original[0], kind: 'ordered-next-refused' }])
  assert.ok(events.indexOf(original[0]) < events.indexOf(refused[0]))
})
