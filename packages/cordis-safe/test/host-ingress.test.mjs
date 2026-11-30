import assert from 'node:assert/strict'
import { test } from 'node:test'
import { fileURLToPath } from 'node:url'
import ts from 'typescript'
import { callback, createLifecycleRuntime, defineComponent, defineService } from '../lib/index.js'

const Service = defineService('host callback', { run: callback() })
const Provider = defineComponent({ name: 'provider', exports: [Service] }, (ctx) => {
  ctx.provide(Service)
})
const Worker = defineComponent({ name: 'worker', requires: [Service] }, (ctx, config) => {
  ctx.use(Service).run(config.key, config.handler)
})
const value = (value) => ({ kind: 'value', value })
const selected = (result) => {
  assert.equal(result.kind, 'value')
  return result.value
}
const absent = { kind: 'absent' }

test('an ingress snapshots its key and follows only the same selected registration', async () => {
  const runtime = createLifecycleRuntime({ roots: [Provider, Worker] })
  runtime.install(Provider)
  const key = ['tool']
  const handler = (input) => input
  const handle = runtime.install(Worker, { key, handler })
  const ingress = selected(runtime.captureCallback(Service, 'run', [key]))
  key[0] = 'other'
  assert.deepEqual(await ingress.invoke(1), value(1))

  const competitor = runtime.install(Worker, { key: ['tool'], handler })
  assert.deepEqual(runtime.captureCallback(Service, 'run', [['tool']]), { kind: 'conflict' })
  assert.deepEqual(await ingress.invoke(2), absent)
  await runtime.dispose(competitor)
  assert.deepEqual(await ingress.invoke(3), value(3))

  key[0] = 'tool'
  await runtime.restart(handle)
  assert.deepEqual(await ingress.invoke(4), absent)
  const replacement = selected(runtime.captureCallback(Service, 'run', [key]))
  assert.deepEqual(await replacement.invoke(5), value(5))
  await runtime.dispose(handle)
  await Promise.all([ingress.close(), replacement.close()])
})

test('closing a host ingress refuses new work and waits for all admitted work', async () => {
  const runtime = createLifecycleRuntime({ roots: [Provider, Worker], traceIngress: true })
  runtime.install(Provider)
  const release = Promise.withResolvers()
  const started = Promise.withResolvers()
  let entries = 0
  const worker = runtime.install(Worker, {
    key: 'tool',
    async handler(input) {
      entries++
      if (entries === 2) started.resolve()
      await release.promise
      return input
    },
  })
  const ingress = selected(runtime.captureCallback(Service, 'run', ['tool']))
  const prefix = runtime.takeLifecycleTrace().length
  const [captured] = runtime.takeIngressTrace()
  assert.equal(captured.kind, 'capture')
  assert.equal(captured.before, prefix)
  const cause = new Error('already cancelled')
  await assert.rejects(
    ingress.invoke('unstarted', AbortSignal.abort(cause)),
    (error) => error === cause,
  )
  assert.deepEqual(runtime.takeLifecycleTrace(), [])
  assert.deepEqual(runtime.takeIngressTrace(), [])

  const first = ingress.invoke('first')
  const second = ingress.invoke('second')
  await started.promise
  let drained = false
  const closing = ingress.close().then(() => {
    drained = true
    const lifecycle = runtime.takeLifecycleTrace()
    const [firstDispatch, secondDispatch, close, drain] = runtime.takeIngressTrace()
    assert.deepEqual(
      [firstDispatch.kind, secondDispatch.kind, close.kind, drain.kind],
      ['dispatch', 'dispatch', 'close', 'drained'],
    )
    for (const dispatch of [firstDispatch, secondDispatch]) {
      const route = lifecycle[dispatch.before - prefix - 1]
      assert.equal(route.kind, 'route')
      assert.equal(route.request, dispatch.request)
      assert.equal(dispatch.ingress, captured.ingress)
    }
    const acks = lifecycle.flatMap(({ kind }, index) => (kind === 'ack' ? [index] : []))
    assert.equal(acks.length, 2)
    assert.ok(close.before <= prefix + acks[0])
    assert.ok(prefix + acks[1] < drain.before)
    assert.deepEqual(runtime.takeIngressTrace(), [])
  })
  try {
    assert.deepEqual(await ingress.invoke('late'), absent)
    assert.equal(drained, false)
    assert.equal(entries, 2)
  } finally {
    release.resolve()
    assert.deepEqual(await first, value('first'))
    assert.deepEqual(await second, value('second'))
    await closing
    await runtime.dispose(worker)
  }
})

test('signal normalization cannot admit a captured call after reentrant close', async () => {
  const runtime = createLifecycleRuntime({ roots: [Provider, Worker], traceLifecycle: true })
  const provider = runtime.install(Provider)
  const worker = runtime.install(Worker, { key: 'tool', handler: (value) => value })
  const ingress = selected(runtime.captureCallback(Service, 'run', ['tool']))
  runtime.takeLifecycleTrace()
  let closing
  const signal = new AbortController().signal
  Object.defineProperty(signal, 'aborted', {
    get() {
      closing = ingress.close()
      return false
    },
  })

  const result = await ingress.invoke('host', signal)
  const calls = runtime.takeLifecycleTrace().filter(({ kind }) => kind === 'call')
  if (closing) {
    await closing
    assert.deepEqual(result, absent)
    assert.deepEqual(calls, [])
  } else {
    assert.deepEqual(result, value('host'))
    assert.equal(calls.length, 1)
  }
  await ingress.close()
  await runtime.dispose(worker)
  await runtime.dispose(provider)
})

test('a captured protocol callback retains its key, request and response types', () => {
  const source = fileURLToPath(new URL('./host-ingress.types.ts', import.meta.url))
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
