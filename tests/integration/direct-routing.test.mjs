import assert from 'node:assert/strict'
import { test } from 'node:test'
import {
  callback,
  createLifecycleRuntime,
  defineComponent,
  defineProtocol,
  multicast,
  operation,
} from 'cordis-safe'

const absent = { kind: 'absent' }
const value = (value) => ({ kind: 'value', value })
const delivered = { kind: 'delivered', fulfilled: 1, rejected: [] }

test('reentrant projector lookup ranks only eligible callbacks during provider handover', async () => {
  let duringClose
  let retiring
  let onProjection
  const Routes = defineProtocol('routes', {
    get: callback({
      key(path, priority) {
        const action = onProjection
        onProjection = undefined
        action?.()
        return { key: path, priority }
      },
    }),
  })
  const Clock = defineProtocol('clock', { generation: operation() })
  const Router = defineComponent({ name: 'router', exports: [Routes] }, (ctx) => {
    ctx.provide(Routes)
  })
  const Primary = defineComponent(
    { name: 'primary clock', exports: [{ service: Clock, priority: 2 }] },
    (ctx) => {
      ctx.provide(Clock, { generation: () => 'primary' })
      const signal = ctx.signal
      ctx.acquire({
        acquire() {
          const inspectRoute = () => {
            duringClose = host.get('/notes', 0, undefined)
          }
          signal.addEventListener('abort', inspectRoute, { once: true })
          return inspectRoute
        },
        release(inspectRoute) {
          signal.removeEventListener('abort', inspectRoute)
        },
      })
    },
  )
  const Standby = defineComponent(
    { name: 'standby clock', exports: [{ service: Clock, priority: 1 }] },
    (ctx) => {
      ctx.provide(Clock, { generation: () => 'standby' })
    },
  )
  const Fallback = defineComponent({ name: 'fallback', requires: [Routes] }, (ctx) => {
    ctx.use(Routes).get('/notes', 0, () => 'fallback')
  })
  const Contender = defineComponent({ name: 'contender', requires: [Routes, Clock] }, (ctx) => {
    ctx.use(Routes).get('/notes', 10, (_, scope) => scope.use(Clock).generation())
  })
  const runtime = createLifecycleRuntime({ roots: [Router, Primary, Standby, Fallback, Contender] })
  const host = runtime.bind(Routes)
  const router = runtime.install(Router, undefined)
  const primary = runtime.install(Primary, undefined)
  const standby = runtime.install(Standby, undefined)
  const fallback = runtime.install(Fallback, undefined)
  const left = runtime.install(Contender, undefined)
  const right = runtime.install(Contender, undefined)

  try {
    await runtime.settle()
    assert.deepEqual(await host.get('/notes', 0, undefined), { kind: 'conflict' })
    onProjection = () => {
      retiring = runtime.dispose(primary)
    }
    assert.deepEqual(await host.get('/notes', 0, undefined), value('fallback'))
    assert.ok(duringClose, 'Provider abort should synchronously reenter the bound lookup.')
    assert.deepEqual(await duringClose, value('fallback'))

    await retiring
    await runtime.settle()
    assert.deepEqual(await host.get('/notes', 0, undefined), { kind: 'conflict' })
    await runtime.dispose(left)
    assert.deepEqual(await host.get('/notes', 0, undefined), value('standby'))
  } finally {
    onProjection = undefined
    for (const handle of [left, right, fallback, primary, standby, router]) {
      await runtime.dispose(handle)
    }
    await retiring
  }
  assert.deepEqual(runtime.inspect().cleanupFailures, [])
})

test(
  'a nested multicast retains the old view and cannot start work on a replacement',
  { timeout: 15_000 },
  async (context) => {
    const Bus = defineProtocol('event journal', {
      read: operation(),
      write: multicast(),
      indexed: multicast(),
    })
    const entered = Promise.withResolvers()
    const resume = Promise.withResolvers()
    const indexed = []
    context.signal.addEventListener('abort', () => resume.resolve(), { once: true })
    let open = false
    let nested
    let readAfterClose

    const Primary = defineComponent(
      { name: 'primary journal', exports: [{ service: Bus, priority: 2 }] },
      (ctx) => {
        ctx.acquire({
          acquire() {
            open = true
          },
          release() {
            open = false
          },
        })
        ctx.provide(Bus, {
          read() {
            assert.equal(open, true)
            return 'primary'
          },
        })
        const bus = ctx.use(Bus)
        bus.indexed((note) => {
          indexed.push(['primary', note])
        })
        bus.write(async (note, scope) => {
          const held = scope.use(Bus)
          entered.resolve(held.read())
          await resume.promise
          nested = await held.indexed(note)
          readAfterClose = held.read()
        })
      },
    )
    const Standby = defineComponent(
      { name: 'standby journal', exports: [{ service: Bus, priority: 1 }] },
      (ctx) => {
        ctx.provide(Bus, { read: () => 'standby' })
        ctx.use(Bus).indexed((note) => {
          indexed.push(['standby', note])
        })
      },
    )
    const runtime = createLifecycleRuntime({ roots: [Primary, Standby] })
    const primary = runtime.install(Primary, undefined)
    const standby = runtime.install(Standby, undefined)
    await runtime.settle()
    const host = runtime.bind(Bus)
    let request
    let retiring

    try {
      assert.deepEqual(await host.indexed('before handover'), delivered)
      request = host.write('held primary payload')
      assert.equal(await Promise.race([entered.promise, request]), 'primary')
      retiring = runtime.dispose(primary)
      assert.equal(open, true)
      assert.deepEqual(await host.indexed('fresh host payload'), delivered)
      assert.deepEqual(indexed, [
        ['primary', 'before handover'],
        ['standby', 'fresh host payload'],
      ])

      resume.resolve()
      assert.deepEqual(await request, delivered)
      assert.equal(readAfterClose, 'primary')
      assert.deepEqual(nested, absent)
      assert.deepEqual(indexed, [
        ['primary', 'before handover'],
        ['standby', 'fresh host payload'],
      ])
      await retiring
      assert.equal(open, false)
    } finally {
      resume.resolve()
      await Promise.allSettled([request, retiring])
      await runtime.dispose(primary)
      await runtime.dispose(standby)
    }
    assert.deepEqual(runtime.inspect().cleanupFailures, [])
  },
)
