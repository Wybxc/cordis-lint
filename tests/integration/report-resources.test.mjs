import assert from 'node:assert/strict'
import { createRequire } from 'node:module'
import { test } from 'node:test'
import { pathToFileURL } from 'node:url'
import { createResourceRuntime, definePlan } from 'cordis-safe'

const fromExample = createRequire(
  new URL('../../examples/existing-cordis/package.json', import.meta.url),
)
const { Context } = await import(pathToFileURL(fromExample.resolve('cordis')).href)

const event = 'beforeExit'

function beforeExitListeners(context) {
  const original = process.listeners(event)
  const acquired = new Set()
  const unrelated = () => {}
  process.on(event, unrelated)
  context.after(() => {
    const unrelatedSurvived = process.listeners(event).includes(unrelated)
    for (const listener of acquired) process.off(event, listener)
    process.off(event, unrelated)
    assert.ok(unrelatedSurvived)
    assert.deepEqual(process.listeners(event), original)
  })
  return {
    acquire() {
      const listener = () => {}
      acquired.add(listener)
      process.on(event, listener)
      return listener
    },
    release(listener) {
      process.off(event, listener)
    },
    live() {
      return process.listeners(event).filter((listener) => acquired.has(listener))
    },
  }
}

test('unowned native process listeners grow across real Cordis dependency reloads', async (context) => {
  const listeners = beforeExitListeners(context)
  const host = new Context()
  const provider = host.use((ctx) => {
    ctx.provide('reportClock', true)
  })
  const reporter = host.use({
    inject: ['reportClock'],
    apply() {
      listeners.acquire()
    },
  })
  try {
    await provider
    await reporter
    const counts = [listeners.live().length]
    for (let reload = 0; reload < 3; reload++) {
      await provider.restart()
      await reporter.await()
      counts.push(listeners.live().length)
    }
    assert.deepEqual(counts, [1, 2, 3, 4])
  } finally {
    await reporter.dispose()
    await provider.dispose()
  }
  assert.equal(listeners.live().length, 4)
})

const clockKey = 'report.clock'
const listenerDriver = 'process-before-exit'
const absent = { kind: 'absent' }

function resourcePlan(slots) {
  return definePlan({
    components: {
      clock: {
        requires: [],
        provides: [clockKey],
        program: [{ op: 'provide', key: clockKey }],
      },
      reporter: {
        requires: [clockKey],
        provides: [],
        program: [
          { op: 'put', key: clockKey, slot: 'job', value: 'reporter' },
          ...slots.map((slot) => ({
            op: 'acquire',
            key: clockKey,
            slot,
            driver: listenerDriver,
            value: slot,
          })),
        ],
      },
      sibling: {
        requires: [clockKey],
        provides: [],
        program: [{ op: 'put', key: clockKey, slot: 'sibling', value: 'ready' }],
      },
    },
  })
}

test('cordis-safe releases each owned process listener before acquiring its replacement', async (context) => {
  const listeners = beforeExitListeners(context)
  const acquisitions = []
  const runtime = createResourceRuntime(resourcePlan(['listener']), {
    [listenerDriver]: async (request) => {
      assert.ok(Object.isFrozen(request))
      assert.equal(request.driver, listenerDriver)
      assert.equal(request.key, clockKey)
      assert.equal(request.slot, 'listener')
      assert.equal(request.value, 'listener')
      assert.equal(listeners.live().length, 0)
      const listener = listeners.acquire()
      acquisitions.push({ request, listener })
      return async () => {
        await Promise.resolve()
        listeners.release(listener)
      }
    },
  })
  const clock = await runtime.install('clock')
  const reporter = await runtime.install('reporter')
  await runtime.settle()
  const counts = [listeners.live().length]
  for (let reload = 0; reload < 3; reload++) {
    await runtime.restart(clock)
    await runtime.settle()
    counts.push(listeners.live().length)
  }
  assert.deepEqual(counts, [1, 1, 1, 1])
  assert.equal(acquisitions.length, 4)
  for (const { request } of acquisitions) assert.equal(request.fiber, reporter)
  const tokens = acquisitions.map(({ request }) => request.token)
  assert.equal(new Set(tokens).size, 4)
  assert.deepEqual(listeners.live(), [acquisitions.at(-1).listener])
  assert.deepEqual(runtime.inspect().held, [tokens.at(-1)])

  await runtime.dispose(reporter)
  await runtime.settle()
  assert.deepEqual(listeners.live(), [])
  assert.deepEqual(runtime.read(clockKey, 'job'), absent)
  assert.deepEqual(runtime.read(clockKey, 'listener'), absent)
  const { held, released, leaked, resourceFailures } = runtime.inspect()
  assert.deepEqual(held, [])
  assert.deepEqual(new Set(released), new Set(tokens))
  assert.deepEqual(leaked, [])
  assert.deepEqual(resourceFailures, [])
})

test('a failed external release is logged while managed rollback and later releases finish', async (context) => {
  const listeners = beforeExitListeners(context)
  const acquisitions = new Map()
  const runtime = createResourceRuntime(resourcePlan(['healthy', 'blocked']), {
    [listenerDriver]: ({ slot, token }) => {
      const listener = listeners.acquire()
      acquisitions.set(slot, { token, listener })
      return () => {
        if (slot === 'blocked') throw new Error('fixture denied removal of beforeExit listener')
        listeners.release(listener)
      }
    },
  })
  await runtime.install('clock')
  const reporter = await runtime.install('reporter')
  await runtime.install('sibling')
  await runtime.settle()
  const healthy = acquisitions.get('healthy')
  const blocked = acquisitions.get('blocked')
  assert.ok(healthy && blocked)
  assert.deepEqual(listeners.live(), [healthy.listener, blocked.listener])
  assert.deepEqual(new Set(runtime.inspect().held), new Set([healthy.token, blocked.token]))
  assert.deepEqual(runtime.read(clockKey, 'blocked'), { kind: 'value', value: 'blocked' })

  await runtime.dispose(reporter)
  const teardown = await runtime.settle()
  const resourceEvents = teardown.flatMap(({ resource }) => (resource ? [resource] : []))
  assert.deepEqual(
    resourceEvents.map(({ phase, token }) => [phase, token]),
    [
      ['leaked', blocked.token],
      ['released', healthy.token],
    ],
  )
  assert.deepEqual(listeners.live(), [blocked.listener])
  for (const slot of ['job', 'healthy', 'blocked'])
    assert.deepEqual(runtime.read(clockKey, slot), absent)
  assert.deepEqual(runtime.read(clockKey, 'sibling'), { kind: 'value', value: 'ready' })
  assert.equal(
    runtime.snapshot().fibers.some(({ id }) => id === reporter),
    false,
  )
  const { held, released, leaked, resourceFailures } = runtime.inspect()
  assert.deepEqual(held, [])
  assert.deepEqual(released, [healthy.token])
  assert.deepEqual(leaked, [blocked.token])
  assert.equal(resourceFailures.length, 1)
  const diagnostic = resourceFailures[0]
  assert.equal(diagnostic.driver, listenerDriver)
  assert.equal(diagnostic.token, blocked.token)
  assert.equal(diagnostic.fiber, reporter)
  assert.match(diagnostic.message, /fixture denied removal/)
})
