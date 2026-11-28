import assert from 'node:assert/strict'
import { test } from 'node:test'
import { createResourceRuntime, createRuntime, definePlan, describePlan } from '../lib/index.js'

const acquire = (driver, slot = driver) => ({
  op: 'acquire',
  driver,
  key: 'shared',
  slot,
  value: { nested: [driver] },
})

function plan(program, world = {}) {
  return definePlan({
    components: {
      host: { requires: [], provides: ['shared'], program: [{ op: 'provide', key: 'shared' }] },
      client: { requires: ['shared'], provides: [], world, program },
    },
  })
}

test('resource instructions require a scoped runtime and an own callable driver', () => {
  const program = [{ op: 'read', request: 'flag', as: 'status' }, acquire('toString')]
  const declared = plan(program, { flag: { kind: 'value', value: true } })
  const path = ['components', 'client', 'program', 1]
  assert.deepEqual(describePlan(declared).resourceAcquisitions, [
    { component: 'client', driver: 'toString', path },
  ])
  assert.throws(
    () => createRuntime(declared),
    (error) =>
      error.diagnostics?.some(
        (diagnostic) =>
          diagnostic.code === 'resource-runtime-required' &&
          diagnostic.path.join('.') === path.join('.'),
      ),
  )
  assert.throws(
    () => createResourceRuntime(declared, {}),
    (error) =>
      error.diagnostics?.some(
        (diagnostic) =>
          diagnostic.code === 'missing-resource-driver' &&
          diagnostic.path.join('.') === [...path, 'driver'].join('.'),
      ),
  )

  const refused = plan(program, { flag: { kind: 'refused' } })
  assert.deepEqual(describePlan(refused).resourceAcquisitions, [])
  assert.doesNotThrow(() => createRuntime(refused))
  assert.doesNotThrow(() => createResourceRuntime(refused, {}))
})

test('a rejected acquire marks the loading fiber and releases prior resources', async () => {
  const effects = []
  const runtime = createResourceRuntime(plan([acquire('good'), acquire('denied')]), {
    good: async (request) => {
      assert(Object.isFrozen(request))
      assert(Object.isFrozen(request.value.nested))
      effects.push('acquire')
      return async () => {
        effects.push('release')
      }
    },
    denied: async () => {
      throw new Error('permission declined')
    },
  })
  await runtime.install('host')
  const client = await runtime.install('client')
  const transitions = await runtime.settle()
  assert.deepEqual(effects, ['acquire', 'release'])
  assert.equal(runtime.inspect().fibers.find(({ id }) => id === client).failure, 'operation')
  assert.deepEqual(runtime.read('shared', 'good'), { kind: 'absent' })
  assert.deepEqual(runtime.read('shared', 'denied'), { kind: 'absent' })
  const [accepted, denied] = transitions.flatMap(({ resource }) => resource ?? [])
  assert.equal(accepted.phase, 'acquired')
  assert.equal(denied.phase, 'acquire-failed')
  assert.equal(denied.token, accepted.token + 1)
  assert.deepEqual(runtime.inspect().held, [])
  assert.deepEqual(runtime.inspect().released, [accepted.token])
  assert.deepEqual(runtime.inspect().leaked, [])
  assert.deepEqual(runtime.inspect().resourceFailures, [denied])
  assert.equal(denied.message, 'permission declined')
})

test('resource release serializes overlapping administrative inputs and keeps cleanup ordered', async () => {
  const reachedRelease = Promise.withResolvers()
  const finishRelease = Promise.withResolvers()
  let generation = 0

  const runtime = createResourceRuntime(plan([acquire('listener')]), {
    listener: () => {
      generation++
      if (generation !== 1) return () => {}
      return async () => {
        reachedRelease.resolve()
        await finishRelease.promise
      }
    },
  })
  const provider = await runtime.install('host')
  const first = await runtime.install('client')
  await runtime.settle()
  const firstToken = runtime.inspect().held[0]

  await runtime.dispose(first)
  const unloading = runtime.settle()
  try {
    await reachedRelease.promise
    const replacement = runtime.install('client')
    assert.deepEqual(runtime.inspect().held, [firstToken])
    assert.equal(runtime.snapshot().fibers.filter((fiber) => fiber.component === 'client').length, 1)
    finishRelease.resolve()
    await unloading
    const second = await replacement
    await runtime.settle()
    assert.equal(generation, 2)
    assert.deepEqual(runtime.inspect().released, [firstToken])
    assert.equal(runtime.inspect().fibers.find(({ id }) => id === second).status, 'active')
    await runtime.dispose(provider)
    await runtime.dispose(second)
    await runtime.settle()
    assert.deepEqual(runtime.inspect().held, [])
    assert.deepEqual(runtime.inspect().leaked, [])
    assert.equal(runtime.inspect().released.length, 2)
  } finally {
    finishRelease.resolve()
    await unloading
  }
})
