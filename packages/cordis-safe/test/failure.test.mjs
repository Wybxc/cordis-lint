import assert from 'node:assert/strict'
import { test } from 'node:test'
import { createRuntime, definePlan } from '../lib/index.js'

const plan = definePlan({
  components: {
    Provider: { requires: [], provides: ['key'], program: [{ op: 'provide', key: 'key' }] },
    Fails: {
      requires: ['key'],
      provides: [],
      program: [{ op: 'put', key: 'key', slot: 'temporary', value: true }, { op: 'fail' }],
    },
  },
})

const step = (runtime, fiber, kind) => {
  const transition = runtime.advance({ kind, fiber })
  assert(transition, `expected ${kind} on fiber ${fiber}`)
  return transition
}

test('superseded profile treats a stale failing step as diversion and leaves no failure mark', () => {
  const runtime = createRuntime(plan, { profile: 'superseded' })
  const provider = runtime.install('Provider')
  runtime.settle()
  const consumer = runtime.install('Fails')
  step(runtime, consumer, 'begin')
  step(runtime, consumer, 'step')
  runtime.dispose(provider)
  step(runtime, provider, 'leave')
  assert.deepEqual(step(runtime, consumer, 'step').event, { kind: 'status', status: 'unloading' })
  runtime.settle()
  assert.equal(runtime.snapshot().fibers.find((fiber) => fiber.id === consumer).failure, undefined)
})

test('view-scoped profile clears only an obsolete failure and retries against the new provision', () => {
  const runtime = createRuntime(plan, { profile: 'view-scoped-failures' })
  const provider = runtime.install('Provider')
  const consumer = runtime.install('Fails')
  runtime.settle()
  const failure = () => runtime.inspect().fibers.find((fiber) => fiber.id === consumer)
  assert.equal(failure().failure, 'user')
  assert.equal(runtime.advance({ kind: 'clear-failure', fiber: consumer }), undefined)
  const firstView = failure().failureView

  runtime.restart(provider)
  const transitions = runtime.settle()
  assert(transitions.some(({ label }) => label.kind === 'clear-failure' && label.fiber === consumer))
  assert.equal(failure().failure, 'user')
  assert.notDeepEqual(failure().failureView, firstView)
  assert.deepEqual(runtime.read('key', 'temporary'), { kind: 'absent' })
  assert.deepEqual(runtime.enabled(), [])
})

test('confluent startup admits nonproviding children and keeps orchestration rooted', () => {
  const nested = definePlan({
    components: {
      host: { requires: [], provides: [], program: [{ op: 'spawn', component: 'child' }] },
      child: { requires: [], provides: [], program: [] },
    },
  })
  const runtime = createRuntime(nested, { profile: 'confluent-failures' })
  const root = runtime.install('host')
  runtime.settle()
  const child = runtime.inspect().fibers.find((fiber) => fiber.parent === root).id
  const before = runtime.inspect()
  for (const operation of ['dispose', 'restart', 'reset']) {
    assert.throws(() => runtime[operation](child), /root orchestration/)
  }
  assert.throws(() => runtime.react(root, 'event'), /outside confluent startup/)
  assert.deepEqual(runtime.inspect(), before)
  runtime.dispose(root)
  runtime.settle()
  assert.deepEqual(runtime.inspect().fibers, [])

  const unrestricted = createRuntime(nested, { profile: 'view-scoped-failures' })
  unrestricted.install('host')
  unrestricted.settle()
  const unrestrictedChild = unrestricted.inspect().fibers.find((fiber) => fiber.parent !== null).id
  unrestricted.dispose(unrestrictedChild)
  unrestricted.settle()
  assert.equal(
    unrestricted.inspect().fibers.some((fiber) => fiber.id === unrestrictedChild),
    false,
  )
})

test('confluent startup rejects admission outside its declaration premises', () => {
  const optional = definePlan({
    components: { plugin: { requires: [], optional: ['service'], provides: [], program: [] } },
  })
  assert.throws(
    () => createRuntime(optional, { profile: 'confluent-failures' }),
    (error) =>
      error.diagnostics?.[0]?.code === 'failure-profile' &&
      error.diagnostics[0].path.join('.') === 'components.plugin.optional',
  )
  assert.doesNotThrow(() => createRuntime(optional))
})
