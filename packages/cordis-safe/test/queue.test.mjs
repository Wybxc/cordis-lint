import assert from 'node:assert/strict'
import { test } from 'node:test'
import { createQueuedRuntime, definePlan, PlanRejected } from '../lib/index.js'

const hasCode = (code) => (error) => error.code === code
const provider = (key, version) => ({
  requires: [],
  provides: [key],
  program: [{ op: 'provide', key, initial: { version } }],
})
const consumer = {
  requires: ['web'],
  provides: [],
  program: [{ op: 'put', key: 'web', slot: 'dependent', value: 'active' }],
}
const makeQueue = () =>
  createQueuedRuntime(
    definePlan({
      components: {
        old: provider('web', 'old'),
        replacement: provider('web', 'new'),
        alternate: provider('web', 'alternate'),
        unrelated: provider('other', 'ready'),
        consumer,
      },
    }),
  )

test('queued replacement waits for full old-fiber removal and then reattaches the consumer', () => {
  const runtime = makeQueue()
  assert.equal('install' in runtime, false)
  assert.throws(() => runtime.enqueue('missing'), hasCode('unknown-component'))
  const oldTicket = runtime.enqueue('old')
  assert.equal(oldTicket, 0)
  assert.equal(runtime.inspect().next, 0)
  assert.deepEqual(runtime.snapshot().fibers, [])
  const { fiber: old } = runtime.admit()
  assert.equal(old, 0)
  runtime.enqueue('consumer')
  const activeConsumer = runtime.settle().find((step) => step.event.kind === 'admitted')?.event.fiber
  assert.equal(runtime.snapshot().fibers.find((fiber) => fiber.id === activeConsumer)?.status, 'active')
  assert.deepEqual(runtime.read('web', 'version'), { kind: 'value', value: 'old' })
  assert.throws(() => runtime.enqueue('replacement'), hasCode('provision-conflict'))

  runtime.dispose(old)
  const replacement = runtime.enqueue('replacement')
  const unrelated = runtime.enqueue('unrelated')
  assert.equal(replacement, 2)
  assert.throws(() => runtime.enqueue('alternate'), hasCode('provision-conflict'))
  assert.equal(runtime.admit(), undefined)
  assert.equal(runtime.advance({ kind: 'admit' }), undefined)
  assert.ok(!runtime.enabled().some((label) => label.kind === 'admit'))
  assert.deepEqual(runtime.pending(), [
    { ticket: replacement, component: 'replacement' },
    { ticket: unrelated, component: 'unrelated' },
  ])
  const readyToRemove = () =>
    runtime.enabled().find((label) => label.kind === 'remove' && label.fiber === old)
  while (!readyToRemove()) assert.ok(runtime.advance())
  assert.equal(runtime.read('web', 'version').kind, 'absent')
  assert.equal(runtime.admit(), undefined)
  assert.ok(runtime.advance(readyToRemove()))

  const admissions = runtime.settle().filter((step) => step.event.kind === 'admitted')
  assert.deepEqual(
    admissions.map((step) => step.event.ticket),
    [replacement, unrelated],
  )
  assert.ok(admissions.every((step) => step.label.kind === 'admit'))
  assert.deepEqual(runtime.pending(), [])
  assert.deepEqual(runtime.enabled(), [])
  assert.deepEqual(runtime.read('web', 'version'), { kind: 'value', value: 'new' })
  assert.deepEqual(runtime.read('web', 'dependent'), { kind: 'value', value: 'active' })
  assert.deepEqual(runtime.read('other', 'version'), { kind: 'value', value: 'ready' })
  assert.equal(runtime.snapshot().fibers.find((fiber) => fiber.id === activeConsumer)?.status, 'active')
})

test('cancellation removes the claim without reserving a fiber identity and unblocks the next request', () => {
  const runtime = makeQueue()
  runtime.enqueue('old')
  const { fiber: old } = runtime.admit()
  runtime.settle()
  runtime.dispose(old)
  const blocked = runtime.enqueue('replacement')
  const unrelated = runtime.enqueue('unrelated')
  const next = runtime.inspect().next
  const copy = runtime.pending()
  copy[0].component = 'tampered'
  copy.pop()
  assert.equal(runtime.pending()[0].component, 'replacement')
  assert.equal(runtime.pending().length, 2)
  assert.equal(runtime.admit(), undefined)
  runtime.cancel(blocked)
  assert.throws(() => runtime.cancel(blocked), hasCode('disabled-input'))
  assert.equal(runtime.inspect().next, next)
  assert.deepEqual(runtime.admit(), { ticket: unrelated, component: 'unrelated', fiber: next })
  assert.equal(runtime.enqueue('alternate'), unrelated + 1)
  runtime.settle()
  assert.deepEqual(runtime.read('web', 'version'), { kind: 'value', value: 'alternate' })
})

test('queues reject plans outside the proved no-providing-child core profile', () => {
  const child = provider('child-key', 'child')
  const parent = { requires: [], provides: [], program: [] }
  const cases = [
    [
      {
        ...parent,
        world: { status: { kind: 'value', value: true } },
        program: [
          { op: 'read', request: 'status', as: 'status' },
          { op: 'spawn', component: 'child' },
        ],
      },
      'queue-child-provision',
      ['components', 'parent', 'program', 1, 'component'],
    ],
    [{ ...parent, reactions: { attach: 'child' } }, 'queue-child-provision'],
    [{ ...parent, optional: ['perhaps'] }, 'queue-optional'],
    [{ ...parent, variants: [{ when: [], program: [] }] }, 'queue-optional'],
    [{ ...parent, reactions: { attach: { cases: { only: 'child' } } } }, 'queue-payload'],
  ]
  for (const [declaration, code, path] of cases) {
    const plan = definePlan({ components: { parent: declaration, child } })
    assert.throws(
      () => createQueuedRuntime(plan),
      (error) =>
        error instanceof PlanRejected &&
        error.diagnostics.some(
          (diagnostic) =>
            diagnostic.code === code &&
            diagnostic.path[1] === 'parent' &&
            (!path || diagnostic.path.join('.') === path.join('.')),
        ),
    )
  }
})

test('a core reaction without provisions can run while another root is queued', () => {
  const component = { requires: [], provides: [], program: [] }
  const parent = { ...component, reactions: { attach: 'child' } }
  const plan = definePlan({ components: { parent, child: component } })
  const runtime = createQueuedRuntime(plan)
  runtime.enqueue('parent')
  const { fiber } = runtime.admit()
  runtime.settle()
  runtime.enqueue('parent')
  assert.throws(() => runtime.react(fiber, 'attach', 'extra'), hasCode('disabled-input'))
  const effect = runtime.react(fiber, 'attach')
  assert.equal(runtime.snapshot().fibers.find((item) => item.id === effect)?.parent, fiber)
  runtime.settle()
  assert.deepEqual(runtime.pending(), [])
  assert.equal(runtime.snapshot().fibers.find((item) => item.id === effect)?.status, 'active')
})
