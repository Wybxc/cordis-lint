import assert from 'node:assert/strict'
import { test } from 'node:test'
import { createScopedRuntime, defineScopedPlan } from 'cordis-safe'

const need = (key) => ({ kind: 'global', key })
const component = (fields) => ({ requires: [], private: [], exports: {}, program: [], ...fields })
const exporter = (key, priority, origin) =>
  component({
    exports: { [key]: priority },
    program: [{ op: 'provide', key, initial: { origin } }],
  })

function fixture() {
  const runtime = createScopedRuntime(
    defineScopedPlan({
      roots: ['low', 'high', 'clock', 'parent'],
      components: {
        low: exporter('catalog', 1, 'low'),
        high: exporter('catalog', 2, 'high'),
        clock: exporter('clock', 1, 'clock'),
        parent: component({
          requires: [need('clock'), need('catalog')],
          program: [{ op: 'spawn', component: 'worker' }],
          reactions: { refresh: 'worker' },
        }),
        worker: component({
          requires: [need('catalog'), need('clock')],
          program: [{ op: 'put', key: 'catalog', slot: 'worker', value: 'ready' }],
        }),
      },
    }),
  )

  function advance(fiber, kind) {
    const label = { fiber, kind }
    const transition = runtime.advance(label)
    assert.deepEqual(transition?.label, label)
    return transition.event
  }

  function activate(component) {
    const id = runtime.install(component)
    advance(id, 'begin')
    advance(id, 'step')
    advance(id, 'step')
    return id
  }

  function inspect(id) {
    return runtime.inspect().fibers.find((fiber) => fiber.id === id)
  }

  function provision(owner, name) {
    const binding = runtime
      .inspect()
      .bindings.find((binding) => binding.owner === owner && binding.name === name)
    assert.ok(binding)
    return { key: binding.key, provision: binding.provision }
  }

  activate('low')
  const clock = activate('clock')
  const parent = runtime.install('parent')
  return { runtime, advance, activate, inspect, provision, clock, parent }
}

test('inactive startup children retain their inherited choice through a parent diversion', () => {
  const { runtime, advance, activate, inspect, provision, clock, parent } = fixture()
  advance(parent, 'begin')
  const spawned = advance(parent, 'step')
  assert.equal(spawned.kind, 'spawn')
  const old = spawned.child
  assert.ok(runtime.enabled().some(({ fiber, kind }) => fiber === old && kind === 'begin'))
  const high = activate('high')
  assert.equal(runtime.advance({ fiber: old, kind: 'begin' }), undefined)
  assert.ok(runtime.enabled().some(({ fiber, kind }) => fiber === parent && kind === 'divert'))
  const catalog = runtime.snapshot().services.find(({ key }) => key === 'catalog')
  assert.equal(catalog.owner, high)
  assert.deepEqual(catalog.slots, [{ slot: 'origin', resolution: { kind: 'value', value: 'high' } }])
  assert.deepEqual(runtime.read('catalog', 'worker'), { kind: 'absent' })

  const settled = runtime.settle()
  assert.ok(settled.some(({ label }) => label.fiber === old && label.kind === 'remove'))
  const current = runtime.inspect().fibers.find(({ component }) => component === 'worker')
  assert.ok(current)
  assert.notEqual(current.id, old)
  assert.equal(current.status, 'active')
  assert.deepEqual(current.view, [provision(high, 'catalog'), provision(clock, 'clock')])
  assert.deepEqual(inspect(parent).view, [provision(clock, 'clock'), provision(high, 'catalog')])
  assert.deepEqual(runtime.read('catalog', 'worker'), { kind: 'value', value: 'ready' })
})

test('a stale active parent can react, but its new child must wait on the inherited choice', () => {
  const { runtime, activate, inspect, provision, clock, parent } = fixture()
  runtime.settle()
  assert.equal(inspect(parent).status, 'active')
  assert.deepEqual(runtime.read('catalog', 'worker'), { kind: 'value', value: 'ready' })
  const high = activate('high')
  assert.equal(inspect(parent).status, 'active')
  const stale = runtime.react(parent, 'refresh')
  assert.equal(inspect(stale).status, 'inactive')
  assert.equal(runtime.advance({ fiber: stale, kind: 'begin' }), undefined)
  assert.deepEqual(runtime.read('catalog', 'worker'), { kind: 'absent' })

  runtime.settle()
  assert.equal(inspect(stale), undefined)
  const fresh = runtime.react(parent, 'refresh')
  runtime.settle()
  assert.equal(inspect(fresh).status, 'active')
  assert.deepEqual(inspect(fresh).view, [provision(high, 'catalog'), provision(clock, 'clock')])
  assert.deepEqual(runtime.read('catalog', 'worker'), { kind: 'value', value: 'ready' })
})
