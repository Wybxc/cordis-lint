import assert from 'node:assert/strict'
import { test } from 'node:test'
import { CallbackRegistry } from '../lib/effects/registry.js'

test('equal callback references remain separate contributions with exact withdrawal', () => {
  const registry = new CallbackRegistry()
  const handler = () => {}
  const owner = {}
  const select = () => registry.select('/callback', () => true)
  const withdrawFirst = registry.register('/callback', owner, handler, 0)
  const withdrawSecond = registry.register('/callback', owner, handler, 0)
  assert.deepEqual(select(), { kind: 'conflict' })

  withdrawFirst()
  assert.deepEqual(select(), { kind: 'value', value: { owner, handler, priority: 0 } })
  withdrawSecond()
  assert.deepEqual(select(), { kind: 'absent' })

  const withdrawReplacement = registry.register('/callback', owner, handler, 1)
  withdrawSecond()
  assert.deepEqual(select(), { kind: 'value', value: { owner, handler, priority: 1 } })
  withdrawReplacement()
  assert.deepEqual(select(), { kind: 'absent' })
})

test('only active candidates contend for the highest priority', () => {
  const registry = new CallbackRegistry()
  const first = { active: true }
  const second = { active: true }
  const top = { active: true }
  const select = () => registry.select('/callback', ({ active }) => active)

  registry.register('/callback', first, () => 'first', 1)
  registry.register('/callback', second, () => 'second', 1)
  registry.register('/callback', top, () => 'top', 2)
  assert.equal(select().value.handler(), 'top')

  top.active = false
  assert.deepEqual(select(), { kind: 'conflict' })
  first.active = false
  assert.equal(select().value.handler(), 'second')
  second.active = false
  assert.deepEqual(select(), { kind: 'absent' })
})
