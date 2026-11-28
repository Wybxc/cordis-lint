import assert from 'node:assert/strict'
import { test } from 'node:test'
import { DataCatalog } from '../lib/effects/data-catalog.js'

test('priority observations compare immutable payloads and withdraw each token exactly', () => {
  const catalog = new DataCatalog()
  const key = ['settings', ['tenant']]
  const data = { tags: ['saved'], enabled: true }
  const active = () => true
  const a = catalog.add(key, 'a', data, 2)
  key[1][0] = 'different'
  data.tags.push('mutated')
  assert.deepEqual(catalog.observePriority(key, active), { kind: 'absent' })

  const original = ['settings', ['tenant']]
  const b = catalog.add(original, 'b', { enabled: true, tags: ['saved'] }, 2)
  let observed = catalog.observePriority(original, active)
  assert.equal(observed.kind, 'value')
  assert.ok(Object.isFrozen(observed) && Object.isFrozen(observed.value))
  assert.ok(Object.isFrozen(observed.value.tags))
  assert.deepEqual(observed.value.tags, ['saved'])

  const c = catalog.add(original, 'c', { enabled: false }, 2)
  assert.deepEqual(catalog.observePriority(original, active), { kind: 'conflict' })
  const d = catalog.add(original, 'd', null, 3)
  assert.deepEqual(catalog.observePriority(original, active), { kind: 'value', value: null })
  d()
  assert.deepEqual(catalog.observePriority(original, active), { kind: 'conflict' })
  a()
  assert.deepEqual(catalog.observePriority(original, active), { kind: 'conflict' })
  c()
  observed = catalog.observePriority(original, active)
  assert.equal(observed.value.enabled, true)
  b()
  assert.deepEqual(catalog.observePriority(original, active), { kind: 'absent' })

  catalog.add(original, 'replacement', 42)
  b()
  assert.deepEqual(catalog.observePriority(original, active), { kind: 'value', value: 42 })
})

test('multisets group canonical values in stable order and omit inactive owners', () => {
  const first = new DataCatalog()
  const second = new DataCatalog()
  const active = (owner) => owner !== 'inactive'
  const entries = [
    ['left', 'z'],
    ['right', 'a'],
    ['third', 'z'],
    ['inactive', 'a'],
  ]
  for (const [owner, value] of entries) first.add('tags', owner, value)
  for (const [owner, value] of entries.toReversed()) second.add('tags', owner, value)
  const expected = {
    kind: 'value',
    value: [
      { value: 'a', count: 1 },
      { value: 'z', count: 2 },
    ],
  }
  const actual = first.observeMultiset('tags', active)
  assert.deepEqual(actual, expected)
  assert.deepEqual(second.observeMultiset('tags', active), expected)
  assert.ok(Object.isFrozen(actual) && Object.isFrozen(actual.value))
  assert.ok(actual.value.every(Object.isFrozen))
  assert.deepEqual(first.observeMultiset('absent', active), { kind: 'value', value: [] })
})

test('catalog payload validation leaves the live bag intact and invokes no input getter', () => {
  const catalog = new DataCatalog()
  catalog.add('key', 'owner', [0])
  let calls = 0
  const trap = () => {
    calls++
    throw new Error('invalid values must never execute application code')
  }
  const cycle = {}
  cycle.self = cycle
  const invalidInputs = [
    {
      get value() {
        return trap()
      },
    },
    { bad: undefined },
    new Proxy({}, { ownKeys: trap }),
    new Date(),
    Infinity,
    cycle,
  ]
  for (const value of invalidInputs) {
    assert.throws(() => catalog.add('key', 'owner', value), TypeError)
  }
  assert.throws(() => catalog.add('key', 'owner', 12, -1), /nonnegative/)
  assert.equal(calls, 0)
  assert.deepEqual(
    catalog.observeMultiset('key', () => true),
    {
      kind: 'value',
      value: [{ value: [0], count: 1 }],
    },
  )
})
