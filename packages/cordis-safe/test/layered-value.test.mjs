import assert from 'node:assert/strict'
import { test } from 'node:test'
import { createLayeredValue, defineIdentityKey } from '../lib/index.js'

const signal = new AbortController().signal

test('the same setting identity has one writer until the last lease retires', () => {
  let actual = 'base'
  const target = {
    key: defineIdentityKey('setting'),
    read: () => actual,
    write(value) {
      actual = value
    },
  }
  const firstOwner = createLayeredValue(target)
  const secondOwner = createLayeredValue(target)
  const firstDriver = firstOwner.layer({ value: 'first' })
  const secondDriver = secondOwner.layer({ value: 'second' })
  const first = firstDriver.acquire(signal)
  const duplicate = firstDriver.acquire(signal)

  assert.throws(() => secondDriver.acquire(signal), /active owner/)
  assert.throws(() => secondDriver.release(first), /live lease/)
  firstDriver.release(first)
  assert.throws(() => firstDriver.release(first), /live lease/)
  assert.equal(actual, 'first')
  assert.throws(() => secondDriver.acquire(signal), /active owner/)
  firstDriver.release(duplicate)
  assert.equal(actual, 'base')

  const second = secondDriver.acquire(signal)
  assert.equal(actual, 'second')
  secondDriver.release(second)
  assert.equal(actual, 'base')
})

test('structural equality survives reordered properties and later caller mutation', () => {
  let actual = { a: [0], b: 'base' }
  let writes = 0
  const owner = createLayeredValue({
    key: defineIdentityKey('data'),
    read: () => actual,
    write(value) {
      writes++
      actual = value
    },
  })
  const input = { value: { b: 'ranked', a: [1] }, priority: 7 }
  const left = owner.layer(input)
  input.value.a.push(2)
  const right = owner.layer({ value: { a: [1], b: 'ranked' }, priority: 7 })
  const leftLease = left.acquire(signal)
  const rightLease = right.acquire(signal)

  assert.equal(writes, 1)
  assert.deepEqual([...owner.inspect().value.a], [1])
  assert.ok(Object.isFrozen(actual.a))
  left.release(leftLease)
  assert.equal(writes, 1)
  right.release(rightLease)
  assert.equal(writes, 2)
  assert.deepEqual([...actual.a], [0])
  assert.deepEqual(owner.inspect(), { kind: 'idle' })
})

test('a write that throws after changing the host blocks further physical writes', () => {
  let actual = 'base'
  let failing = true
  const expectedError = new Error('host write changed the cell before throwing')
  const target = {
    key: defineIdentityKey('failure fixture'),
    read: () => actual,
    write(value) {
      actual = value
      if (failing && value === 'failed') throw expectedError
    },
  }
  const owner = createLayeredValue(target)
  const held = owner.layer({ value: 'held' })
  const heldLease = held.acquire(signal)
  const bad = owner.layer({ value: 'failed', priority: 1 })
  assert.throws(() => bad.acquire(signal), { cause: expectedError })
  assert.equal(owner.inspect().kind, 'failed')
  assert.throws(() => held.release(heldLease), { cause: expectedError })
  assert.equal(actual, 'failed')
  assert.throws(() => held.release(heldLease), /live lease/)

  failing = false
  const fresh = createLayeredValue(target).layer({ value: 'fresh' })
  fresh.release(fresh.acquire(signal))
  assert.equal(actual, 'failed')
})
