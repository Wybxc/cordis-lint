import assert from 'node:assert/strict'
import { test } from 'node:test'
import { ContributionStore } from '../lib/effects/contributions.js'

test('identical contributions have independent receipts and withdrawal survives key mutation', () => {
  const store = new ContributionStore()
  const key = ['docs', '/help']
  const original = [...key]
  const entry = { title: 'Help' }
  const first = store.add(key, entry)
  const second = store.add(original, entry)
  const later = { title: 'Updated help' }
  const third = store.add(original, later)
  const removeOther = store.add(['docs', '/index'], entry)
  key[1] = '/changed'
  assert.deepEqual([...store.entries(original)], [entry, entry, later])
  assert.deepEqual([...store.entries(key)], [])
  first()
  first()
  assert.deepEqual([...store.entries(original)], [entry, later])
  second()
  third()
  const replacement = store.add(original, later)
  third()
  assert.deepEqual([...store.entries(original)], [later])
  replacement()
  assert.deepEqual([...store.entries(original)], [])
  assert.deepEqual([...store.entries(['docs', '/index'])], [entry])
  removeOther()
})
