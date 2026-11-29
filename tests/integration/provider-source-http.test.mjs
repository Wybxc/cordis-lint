import assert from 'node:assert/strict'
import { test } from 'node:test'
import { readProviderSourceHttpObservation } from '../../verification/conformance/provider-source-http-evidence.mjs'

test('authored provider scopes retain separate SQLite generations during HTTP replacement', () => {
  const { hits, result } = readProviderSourceHttpObservation()
  const calls = result.trace.filter(({ kind }) => kind === 'provider-call')
  assert.equal(hits.length, 2)
  assert.equal(calls.length, 2)
  assert.deepEqual(
    hits.map(({ event }) => event.parent),
    calls.map(({ call }) => call),
  )
  assert.equal(calls[0].service, calls[1].service)
  assert.notEqual(calls[0].generation, calls[1].generation)
  assert.ok(calls[0].pins.every((generation) => !calls[1].pins.includes(generation)))
  assert.deepEqual(hits[0].points[0], hits[1].points[0])
  assert.notDeepEqual(hits[0].points.slice(1, -1), hits[1].points.slice(1, -1))
})
