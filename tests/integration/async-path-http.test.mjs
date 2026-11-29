import assert from 'node:assert/strict'
import { test } from 'node:test'
import { readAsyncPathHttpObservation } from '../../verification/conformance/async-path-http-evidence.mjs'

test('one registration admits the same fork from two authored helper paths', () => {
  const { hits, result } = readAsyncPathHttpObservation()
  assert.equal(hits.length, 2)
  assert.deepEqual(hits[0].points[0], hits[1].points[0])
  assert.notDeepEqual(hits[0].points.slice(1), hits[1].points.slice(1))
  const calls = hits.map(({ event }) =>
    result.trace.find(({ kind, call }) => kind === 'call' && call === event.parent),
  )
  assert.notEqual(hits[0].event.parent, hits[1].event.parent)
  assert.deepEqual(
    [calls[0].owner, calls[0].registry, calls[0].registration],
    [calls[1].owner, calls[1].registry, calls[1].registration],
  )
})
