import assert from 'node:assert/strict'
import { test } from 'node:test'
import * as api from 'cordis-safe'
import { runReactiveProgressEvidence } from '../../verification/conformance/reactive-progress-evidence.mjs'

test('a finite outside restart can admit a longer feedback sequence of lifecycle requests', async () => {
  const { runs, optionalCycleRejected } = await runReactiveProgressEvidence(api)
  assert.equal(optionalCycleRejected, true)
  assert.deepEqual(
    runs.map(({ outsideRestarts, acceptedRestarts, published, closed }) => [
      outsideRestarts,
      acceptedRestarts,
      published.length,
      closed,
    ]),
    [
      [1, 3, 4, 4],
      [1, 9, 10, 10],
    ],
  )
  assert.deepEqual(
    runs.map(({ reactiveRevisions, reactiveAttempts }) => [reactiveRevisions, reactiveAttempts]),
    [
      [8, 9],
      [20, 21],
    ],
  )
  assert.ok(
    runs.every(({ published, released }) =>
      published.every((epoch, index) => released[index] === epoch),
    ),
  )
})
