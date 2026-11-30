import assert from 'node:assert/strict'
import { test } from 'node:test'
import * as api from 'cordis-safe'
import {
  observeTransientCandidate,
  runSpawnRestartEvidence,
} from '../../verification/conformance/causal-generation-evidence.mjs'
import {
  runReentrantSweepEvidence,
  runSchedulerOriginEvidence,
} from '../../verification/conformance/scheduler-origin-evidence.mjs'

test('retirement reentry sweeps a newly stale provider before starting its consumer', async () => {
  await runReentrantSweepEvidence(api)
})

test('root optional captures can match across a transient winner and automatic rebuild', async () => {
  const { previous, rebuilt, providerGenerations, survivorAtObserverClose } = observeTransientCandidate(
    await runSchedulerOriginEvidence(api),
  )
  assert.equal(previous.instance, rebuilt.instance)
  assert.notEqual(previous.generation, rebuilt.generation)
  assert.deepEqual(previous.view, rebuilt.view)
  assert.equal(survivorAtObserverClose, providerGenerations[1])
})

test('a saved SQLite startup failure is sticky until restart and has budgeted descendants', async () => {
  const { budgetUses, failedChildren, released } = await runSpawnRestartEvidence(api)
  assert.deepEqual(
    [...budgetUses.values()].map(({ budget, spawned }) => [budget, spawned]),
    [
      [5, 2],
      [5, 2],
      [2, 0],
      [2, 2],
      [2, 2],
      [0, 0],
      [0, 0],
      [0, 0],
      [0, 0],
    ],
  )
  assert.equal(failedChildren, 2)
  assert.deepEqual(released, [1, 2])
})
