import assert from 'node:assert/strict'
import { test } from 'node:test'
import * as api from 'cordis-safe'
import { runChildCaptureCausalityEvidence } from '../../verification/conformance/child-capture-causality-evidence.mjs'

test('a host withdrawal rebuilds the workspace and spawns a new search page', async () => {
  const { oldBegins } = await runChildCaptureCausalityEvidence(api, 'host')
  assert.equal(oldBegins.length, 1)
})

test('a notification withdrawal can retry the same search page before its parent closes', async () => {
  const { oldBegins, parentClose } = await runChildCaptureCausalityEvidence(api, 'notification')
  assert.equal(oldBegins.length, 2)
  assert.equal(oldBegins[0].instance, oldBegins[1].instance)
  assert.ok(parentClose.generations.includes(oldBegins[1].generation))
})
