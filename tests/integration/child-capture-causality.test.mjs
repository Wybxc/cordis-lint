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

test('a same-child retry keeps a nearer SQLite workspace and a distinct private grandparent archive', async () => {
  const { oldBegins, parentClose, privateAncestry } = await runChildCaptureCausalityEvidence(
    api,
    'notification',
    { deepAncestry: true },
  )
  const { workspaceLane, archiveLane, grandparent, parent } = privateAncestry
  assert.notEqual(workspaceLane, archiveLane)
  assert.notEqual(grandparent, parent)
  const [failed, retry] = oldBegins
  assert.equal(retry.instance, failed.instance)
  for (const { view } of oldBegins) {
    const captures = new Map(view)
    assert.equal(captures.get(workspaceLane), parent)
    assert.equal(captures.get(archiveLane), grandparent)
  }
  assert.deepEqual(parentClose.generations, [grandparent, parent, retry.generation])
})
