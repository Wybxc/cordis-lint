import assert from 'node:assert/strict'
import { test } from 'node:test'
import * as api from 'cordis-safe'
import { runChildCaptureCausalityEvidence } from '../../verification/conformance/child-capture-causality-evidence.mjs'

test('a host withdrawal rebuilds the workspace and spawns a new search page without an index', async () => {
  const { oldBegins, replacement, refusal } = await runChildCaptureCausalityEvidence(api, 'host')
  assert.equal(oldBegins.length, 1)
  assert.notEqual(replacement.instance, oldBegins[0].instance)
  assert.equal(refusal.fallbackView, undefined)
  assert.equal(replacement.view.length, refusal.absentView.length)
})

test('notification withdrawal prevents the failed child from retrying with the Index missing', async () => {
  const { oldBegins, parentClose, replacement, refusal } = await runChildCaptureCausalityEvidence(
    api,
    'notification',
  )
  assert.equal(oldBegins.length, 1)
  assert.notEqual(replacement.instance, oldBegins[0].instance)
  assert.equal(refusal.fallbackView, undefined)
  assert.equal(replacement.view.length, refusal.absentView.length)
  assert.deepEqual(parentClose.generations, [parentClose.generation])
})

test('notification withdrawal admits the standby index only under a fresh workspace parent', async () => {
  const { oldBegins, parentClose, replacement, refusal } = await runChildCaptureCausalityEvidence(
    api,
    'notification',
    { withStandby: true },
  )
  const [failed] = oldBegins
  assert.equal(oldBegins.length, 1)
  assert.notEqual(failed.instance, replacement.instance)
  assert.notDeepEqual(failed.view.at(-1), replacement.view.at(-1))
  assert.deepEqual(replacement.view.at(-1), refusal.fallbackView.at(-1))
  assert.deepEqual(parentClose.generations, [parentClose.generation])
})

test('a rebuilt search page binds the nearest SQLite workspace and the distinct private ancestor archive', async () => {
  const { oldBegins, parentClose, privateAncestry, replacement } =
    await runChildCaptureCausalityEvidence(api, 'notification', {
      deepAncestry: true,
      withStandby: true,
    })
  const { workspaceLane, archiveLane, grandparent, parent, replacementGrandparent, replacementParent } =
    privateAncestry
  assert.notEqual(workspaceLane, archiveLane)
  assert.notEqual(grandparent, parent)
  assert.notEqual(replacementGrandparent, replacementParent)
  assert.notEqual(parent, replacementParent)
  assert.notEqual(grandparent, replacementGrandparent)
  const [failed] = oldBegins
  assert.equal(oldBegins.length, 1)
  assert.notEqual(replacement.instance, failed.instance)
  const oldCaptures = new Map(failed.view)
  const replacementCaptures = new Map(replacement.view)
  assert.equal(oldCaptures.get(workspaceLane), parent)
  assert.equal(oldCaptures.get(archiveLane), grandparent)
  assert.equal(replacementCaptures.get(workspaceLane), replacementParent)
  assert.equal(replacementCaptures.get(archiveLane), replacementGrandparent)
  assert.deepEqual(parentClose.generations, [grandparent, parent])
})
