import assert from 'node:assert/strict'
import { test } from 'node:test'
import { runLexicalGuardedEvidence } from '../../verification/conformance/lexical-guarded-evidence.mjs'
import { observeGuardedLexicalReadsInChild } from '../../verification/conformance/lexical-guarded-reads.mjs'

test('guarded provisioning selects a lexical child and rolls back a prior-frame TDZ', async () => {
  const { activation, cached, duplicate } = await runLexicalGuardedEvidence()
  const { branch, child, aborted } = activation
  assert.equal(child.begin.instance, branch.spawn.instance)
  assert.ok(
    child.begin.view.some(
      ([service, generation]) =>
        service === branch.provision.service && generation === branch.begin.generation,
    ),
  )
  assert.equal(child.invocation.registration, child.registration.token)
  assert.equal(aborted.undo.token, aborted.registration.token)
  assert.match(aborted.error, /ready.*before initialization/)
  assert.deepEqual(cached.attempts, [])
  assert.deepEqual(
    duplicate.attempts.map(({ kind }) => kind),
    ['ordered-next', 'ordered-next-refused'],
  )
})

test('the active caller slot differs from the binding retained by a returned helper', () => {
  const captures = observeGuardedLexicalReadsInChild()
  const value = (value) => ({ kind: 'value', value })
  assert.deepEqual(
    captures.map(({ case: id, answer, contrast }) => [id, answer, contrast]),
    [
      ['version', value(3), undefined],
      ['numeric-guard', value(3), undefined],
      ['prior-tdz', { kind: 'unavailable' }, value(true)],
      ['cached-capture', value(false), value(true)],
      ['repeat-capture', value(true), value(false)],
    ],
  )
})
