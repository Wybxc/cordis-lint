import assert from 'node:assert/strict'
import { test } from 'node:test'
import { defineComponent, defineService, operation, select } from '../lib/index.js'
import { defineRealm, exportLane, resolveLane } from '../lib/effects/realm.js'
import { admitRealms } from '../lib/effects/admission.js'

const Tools = defineService('tools', { launch: operation() })
const Model = defineService('model', { read: operation(), mutate: operation() })
const Index = defineService('index', {})
const Read = select(Model, { invoke: ['read'] })
const Owner = defineComponent({ name: 'owner', exports: [Model] }, () => {})
const Child = defineComponent({ name: 'child', requires: [Read] }, () => {})
const Tenant = defineComponent(
  { name: 'tenant', requires: [Read], optional: [Index], children: [Child], exports: [Tools] },
  () => {},
)
const Cyclic = defineComponent({ name: 'cyclic', requires: [Tools], exports: [Index] }, () => {})

test('isolates local lanes while sharing one explicitly attenuated Model and preserving exact alias identity', () => {
  const shared = defineRealm('shared')
  const rights = [Read]
  const alpha = defineRealm('alpha', { imports: [{ service: Model, from: shared, allow: rights }] })
  const beta = defineRealm('beta', { imports: [{ service: Model, from: alpha }] })
  rights.push(Model)
  assert.notEqual(resolveLane(alpha, Tools), resolveLane(beta, Tools))
  assert.equal(resolveLane(alpha, Read), resolveLane(beta, Read))
  assert.equal(resolveLane(beta, Read), exportLane(shared, Model))
  assert.throws(() => resolveLane(alpha, Model), /does not grant/)
  assert.throws(() => resolveLane(beta, select(Model, { invoke: ['read'] })), /does not grant/)
  assert.throws(
    () =>
      defineRealm('tries to widen beta', { imports: [{ service: Model, from: beta, allow: [Model] }] }),
    /cannot widen/,
  )
  assert.throws(() => exportLane(alpha, Model), /cannot export/)
})

test('rank admission is prospective, independent across lanes, and preserves existing catalog on refusal', () => {
  const shared = defineRealm('shared')
  const alpha = defineRealm('alpha', { imports: [{ service: Model, from: shared, allow: [Read] }] })
  const beta = defineRealm('beta', { imports: [{ service: Model, from: shared, allow: [Read] }] })
  const independent = defineRealm('independent late')
  const roots = [
    { realm: shared, component: Owner },
    { realm: alpha, component: Tenant },
    { realm: beta, component: Tenant },
  ]
  const catalog = admitRealms(roots)
  assert.notEqual(catalog.roots.get(alpha).get(Tenant), catalog.roots.get(beta).get(Tenant))
  assert.equal(catalog.ranks.size, 5)
  assert.deepEqual([...catalog.ranks.values()].sort(), [0, 1, 1, 2, 2])
  assert.throws(() => admitRealms([...roots, { realm: alpha, component: Cyclic }]), /dependency cycle/)
  assert.equal(catalog.roots.get(alpha).has(Cyclic), false)
  assert.equal(catalog.ranks.size, 5)
  const allowed = admitRealms([...roots, { realm: independent, component: Cyclic }])
  assert.equal(allowed.roots.get(independent).has(Cyclic), true)
  assert.throws(
    () => admitRealms([{ realm: {}, component: defineComponent({ name: 'empty' }, () => {}) }]),
    /Expected a Realm/,
  )
})
