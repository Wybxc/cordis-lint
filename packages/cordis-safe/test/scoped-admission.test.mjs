import assert from 'node:assert/strict'
import { test } from 'node:test'
import { checkScopedPlan, defineScopedPlan, describeScopedPlan } from '../lib/index.js'

const component = (override = {}) => ({
  requires: [],
  private: [],
  exports: {},
  program: [],
  ...override,
})
const local = (key) => ({ kind: 'local', key })
const global = (key) => ({ kind: 'global', key })
const provide = (key) => ({ op: 'provide', key })
const spawn = (target) => ({ op: 'spawn', component: target })

const parent = (target) => component({ private: ['scope'], program: [provide('scope'), spawn(target)] })

test('scoped admission tracks bounded ranks, finite declarations and opaque descriptions', () => {
  const initial = {
    roots: ['provider', 'parent'],
    components: {
      provider: component({ exports: { catalog: 0 }, program: [provide('catalog')] }),
      parent: parent('consumer'),
      consumer: component({
        requires: [local('scope'), global('catalog')],
        program: [{ op: 'put', key: 'scope', slot: 'tool', value: true }, { op: 'fail' }],
      }),
    },
  }
  assert.deepEqual(checkScopedPlan(initial), [])
  const plan = defineScopedPlan(initial)
  initial.roots.reverse()
  const description = describeScopedPlan(plan)
  assert.deepEqual(description, {
    roots: ['provider', 'parent'],
    programBound: 2,
    rankBound: 1,
    ranks: [
      { component: 'provider', rank: 0 },
      { component: 'parent', rank: 0 },
      { component: 'consumer', rank: 1 },
    ],
    liveness: {
      eligible: true,
      rankBound: 1,
      ranks: [
        { component: 'provider', rank: 0 },
        { component: 'parent', rank: 0 },
        { component: 'consumer', rank: 1 },
      ],
    },
  })
  assert.throws(() => description.roots.push('consumer'), TypeError)
  assert.throws(() => (description.ranks[0].rank = 10), TypeError)
  assert.throws(() => describeScopedPlan({}), TypeError)
})

test('a single missing local ancestry rejects a component shared by a spawn and a reaction', () => {
  const consumer = component({ requires: [local('scope')] })
  const declaration = {
    roots: ['withPrivate', 'withoutPrivate'],
    components: {
      withPrivate: parent('consumer'),
      withoutPrivate: component({ reactions: { open: 'consumer' } }),
      consumer,
    },
  }
  assert.deepEqual(
    checkScopedPlan(declaration).map(({ code, path }) => ({ code, path })),
    [{ code: 'scoped-local-provider', path: ['components', 'consumer', 'requires', 0, 'key'] }],
  )
  assert.match(checkScopedPlan({ roots: ['consumer'], components: { consumer } })[0].message, /Root/)
})

test('scoped rank cycles preserve the original dependency path across mixed local and global keys', () => {
  const declaration = {
    roots: ['base', 'B'],
    components: {
      A: component({
        requires: [local('scope'), global('b')],
        exports: { a: 1 },
        program: [provide('a')],
      }),
      B: component({ requires: [global('a')], exports: { b: 1 }, program: [provide('b')] }),
      base: parent('A'),
    },
  }
  const { code, path } = checkScopedPlan(declaration)[0]
  assert.equal(code, 'rank-cycle')
  assert.deepEqual(path, ['components', 'A', 'requires', 1, 'key'])
})

test('a scoped plan can admit a shadowing child without satisfying the name-level liveness rank', () => {
  const declaration = {
    roots: ['base'],
    components: {
      base: parent('shadow'),
      shadow: component({
        requires: [local('scope')],
        private: ['scope'],
        program: [provide('scope')],
      }),
    },
  }
  assert.deepEqual(checkScopedPlan(declaration), [])
  const description = describeScopedPlan(defineScopedPlan(declaration))
  assert.equal(description.rankBound, 1)
  assert.equal(description.liveness.eligible, false)
  const [{ code, path }] = description.liveness.diagnostics
  assert.equal(code, 'rank-cycle')
  assert.deepEqual(path, ['components', 'shadow', 'requires', 0, 'key'])
  assert.ok(Object.isFrozen(path))
})
