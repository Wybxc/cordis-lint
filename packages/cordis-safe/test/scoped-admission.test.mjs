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
    controlConfluence: {
      eligible: false,
      startupSpawnBlockers: [
        {
          component: 'parent',
          target: 'consumer',
          path: ['components', 'parent', 'program', 1, 'component'],
        },
      ],
    },
    spawnConfluence: {
      declarationEligible: false,
      globalChildBlockers: [
        {
          component: 'parent',
          target: 'consumer',
          path: ['components', 'parent', 'program', 1, 'component'],
          dependencies: ['catalog'],
        },
      ],
    },
  })
  assert.ok(Object.isFrozen(description.controlConfluence.startupSpawnBlockers))
  const [blocker] = description.controlConfluence.startupSpawnBlockers
  assert.ok(Object.isFrozen(blocker) && Object.isFrozen(blocker.path))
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
      base: component({
        private: ['scope'],
        program: [provide('scope')],
        reactions: { opened: 'shadow' },
      }),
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
  assert.deepEqual(description.controlConfluence, { eligible: false, startupSpawnBlockers: [] })
  assert.deepEqual(description.spawnConfluence, { declarationEligible: false, globalChildBlockers: [] })
  const [{ code, path }] = description.liveness.diagnostics
  assert.equal(code, 'rank-cycle')
  assert.deepEqual(path, ['components', 'shadow', 'requires', 0, 'key'])
  assert.ok(Object.isFrozen(path))
})

test('static reactions contribute to scoped rank without blocking lifecycle-only confluence', () => {
  const declaration = {
    roots: ['base'],
    components: {
      base: component({ reactions: { opened: 'worker' } }),
      worker: component(),
    },
  }
  assert.deepEqual(checkScopedPlan(declaration), [])
  const { liveness, controlConfluence } = describeScopedPlan(defineScopedPlan(declaration))
  assert.equal(liveness.eligible, true)
  assert.equal(liveness.rankBound, 1)
  assert.deepEqual(controlConfluence, { eligible: true, startupSpawnBlockers: [] })
})

test('scoped spawn confluence reports startup and static reaction sites for global child dependencies', () => {
  const declaration = {
    roots: ['base', 'rootConsumer'],
    components: {
      base: component({
        private: ['scope'],
        program: [provide('scope'), spawn('child')],
        reactions: { opened: 'child', private: 'localChild' },
      }),
      child: component({ requires: [local('scope'), global('catalog'), global('tools')] }),
      localChild: component({ requires: [local('scope')] }),
      rootConsumer: component({ requires: [global('tools')] }),
    },
  }
  assert.deepEqual(checkScopedPlan(declaration), [])
  const { spawnConfluence } = describeScopedPlan(defineScopedPlan(declaration))
  assert.deepEqual(spawnConfluence, {
    declarationEligible: false,
    globalChildBlockers: [
      {
        component: 'base',
        target: 'child',
        path: ['components', 'base', 'program', 1, 'component'],
        dependencies: ['catalog', 'tools'],
      },
      {
        component: 'base',
        target: 'child',
        path: ['components', 'base', 'reactions', 'opened'],
        dependencies: ['catalog', 'tools'],
      },
    ],
  })
  assert.ok(Object.isFrozen(spawnConfluence) && Object.isFrozen(spawnConfluence.globalChildBlockers))
  for (const blocker of spawnConfluence.globalChildBlockers) {
    assert.ok(
      Object.isFrozen(blocker) &&
        Object.isFrozen(blocker.path) &&
        Object.isFrozen(blocker.dependencies),
    )
  }
})

test('scoped spawn confluence admits startup and reaction children with local dependencies', () => {
  const declaration = {
    roots: ['base', 'rootConsumer'],
    components: {
      base: component({
        private: ['scope'],
        program: [provide('scope'), spawn('child')],
        reactions: { opened: 'child' },
      }),
      child: component({ requires: [local('scope')] }),
      rootConsumer: component({ requires: [global('tools')] }),
    },
  }
  const description = describeScopedPlan(defineScopedPlan(declaration))
  assert.equal(description.controlConfluence.eligible, false)
  assert.deepEqual(description.spawnConfluence, { declarationEligible: true, globalChildBlockers: [] })
})
