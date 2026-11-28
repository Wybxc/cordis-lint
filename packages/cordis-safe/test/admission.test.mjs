import assert from 'node:assert/strict'
import { test } from 'node:test'
import { checkPlan, componentsOf, definePlan, describePlan, PlanRejected } from '../lib/index.js'

const component = (overrides = {}) => ({ requires: [], provides: [], program: [], ...overrides })

test('admission reports violations at the declaration that caused them', () => {
  const bad = {
    components: {
      A: component({ requires: ['b'], provides: ['a'], program: [{ op: 'provide', key: 'a' }] }),
      B: component({ requires: ['a'], provides: ['b'], program: [{ op: 'provide', key: 'b' }] }),
      Broken: component({
        provides: ['missing'],
        program: [
          { op: 'put', key: 'missing', slot: 'item', value: true },
          { op: 'spawn', component: 'Typo' },
        ],
      }),
    },
  }
  const diagnostics = checkPlan(bad)
  assert.deepEqual(diagnostics.map((issue) => issue.code).sort(), [
    'rank-cycle',
    'total-provision',
    'undeclared-access',
    'unknown-component',
  ])
  assert.deepEqual(diagnostics.find((issue) => issue.code === 'undeclared-access').path, [
    'components',
    'Broken',
    'program',
    0,
    'key',
  ])
  assert.throws(
    () => definePlan(bad),
    (error) =>
      error instanceof PlanRejected &&
      JSON.stringify(error.diagnostics) === JSON.stringify(diagnostics),
  )
})

test('admission takes a detached immutable copy; opaque plans cannot be fabricated', () => {
  const value = JSON.parse('{"options":{"__proto__":"payload","nested":[1,2]}}')
  const declaration = {
    components: {
      Provider: component({
        provides: ['config'],
        program: [{ op: 'provide', key: 'config', initial: { slot: value } }],
      }),
    },
  }
  const plan = definePlan(declaration)
  value.options.nested.push(3)
  declaration.components.Provider.program.length = 0

  assert.throws(() => componentsOf({}), TypeError)
  const observed = componentsOf(plan).Provider.program[0].initial.slot
  assert.deepEqual(JSON.parse(JSON.stringify(observed)), {
    options: JSON.parse('{"__proto__":"payload","nested":[1,2]}'),
  })
  assert.throws(() => observed.options.nested.push(4), TypeError)
})

test('malformed arrays, cycles and getters are rejected as declaration data', () => {
  const cycle = {}
  cycle.self = cycle
  const cyclic = component({ program: [{ op: 'put', key: 'x', slot: 'slot', value: cycle }] })
  const sparse = component({ program: new Array(1) })
  const getter = component()
  Object.defineProperty(getter, 'program', {
    enumerable: true,
    get() {
      assert.fail('The admission checker executed a declaration getter')
    },
  })

  const diagnostics = checkPlan({ components: { cyclic, sparse, getter } })
  assert(diagnostics.some((issue) => issue.code === 'json-cycle'))
  assert(diagnostics.some((issue) => issue.code === 'shape' && issue.path[1] === 'sparse'))
  assert(diagnostics.some((issue) => issue.code === 'shape' && issue.path[1] === 'getter'))
})

test('computed bounds and extension preconditions describe the whole plan', () => {
  const plan = definePlan({
    components: {
      root: component({ reactions: { event: { cases: { child: 'child' } } } }),
      provider: component({ provides: ['a'], program: [{ op: 'provide', key: 'a' }] }),
      child: component({
        optional: ['a'],
        variants: [
          {
            when: ['a'],
            program: [{ op: 'put', key: 'a', slot: 'effect', value: 1 }, { op: 'fail' }],
          },
        ],
      }),
    },
  })
  const evidence = describePlan(plan)
  assert.equal(evidence.programBound, 1)
  assert.equal(evidence.rankBound, 1)
  assert.deepEqual(
    evidence.ranks.find((item) => item.component === 'child'),
    { component: 'child', rank: 1 },
  )
  assert.equal(evidence.noOptionalChildren, false)
  assert.equal(evidence.noProvidingChildren, true)
  assert.throws(() => evidence.ranks.push({ component: 'new', rank: 0 }), TypeError)
})

test('runtime admission does not invoke proxy traps', () => {
  const trap = () => assert.fail('The admission checker executed a proxy trap')
  const proxy = new Proxy({}, { getPrototypeOf: trap, ownKeys: trap, get: trap })
  assert.equal(checkPlan(proxy)[0].code, 'shape')
  assert.equal(
    checkPlan({
      components: {
        x: component({
          requires: ['service'],
          program: [{ op: 'put', key: 'service', slot: 'item', value: proxy }],
        }),
      },
    })[0].code,
    'json-value',
  )
})
