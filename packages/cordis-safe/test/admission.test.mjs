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

test('tracked failure reports eligibility of a bounded root plan and nonproviding startup children', () => {
  const rootPlan = definePlan({ components: { root: component({ program: [{ op: 'fail' }] }) } })
  assert.deepEqual(describePlan(rootPlan).trackedFailure, {
    eligible: true,
    rootOnly: true,
    noOptionalPrograms: true,
    noProvidingChildren: true,
    noReactions: true,
    rootOrchestrationRequired: true,
    blockers: [],
  })

  const spawned = definePlan({
    components: {
      root: component({ program: [{ op: 'spawn', component: 'child' }] }),
      child: component({ program: [{ op: 'fail' }] }),
    },
  })
  const metadata = describePlan(spawned)
  assert.equal(metadata.trackedFailure.eligible, true)
  assert.equal(metadata.trackedFailure.rootOnly, false)
  assert.equal(metadata.trackedFailure.rootOrchestrationRequired, true)
  assert.equal(metadata.rankBound, 1)
})

test('tracked failure blockers leave ordinary admission available and retain exact field paths', () => {
  const declaration = {
    components: {
      root: component({
        program: [{ op: 'spawn', component: 'child' }],
        reactions: { unrelated: 'observer' },
      }),
      child: component({ provides: ['child'], program: [{ op: 'provide', key: 'child' }] }),
      observer: component({
        optional: ['child'],
        variants: [{ when: ['child'], program: [{ op: 'fail' }] }],
      }),
    },
  }
  assert.deepEqual(checkPlan(declaration), [])
  const facts = describePlan(definePlan(declaration)).trackedFailure
  assert.equal(facts.eligible, false)
  assert.equal(facts.rootOnly, false)
  assert.equal(facts.noProvidingChildren, false)
  assert.equal(facts.noOptionalPrograms, false)
  assert.equal(facts.noReactions, false)
  assert.deepEqual(facts.blockers, [
    { kind: 'declared-reaction', component: 'root', path: ['components', 'root', 'reactions'] },
    { kind: 'providing-child', component: 'child', path: ['components', 'child', 'provides'] },
    { kind: 'optional-program', component: 'observer', path: ['components', 'observer', 'optional'] },
    { kind: 'optional-program', component: 'observer', path: ['components', 'observer', 'variants'] },
  ])
  assert.throws(() => facts.blockers.pop(), TypeError)
  assert.throws(() => facts.blockers[0].path.push('forged'), TypeError)
})

test('an empty-mask variant is evidence of optional-program syntax even without optional keys', () => {
  const plan = definePlan({
    components: { root: component({ variants: [{ when: [], program: [] }] }) },
  })
  const facts = describePlan(plan).trackedFailure
  assert.equal(facts.noOptionalPrograms, false)
  assert.deepEqual(facts.blockers[0].path, ['components', 'root', 'variants'])
})

test('prepared reads unfold to immutable contributions before a runtime sees the plan', () => {
  const answer = { locale: ['en', 'zh'] }
  const declaration = {
    components: {
      catalog: component({ provides: ['catalog'], program: [{ op: 'provide', key: 'catalog' }] }),
      reader: component({
        requires: ['catalog'],
        world: { config: { kind: 'value', value: answer } },
        program: [
          { op: 'read', request: 'config', as: 'first' },
          { op: 'put-read', key: 'catalog', slot: 'one', from: 'first', priority: 2 },
          { op: 'read', request: 'config', as: 'again' },
          { op: 'put-read', key: 'catalog', slot: 'two', from: 'again' },
        ],
      }),
      secondWorld: component({
        requires: ['catalog'],
        world: { config: { kind: 'value', value: null } },
        program: [
          { op: 'read', request: 'config', as: 'first' },
          { op: 'put-read', key: 'catalog', slot: 'three', from: 'first' },
        ],
      }),
    },
  }
  assert.deepEqual(checkPlan(declaration), [])
  const plan = definePlan(declaration)
  answer.locale.push('other')
  declaration.components.reader.world.config = { kind: 'refused' }
  const lowered = componentsOf(plan)
  assert.deepEqual(JSON.parse(JSON.stringify(lowered.reader.program)), [
    { op: 'put', key: 'catalog', slot: 'one', value: { locale: ['en', 'zh'] }, priority: 2 },
    { op: 'put', key: 'catalog', slot: 'two', value: { locale: ['en', 'zh'] }, priority: 0 },
  ])
  assert.deepEqual(lowered.secondWorld.program, [
    { op: 'put', key: 'catalog', slot: 'three', value: null, priority: 0 },
  ])
  assert.equal(describePlan(plan).programBound, 2)
  const reads = describePlan(plan).preparedReads
  assert.deepEqual(reads[1], {
    component: 'reader',
    request: 'config',
    binding: 'again',
    outcome: 'value',
    path: ['components', 'reader', 'program', 2],
  })
  assert.equal(reads.length, 3)
  assert.throws(() => reads[1].path.push('forged'), TypeError)
})

test('explicit refusal unfolds to failure while obligations still check the successful continuation', () => {
  const reader = component({
    provides: ['catalog'],
    world: { config: { kind: 'refused' } },
    program: [
      { op: 'read', request: 'config', as: 'data' },
      { op: 'provide', key: 'catalog' },
      { op: 'put-read', key: 'catalog', slot: 'data', from: 'data' },
    ],
  })
  const plan = definePlan({ components: { reader } })
  assert.deepEqual(componentsOf(plan).reader.program, [{ op: 'fail' }])
  assert.equal(describePlan(plan).programBound, 2)
  assert.equal(describePlan(plan).preparedReads[0].outcome, 'refused')

  const invalid = component({ ...reader, program: [reader.program[0]] })
  assert.ok(checkPlan({ components: { invalid } }).some((issue) => issue.code === 'total-provision'))
})

test('rank obligations see a spawn after a refused read at its original declaration position', () => {
  const first = component({
    world: { config: { kind: 'refused' } },
    program: [
      { op: 'read', request: 'config', as: 'unused' },
      { op: 'spawn', component: 'second' },
    ],
  })
  const missing = checkPlan({ components: { first } })
  assert.deepEqual(missing.find((issue) => issue.code === 'unknown-component').path, [
    'components',
    'first',
    'program',
    1,
    'component',
  ])
  const second = component({ program: [{ op: 'spawn', component: 'first' }] })
  assert.ok(checkPlan({ components: { first, second } }).some((issue) => issue.code === 'rank-cycle'))
})

test('world responses and each program’s bindings are checked separately', () => {
  const reader = component({
    requires: ['catalog'],
    world: { config: { kind: 'value', value: true } },
    program: [
      { op: 'read', request: 'config', as: 'data' },
      { op: 'read', request: 'misspelled', as: 'data' },
    ],
    variants: [
      {
        when: [],
        program: [{ op: 'put-read', key: 'catalog', slot: 'data', from: 'data' }],
      },
    ],
  })
  assert.deepEqual(
    checkPlan({ components: { reader } }).map(({ code, path }) => ({ code, path })),
    [
      { code: 'unknown-read-request', path: ['components', 'reader', 'program', 1, 'request'] },
      { code: 'duplicate-read-binding', path: ['components', 'reader', 'program', 1, 'as'] },
      {
        code: 'unknown-read-binding',
        path: ['components', 'reader', 'variants', 0, 'program', 0, 'from'],
      },
    ],
  )
  reader.program.pop()
  reader.variants[0].program.unshift({ op: 'read', request: 'config', as: 'data' })
  const lowered = componentsOf(definePlan({ components: { reader } }))
  assert.deepEqual(lowered.reader.variants[0].program, [
    { op: 'put', key: 'catalog', slot: 'data', value: true, priority: 0 },
  ])
})

test('finite prepared world data cannot execute getters or callbacks', () => {
  const answer = { kind: 'value' }
  Object.defineProperty(answer, 'value', {
    enumerable: true,
    get() {
      assert.fail('Admission executed an external world getter')
    },
  })
  const reader = component({
    world: {
      getter: answer,
      callback: { kind: 'value', value: () => {} },
      malformed: { kind: 'missing' },
    },
  })
  const diagnostics = checkPlan({ components: { reader } })
  assert.ok(diagnostics.some((issue) => issue.code === 'shape' && issue.path[3] === 'getter'))
  assert.ok(diagnostics.some((issue) => issue.code === 'json-value' && issue.path[3] === 'callback'))
  assert.ok(
    diagnostics.some((issue) => issue.code === 'prepared-read-answer' && issue.path[3] === 'malformed'),
  )
})

test('acquire stays in the lowered program and blocks tracked failure with its source path', () => {
  const resource = component({
    provides: ['routes'],
    world: { config: { kind: 'value', value: true } },
    program: [
      { op: 'read', request: 'config', as: 'prepared' },
      { op: 'provide', key: 'routes' },
      { op: 'acquire', key: 'routes', slot: 'index', driver: 'http-route', value: '/index' },
    ],
  })
  assert.deepEqual(checkPlan({ components: { resource } }), [])
  const plan = definePlan({ components: { resource } })
  assert.deepEqual(componentsOf(plan).resource.program[1], {
    op: 'acquire',
    key: 'routes',
    slot: 'index',
    driver: 'http-route',
    value: '/index',
    priority: 0,
  })
  assert.equal(describePlan(plan).trackedFailure.eligible, false)
  assert.deepEqual(describePlan(plan).trackedFailure.blockers, [
    {
      kind: 'host-acquisition',
      component: 'resource',
      path: ['components', 'resource', 'program', 2],
    },
  ])
  resource.program[2].driver = ''
  const diagnostics = checkPlan({ components: { resource } })
  assert.deepEqual(diagnostics[0].path, ['components', 'resource', 'program', 2, 'driver'])
  assert.equal(diagnostics[0].code, 'name')
})
