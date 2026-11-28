import assert from 'node:assert/strict'
import { recordScenario, replay } from './runtime.mjs'

const provide = (revision) => ({
  requires: [],
  provides: ['routes'],
  program: [{ op: 'provide', key: 'routes', initial: { revision } }],
})

const put = (slot, value) => ({ op: 'put', key: 'routes', slot, value })

const plan = {
  components: {
    first: provide('retiring'),
    replacement: provide('current'),
    healthy: {
      requires: ['routes'],
      provides: [],
      program: [put('public', 'open')],
    },
    broken: {
      requires: ['routes'],
      provides: [],
      program: [put('partial', true), { op: 'spawn', component: 'transient' }, { op: 'fail' }],
    },
    transient: {
      requires: ['routes'],
      provides: [],
      program: [put('child', true)],
    },
  },
}

function findFiber(runtime, component) {
  const result = runtime.inspect().fibers.find((fiber) => fiber.component === component)
  assert.ok(result, `expected a ${component} fiber`)
  return result
}

function finalObservation(runtime, failure, activeProvider) {
  assert.deepEqual(runtime.enabled(), [])
  const failing = findFiber(runtime, 'broken')
  const visibleProvider = runtime.inspect().bindings.find(({ key }) => key === 'routes')
  assert.equal(failing.id, failure)
  assert.equal(failing.failure, 'user')
  assert.ok(visibleProvider)
  assert.equal(visibleProvider.owner, activeProvider)
  assert.deepEqual(failing.failureView, [{ key: 'routes', provision: visibleProvider.provision }])
  assert.deepEqual(runtime.read('routes', 'revision'), { kind: 'value', value: 'current' })
  assert.deepEqual(runtime.read('routes', 'public'), { kind: 'value', value: 'open' })
  assert.deepEqual(runtime.read('routes', 'partial'), { kind: 'absent' })
  assert.deepEqual(runtime.read('routes', 'child'), { kind: 'absent' })

  // The theorem compares canonical names, active and failed bits, and observations.
  // These fixtures have unique surviving component names and no surviving children.
  const state = runtime.snapshot()
  const names = new Map(state.fibers.map(({ id, component }) => [id, component]))
  return {
    fibers: state.fibers
      .map(({ component, status, failure }) => [component, status === 'active', failure !== undefined])
      .sort(),
    services: state.services.map(({ key, owner, slots }) => ({ key, owner: names.get(owner), slots })),
  }
}

export function verifyFailureConfluence(api, run) {
  let endpoint
  const checkEndpoint = (runtime, failure, provider) => {
    const observed = finalObservation(runtime, failure, provider)
    if (endpoint === undefined) endpoint = observed
    else assert.deepEqual(observed, endpoint)
  }

  const scenarios = [true, false].flatMap((early) =>
    [0, 7, 19].map((seed) => ({
      name: `view-scoped failure with replacement, ${early ? 'early' : 'late'} failure, schedule ${seed}`,
      plan,
      model: 'view-scoped-failures',
      profile: 'confluent-failures',
      script: ({ install, dispose, advance, settle, runtime }) => {
        const first = install('first')
        install('healthy')
        const broken = install('broken')
        advance('begin', first)
        advance('step', first)
        advance('step', first)

        if (early) {
          advance('begin', broken)
          advance('step', broken) // Put before failure.
          advance('step', broken) // Spawn before failure.
          const transient = findFiber(runtime, 'transient').id
          advance('begin', transient)
          advance('step', transient)
          advance('step', transient)
          assert.deepEqual(runtime.read('routes', 'child'), { kind: 'value', value: true })
          advance('step', broken) // Explicit failure unwinds both contributions.
          settle(seed)
          assert.equal(findFiber(runtime, 'broken').failure, 'user')
        } else {
          assert.equal(findFiber(runtime, 'broken').status, 'inactive')
          assert.equal(findFiber(runtime, 'broken').failure, undefined)
        }

        dispose(first)
        settle(seed)
        assert.equal(findFiber(runtime, 'broken').failure, undefined)
        const replacement = install('replacement')
        settle(seed)
        checkEndpoint(runtime, broken, replacement)
      },
    })),
  )
  scenarios.push({
    name: 'view-scoped failures agree with static assembly of the surviving roots',
    plan,
    model: 'view-scoped-failures',
    profile: 'confluent-failures',
    script: ({ install, settle, runtime }) => {
      install('healthy')
      const broken = install('broken')
      const replacement = install('replacement')
      settle()
      checkEndpoint(runtime, broken, replacement)
    },
  })

  const states = scenarios
    .map((scenario) => recordScenario(api, scenario))
    .reduce((count, trace) => count + replay(run, trace), 0)
  console.log(
    `Rocq failure-confluence scenarios: ${states} matching states across ${scenarios.length} traces.`,
  )
}
