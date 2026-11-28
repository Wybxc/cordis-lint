import assert from 'node:assert/strict'
import { encodeScopedPlan } from './scoped-comparison.mjs'
import { runScopedTrace } from './scoped-reference.mjs'

function referenceObservation(state, symbols) {
  const [, winner, tied] = state.exports[0]
  if (tied) return { kind: 'conflict' }
  if (!winner) return { kind: 'absent' }
  const binding = state.bindings.find(([[scope]]) => JSON.stringify(scope) === JSON.stringify(winner))
  assert.ok(binding?.[3])
  const slot = symbols.slots.values.indexOf('/ready')
  const observed = binding[5].find(([position]) => position === slot)
  if (!observed || observed[1] === 0) return { kind: 'absent' }
  if (observed[1] === 2) return { kind: 'conflict' }
  return { kind: 'value', value: symbols.values.values[observed[2]] }
}

/** Compare quiescent boundaries of actual callbacks and a scoped reference trace.
 * Each test closure returns a different constant, so the reference uses distinct
 * immutable values to represent the two observed alternatives. */
export async function verifyDirectEffects(api, run) {
  const routes = api.defineRegistryService('routes')
  const host = api.defineComponent({ name: 'host', exports: [routes] }, (ctx) => ctx.provide(routes))
  const plugin = api.defineComponent({ name: 'plugin', requires: [routes] }, (ctx, config) => {
    for (const key of config.paths) ctx.use(routes).register(key, async () => config.message)
  })
  const component = (message) => ({
    requires: [{ kind: 'global', key: 'routes' }],
    private: [],
    exports: {},
    program: [{ op: 'put', key: 'routes', slot: '/ready', value: message }],
  })
  const table = encodeScopedPlan(
    {
      components: {
        host: {
          requires: [],
          private: [],
          exports: { routes: 0 },
          program: [{ op: 'provide', key: 'routes' }],
        },
        first: component('alpha'),
        second: component('beta'),
      },
    },
    ['routes'],
  )
  const runtime = api.createLifecycleRuntime({ roots: [host, plugin] })
  let provider, contender
  const stages = [
    {
      actions: ['install 0 10', 'begin 0', 'step 0', 'step 0'],
      run: () => {
        provider = runtime.install(host, undefined, { instance: 10 })
      },
    },
    {
      actions: ['install 1 20', 'begin 2', 'step 2', 'step 2'],
      run: () => runtime.install(plugin, { paths: ['/ready'], message: 'alpha' }, { instance: 20 }),
    },
    {
      actions: ['install 2 30', 'begin 4', 'step 4', 'step 4'],
      run: () => {
        contender = runtime.install(plugin, { paths: ['/ready'], message: 'beta' }, { instance: 30 })
      },
    },
    {
      actions: ['dispose 4', 'leave 4', 'undo 4', 'unloaded 4', 'remove 4'],
      run: () => runtime.dispose(contender),
    },
    {
      actions: [
        'dispose 0',
        'leave 0',
        'leave 2',
        'undo 2',
        'unloaded 2',
        'undo 0',
        'unloaded 0',
        'remove 0',
      ],
      run: () => runtime.dispose(provider),
    },
  ]
  const trace = runScopedTrace(
    run,
    table.declarations,
    stages.flatMap(({ actions }) => actions),
  )
  let stateIndex = 0
  for (const stage of stages) {
    await stage.run()
    await runtime.settle()
    stateIndex += stage.actions.length
    const state = trace[stateIndex]
    assert.deepEqual(state.enabled, [])
    assert.deepEqual(
      await runtime.dispatch(routes, '/ready', undefined),
      referenceObservation(state, table),
    )
    const observed = runtime.inspect().instances.map(({ scope, phase }) => [scope[0][1], phase])
    const expected = state.fibers.map(([, , , life, , , [[, instance]]]) => [
      instance,
      life === 3 ? 'active' : 'waiting',
    ])
    assert.deepEqual(observed, expected)
  }
  console.log(`Rocq direct effects: ${stages.length} matching settled observations.`)
}
