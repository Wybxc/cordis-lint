import assert from 'node:assert/strict'
import { fileURLToPath } from 'node:url'
import { compareScopedRuntime, encodeScopedPlan } from './scoped-comparison.mjs'

/** Run a finite schedule directly on the extracted Scoped.kstep executable. */
export function runScopedTrace(run, declarations, actions) {
  const commands = [
    ...declarations,
    'new',
    ...actions.map((action) => `apply ${Array.isArray(action) ? action[0] : action}`),
  ]
  const trace = run(commands.join('\n') + '\n')
    .trimEnd()
    .split('\n')
    .map(JSON.parse)
  assert.equal(trace.length, actions.length + 1)
  assert.equal(trace[0].accepted, true)
  actions.forEach((action, index) => {
    const [label, accepted] = Array.isArray(action) ? action : [action, true]
    assert.equal(trace[index + 1].accepted, accepted, label)
  })
  return trace
}

const root = (id) => [[0, id]]
const spawn = (index, parent) => [[1, index], ...parent]
const reaction = (index, tick, parent) => [[2, index, tick], ...parent]
const binding = (state, scope) =>
  state.bindings.find(([[s]]) => JSON.stringify(s) === JSON.stringify(scope))
const fiber = (state, id) => state.fibers.find(([n]) => n === id)
const exportState = (state) => state.exports[0]
const activate = (id) => [`begin ${id}`, `step ${id}`, `step ${id}`]

function runFixture(api, run, plan, observable, actions) {
  const ids = encodeScopedPlan(plan, observable)
  const trace = runScopedTrace(run, ids.declarations, actions)
  compareScopedRuntime(api, plan, observable, ids, actions, trace)
  return { trace, ids }
}

const provide = (key, initial) => ({ op: 'provide', key, initial })
const put = (key, slot, value) => ({ op: 'put', key, slot, value })

function isolatedPrivateScopes(api, run) {
  const installed = [
    'install 0',
    'install 0',
    'begin 0',
    'step 0',
    'step 0',
    ['begin 3', false],
    'step 0',
    'begin 1',
    'step 1',
    'step 1',
    'step 1',
    ...activate(3),
    ...activate(5),
  ]
  const teardown = [
    'dispose 0',
    'leave 0',
    ['retire-child 0', false],
    'leave 3',
    'undo 3',
    'unloaded 3',
    'retire-child 0',
    'remove 3',
    'undo 0',
    'undo 0',
    'unloaded 0',
    'remove 0',
  ]
  const { trace, ids } = runFixture(
    api,
    run,
    {
      roots: ['plugin'],
      components: {
        plugin: {
          requires: [],
          private: ['state'],
          exports: {},
          program: [provide('state', { initial: 40 }), { op: 'spawn', component: 'child' }],
        },
        child: {
          requires: [{ kind: 'local', key: 'state' }],
          private: [],
          exports: {},
          program: [put('state', 'contribution', 41)],
        },
      },
    },
    ['state'],
    [...installed, ...teardown],
  )
  const live = trace[installed.length]
  for (const [parent, child] of [
    [0, 3],
    [1, 5],
  ]) {
    const service = binding(live, root(parent))
    assert.equal(service[1], parent)
    assert.equal(service[3], true)
    assert.ok(
      service[5].some(
        ([slot, kind, value]) => slot === 1 && kind === 1 && ids.values.values[value] === 41,
      ),
    )
    assert.deepEqual(fiber(live, child)[6], spawn(0, root(parent)))
    assert.deepEqual(fiber(live, child)[7], [[[root(parent), 0], service[2]]])
  }
  assert.deepEqual(exportState(live), [0, null, false, []])
  const end = trace.at(-1)
  assert.equal(binding(end, root(0)), undefined)
  assert.ok(binding(end, root(1)))
  assert.deepEqual(
    end.fibers.map(([id]) => id),
    [1, 5],
  )
  assert.deepEqual(end.enabled, [])
  return trace.length
}

function globalSelection(api, run) {
  const tie = [
    'install 0',
    'install 3',
    ...activate(0),
    'begin 1',
    'step 1',
    'install 1',
    ...activate(4),
  ]
  const continueWithTie = [['step 1', false], 'divert 1', 'undo 1', 'unloaded 1', ['begin 1', false]]
  const winner = ['install 2', ...activate(6), ...activate(1)]
  const removeWinner = [
    'dispose 6',
    'leave 6',
    ['undo 6', false],
    'leave 1',
    'undo 1',
    'unloaded 1',
    'undo 6',
    'unloaded 6',
    'remove 6',
    ['begin 1', false],
  ]
  const fallback = ['dispose 4', 'leave 4', 'undo 4', 'unloaded 4', 'remove 4', ...activate(1)]
  const exporter = (priority, value) => ({
    requires: [],
    private: [],
    exports: { catalog: priority },
    program: [provide('catalog', { initial: value })],
  })
  const { trace, ids } = runFixture(
    api,
    run,
    {
      roots: ['low', 'tie', 'high', 'consumer'],
      components: {
        low: exporter(1, 20),
        tie: exporter(1, 21),
        high: exporter(2, 22),
        consumer: {
          requires: [{ kind: 'global', key: 'catalog' }],
          private: [],
          exports: {},
          program: [put('catalog', 'contribution', 23)],
        },
      },
    },
    ['catalog'],
    [...tie, ...continueWithTie, ...winner, ...removeWinner, ...fallback],
  )
  assert.deepEqual(exportState(trace[tie.length]), [
    0,
    null,
    true,
    [
      [root(0), 1],
      [root(4), 1],
    ],
  ])
  assert.equal(fiber(trace[tie.length + continueWithTie.length], 1)[3], 0)
  const winnerIndex = tie.length + continueWithTie.length + winner.length
  const high = trace[winnerIndex]
  const chosen = binding(high, root(6))
  assert.deepEqual(exportState(high), [
    0,
    root(6),
    false,
    [
      [root(0), 1],
      [root(4), 1],
      [root(6), 2],
    ],
  ])
  assert.deepEqual(fiber(high, 1)[7], [[[root(6), 0], chosen[2]]])
  assert.ok(
    chosen[5].some(
      ([slot, kind, value]) => slot === 1 && kind === 1 && ids.values.values[value] === 23,
    ),
  )
  assert.ok(binding(high, root(0))[5].every(([slot]) => slot !== 1))
  assert.deepEqual(high.enabled, [])
  assert.equal(exportState(trace[winnerIndex + removeWinner.length])[2], true)

  const end = trace.at(-1)
  const surviving = binding(end, root(0))
  assert.deepEqual(exportState(end), [0, root(0), false, [[root(0), 1]]])
  assert.deepEqual(fiber(end, 1)[7], [[[root(0), 0], surviving[2]]])
  assert.deepEqual(end.enabled, [])
  return trace.length
}

function concurrentProvidingReactions(api, run) {
  const installed = [
    'install 0',
    'begin 0',
    'step 0',
    'react 0 0',
    'react 0 0',
    ...activate(1),
    ...activate(2),
  ]
  const firstCleanup = ['dispose 1', 'leave 1', 'undo 1', 'unloaded 1', 'remove 1']
  const parentCleanup = [
    'dispose 0',
    'leave 0',
    'retire-child 0',
    'leave 2',
    'undo 2',
    'unloaded 2',
    'remove 2',
    'undo 0',
    'undo 0',
    'unloaded 0',
    'remove 0',
  ]
  const { trace } = runFixture(
    api,
    run,
    {
      roots: ['parent'],
      components: {
        parent: {
          requires: [],
          private: [],
          exports: {},
          program: [],
          reactions: { start: 'handler' },
        },
        handler: {
          requires: [],
          private: ['state'],
          exports: {},
          program: [provide('state', {})],
        },
      },
    },
    ['state'],
    [...installed, ...firstCleanup, ...parentCleanup],
  )
  const live = trace[installed.length]
  const first = reaction(0, 1, root(0))
  const second = reaction(0, 2, root(0))
  for (const [id, scope] of [
    [1, first],
    [2, second],
  ]) {
    assert.deepEqual(fiber(live, id)[6], scope)
    assert.equal(binding(live, scope)[1], id)
    assert.equal(binding(live, scope)[3], true)
  }
  assert.deepEqual(exportState(live), [0, null, false, []])
  assert.deepEqual(live.enabled, [])

  const afterFirstCleanup = trace[installed.length + firstCleanup.length]
  assert.equal(binding(afterFirstCleanup, first), undefined)
  assert.equal(fiber(afterFirstCleanup, 1), undefined)
  assert.equal(binding(afterFirstCleanup, second)[1], 2)

  const end = trace.at(-1)
  assert.deepEqual(end.bindings, [])
  assert.deepEqual(end.fibers, [])
  assert.deepEqual(end.enabled, [])
  return trace.length
}

function certifiedControlConfluence(api, run) {
  const provider = (priority, name) => ({
    requires: [],
    private: [],
    exports: { catalog: priority },
    program: [provide('catalog', { name })],
  })
  const plan = {
    roots: ['fallback', 'primary', 'consumer', 'privatePeer'],
    components: {
      fallback: provider(1, 'fallback'),
      primary: provider(2, 'primary'),
      consumer: {
        requires: [{ kind: 'global', key: 'catalog' }],
        private: [],
        exports: {},
        program: [put('catalog', 'consumer', true)],
      },
      privatePeer: {
        requires: [],
        private: ['catalog'],
        exports: {},
        program: [provide('catalog', { name: 'separate' })],
      },
    },
  }
  const observed = ['catalog']
  const { declarations } = encodeScopedPlan(plan, observed)
  const certificate = (command) => JSON.parse(run([...declarations, command, ''].join('\n')))
  assert.deepEqual(certificate('certify 1 1 0,0,1,0'), {
    liveness: true,
    noStartupSpawn: true,
    noGlobalChild: true,
  })
  // A private provider still has an edge to a same-name global consumer.
  assert.deepEqual(certificate('certify 1 1 0,0,1,1'), {
    liveness: false,
    noStartupSpawn: true,
    noGlobalChild: true,
  })
  assert.deepEqual(certificate('certify 0 1 0,0,1,0'), {
    liveness: false,
    noStartupSpawn: true,
    noGlobalChild: true,
  })

  const start = ['install 0', 'install 1', 'install 2', 'install 3']
  const early = runFixture(api, run, plan, observed, [
    ...start,
    ...activate(0),
    ...activate(2),
    ...activate(1),
    'leave 2',
    'undo 2',
    'unloaded 2',
    ...activate(2),
    ...activate(3),
  ]).trace
  const late = runFixture(api, run, plan, observed, [
    ...start,
    ...activate(1),
    ...activate(3),
    ...activate(0),
    ...activate(2),
  ]).trace

  const control = (state) => ({
    // Provision IDs can vary according to scheduling. Compare the selected physical keys.
    fibers: state.fibers.map(([id, component, parent, life, disposed, error, scope, view]) => ({
      id,
      component,
      parent,
      life,
      disposed,
      error,
      scope,
      view: view.map(([key]) => key),
    })),
    bindings: state.bindings.map(([key, owner]) => [key, owner]),
    exports: state.exports,
  })
  const left = early.at(-1)
  const right = late.at(-1)
  assert.deepEqual(left.enabled, [])
  assert.deepEqual(right.enabled, [])
  assert.ok(left.fibers.every((entry) => entry[5] === 0))
  assert.ok(right.fibers.every((entry) => entry[5] === 0))
  assert.deepEqual(control(left), control(right))
  assert.deepEqual(exportState(left).slice(0, 3), [0, root(1), false])
  return early.length + late.length
}

export function verifyScopedReference(api, run) {
  const scenarios = [isolatedPrivateScopes, globalSelection, concurrentProvidingReactions]
  const count = scenarios.reduce((sum, scenario) => sum + scenario(api, run), 0)
  const confluenceStates = certifiedControlConfluence(api, run)
  console.log(
    `Rocq scoped-key differential: ${count} matching states across ${scenarios.length} traces.`,
  )
  console.log(
    'Rocq scoped certificate and control confluence: ' +
      confluenceStates +
      ' matching states across 2 traces.',
  )
  return count + confluenceStates
}

export function verifyScopedCompiledEffects(api, compileProject, run) {
  const example = (name) => fileURLToPath(new URL('../../examples/basic/' + name, import.meta.url))
  const result = compileProject(example('tsconfig.certified-scoped.json'), {
    entry: example('certified-scoped.ts'),
    exportName: 'sitePlan',
    config: example('settings.production.json'),
  })
  assert.equal(result.verdict, 'admitted', JSON.stringify(result.diagnostics))
  assert.equal(result.mode, 'scoped')
  const plan = result.plan
  const names = ['routes', 'memo']
  const ids = encodeScopedPlan(plan, names)
  const { liveness, programBound, spawnConfluence } = api.describeScopedPlan(api.defineScopedPlan(plan))
  assert.equal(liveness.eligible, true)
  assert.equal(spawnConfluence.declarationEligible, true)
  const ranks = new Map(liveness.ranks.map(({ component, rank }) => [component, rank]))
  const vector = ids.components.values.map((component) => ranks.get(component)).join(',')
  const certificate = ['certify', programBound, liveness.rankBound, vector].join(' ')
  const certify = (declarations) => JSON.parse(run([...declarations, certificate, ''].join('\n')))
  assert.deepEqual(certify(ids.declarations), {
    liveness: true,
    noStartupSpawn: false,
    noGlobalChild: spawnConfluence.declarationEligible,
  })
  const globalChild = {
    ...plan,
    components: {
      ...plan.components,
      memoWriter: {
        ...plan.components.memoWriter,
        requires: [{ kind: 'global', key: 'memo' }],
      },
    },
  }
  assert.deepEqual(certify(encodeScopedPlan(globalChild, names).declarations), {
    liveness: true,
    noStartupSpawn: false,
    noGlobalChild: false,
  })

  const start = [
    'install 0',
    'begin 0',
    ...Array(5).fill('step 0'),
    ...activate(4),
    'install 2',
    ...activate(6),
  ]
  const tie = [
    'install 1',
    'begin 8',
    ...Array(5).fill('step 8'),
    ...activate(12),
    'leave 6',
    'undo 6',
    'unloaded 6',
    ['begin 6', false],
  ]
  const replacement = [
    'dispose 0',
    'leave 0',
    'leave 4',
    'undo 4',
    'unloaded 4',
    'retire-child 0',
    'remove 4',
    ...Array(4).fill('undo 0'),
    'unloaded 0',
    'remove 0',
    ...activate(6),
  ]
  const { trace } = runFixture(api, run, plan, names, [...start, ...tie, ...replacement])
  assert.deepEqual(exportState(trace[start.length]).slice(0, 3), [0, root(0), false])
  assert.deepEqual(exportState(trace[start.length + tie.length]).slice(0, 3), [0, null, true])
  assert.deepEqual(exportState(trace.at(-1)).slice(0, 3), [0, root(8), false])
  assert.deepEqual(trace.at(-1).enabled, [])
  const duplicateStart = [...start, 'install 2', ...activate(8), 'restart 6']
  const duplicates = runFixture(api, run, plan, names, [
    ...duplicateStart,
    'undo 6',
    'unloaded 6',
    ...activate(6),
  ]).trace
  const routesKey = ids.names.values.indexOf('routes')
  const readySlot = ids.slots.values.indexOf('/ready')
  const readyEntries = (state) =>
    state.bindings
      .find(
        ([[scope, key]]) => key === routesKey && JSON.stringify(scope) === JSON.stringify(root(0)),
      )[4]
      .filter(([, slot]) => slot === readySlot)
  const overlapping = readyEntries(duplicates[duplicateStart.length])
  assert.equal(overlapping.length, 2)
  assert.deepEqual(overlapping[0].slice(1), overlapping[1].slice(1))
  const inverse = fiber(duplicates[duplicateStart.length], 6)[8].find(([kind]) => kind === 0)
  assert.ok(inverse)
  const retiringTag = inverse[3] + 1
  const withdrawn = readyEntries(duplicates[duplicateStart.length + 1])
  assert.deepEqual(
    withdrawn,
    overlapping.filter(([tag]) => tag !== retiringTag),
  )
  assert.equal(withdrawn.length, 1)
  assert.deepEqual(
    readyEntries(duplicates.at(-1)).map((entry) => entry.slice(1)),
    [overlapping[0].slice(1), overlapping[1].slice(1)],
  )
  const count = trace.length + duplicates.length
  console.log(`Rocq scoped source-compiled effects: ${count} matching states across 2 traces.`)
  return count
}
