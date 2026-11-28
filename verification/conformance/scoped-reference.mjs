import assert from 'node:assert/strict'
import { fileURLToPath } from 'node:url'
import { compareScopedRuntime, encodeScopedPlan } from './scoped-comparison.mjs'

/** Run a finite schedule directly on the extracted Scoped.kstep executable. */
export function runScopedTrace(run, declarations, actions, options = {}) {
  const rowCount = declarations.filter((line) => line.startsWith('component ')).length
  const instances = new Map()
  const baseRows = []
  const labels = actions.map((action) => (Array.isArray(action) ? action[0] : action))
  for (const label of [...(options.instanceLabels ?? []), ...labels]) {
    const [kind, base, instance] = label.split(' ')
    if (kind !== 'install') continue
    assert.match(base, /^\d+$/)
    assert.match(instance, /^\d+$/)
    const key = base + ' ' + instance
    if (!instances.has(key)) {
      instances.set(key, rowCount + instances.size)
      baseRows.push(Number(base))
    }
  }
  const commands = labels.map((label) =>
    label.startsWith('install ')
      ? 'apply install ' + instances.get(label.slice('install '.length))
      : 'apply ' + label,
  )
  const instanceRows = Array.from(instances, ([instance, alias]) =>
    ['instance', alias, instance].join(' '),
  )
  const { ranks, bound, rankBound } = options
  const certificate = ranks
    ? [
        ['certify', bound, rankBound, ranks.concat(baseRows.map((base) => ranks[base])).join(',')].join(
          ' ',
        ),
      ]
    : []
  const trace = run(
    [...declarations, ...instanceRows, ...certificate, 'new', ...commands, ''].join('\n'),
  )
    .trimEnd()
    .split('\n')
    .map(JSON.parse)
  if (certificate.length) {
    assert.deepEqual(trace.shift(), {
      liveness: true,
      noStartupSpawn: true,
      childGlobalsInherited: true,
    })
  }
  for (const state of trace) {
    for (const fiber of state.fibers) {
      if (fiber[1] >= rowCount) fiber[1] = baseRows[fiber[1] - rowCount]
    }
  }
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

function runFixture(api, run, plan, observable, actions, options) {
  const ids = encodeScopedPlan(plan, observable)
  const trace = runScopedTrace(run, ids.declarations, actions, options)
  compareScopedRuntime(api, plan, observable, ids, actions, trace)
  return { trace, ids }
}

const provide = (key, initial) => ({ op: 'provide', key, initial })
const put = (key, slot, value) => ({ op: 'put', key, slot, value })

function isolatedPrivateScopes(api, run) {
  const installed = [
    'install 0 0',
    'install 0 1',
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
    'install 0 0',
    'install 3 1',
    ...activate(0),
    'begin 1',
    'step 1',
    'install 1 4',
    ...activate(4),
  ]
  const continueWithTie = [['step 1', false], 'divert 1', 'undo 1', 'unloaded 1', ['begin 1', false]]
  const winner = ['install 2 6', ...activate(6), ...activate(1)]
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

function inheritedChildSelection(api, run) {
  const global = (key) => ({ kind: 'global', key })
  const exporter = (priority, name, extras = []) => ({
    requires: [],
    private: [],
    exports: { catalog: priority, ...Object.fromEntries(extras.map((key) => [key, priority])) },
    program: [provide('catalog', { name }), ...extras.map((key) => provide(key, { name }))],
  })
  const worker = (slot) => ({
    requires: [global('catalog')],
    private: [],
    exports: {},
    program: [put('catalog', slot, true)],
  })
  const plan = {
    roots: ['fallback', 'override', 'application'],
    components: {
      fallback: exporter(1, 'fallback', ['clock']),
      override: exporter(2, 'override'),
      application: {
        requires: [global('catalog'), global('clock')],
        private: [],
        exports: {},
        program: [
          { op: 'spawn', component: 'startup' },
          { op: 'spawn', component: 'startup' },
        ],
        reactions: { open: 'handler' },
      },
      startup: worker('startup'),
      handler: worker('reaction'),
    },
  }
  const live = [
    'install 0 0',
    'begin 0',
    'step 0',
    'step 0',
    'step 0',
    'install 2 3',
    'begin 3',
    'step 3',
    'step 3',
    'step 3',
    ...activate(4),
    'react 3 0',
    ...activate(7),
    'react 3 0',
  ]
  const switched = [
    'install 1 10',
    ...activate(10),
    ['begin 5', false],
    ['begin 9', false],
    'react 3 0',
    ['begin 12', false],
  ]
  const teardown = [
    'leave 3',
    'retire-child 3',
    'remove 12',
    'undo 3',
    'retire-child 3',
    'remove 9',
    'undo 3',
    'retire-child 3',
    'leave 7',
    'undo 7',
    'unloaded 7',
    'remove 7',
    'undo 3',
    'retire-child 3',
    'remove 5',
    'undo 3',
    'retire-child 3',
    'leave 4',
    'undo 4',
    'unloaded 4',
    'remove 4',
    'undo 3',
    'unloaded 3',
  ]
  const rebound = [
    'begin 3',
    'step 3',
    'step 3',
    'step 3',
    ...activate(13),
    ...activate(14),
    'react 3 0',
    ...activate(17),
  ]
  const { trace, ids } = runFixture(
    api,
    run,
    plan,
    ['catalog', 'clock'],
    [...live, ...switched, ...teardown, ...rebound],
  )
  const catalog = ids.names.values.indexOf('catalog')
  const clock = ids.names.values.indexOf('clock')
  const owned = (state, id, name) =>
    state.bindings.find(
      ([[scope, key]]) => key === name && JSON.stringify(scope) === JSON.stringify(root(id)),
    )
  const view = (state, id, name) => [[root(id), name], owned(state, id, name)[2]]

  const original = trace[live.length]
  assert.deepEqual(fiber(original, 3)[7], [view(original, 0, catalog), view(original, 0, clock)])
  for (const child of [4, 7]) {
    assert.deepEqual(fiber(original, child)[7], [view(original, 0, catalog)])
  }

  const stale = trace[live.length + switched.length]
  assert.deepEqual(exportState(stale).slice(0, 3), [catalog, root(10), false])
  assert.equal(fiber(stale, 3)[3], 3)
  for (const child of [5, 9, 12]) assert.equal(fiber(stale, child)[3], 0)

  const end = trace.at(-1)
  assert.deepEqual(fiber(end, 3)[7], [view(end, 10, catalog), view(end, 0, clock)])
  for (const child of [13, 14, 17]) {
    assert.deepEqual(fiber(end, child)[7], [view(end, 10, catalog)])
  }
  for (const child of [4, 5, 7, 9, 12]) assert.equal(fiber(end, child), undefined)
  assert.deepEqual(fiber(end, 13)[6], fiber(original, 4)[6])
  assert.deepEqual(fiber(end, 14)[6], fiber(original, 5)[6])
  assert.deepEqual(end.enabled, [])

  const { programBound, liveness, spawnConfluence } = api.describeScopedPlan(api.defineScopedPlan(plan))
  assert.equal(spawnConfluence.declarationEligible, true)
  const ranks = new Map(liveness.ranks.map(({ component, rank }) => [component, rank]))
  const vector = ids.components.values.map((component) => ranks.get(component)).join(',')
  const certificate = JSON.parse(
    run(
      [...ids.declarations, `certify ${programBound} ${liveness.rankBound} ${vector}`, ''].join('\n'),
    ),
  )
  assert.deepEqual(certificate, {
    liveness: true,
    noStartupSpawn: false,
    childGlobalsInherited: true,
  })
  return trace.length
}

function concurrentProvidingReactions(api, run) {
  const installed = [
    'install 0 0',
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
    childGlobalsInherited: true,
  })
  // A private provider still has an edge to a same-name global consumer.
  assert.deepEqual(certificate('certify 1 1 0,0,1,1'), {
    liveness: false,
    noStartupSpawn: true,
    childGlobalsInherited: true,
  })
  assert.deepEqual(certificate('certify 0 1 0,0,1,0'), {
    liveness: false,
    noStartupSpawn: true,
    childGlobalsInherited: true,
  })

  for (const [bound, program, liveness] of [
    [0, ['fail'], true],
    [0, ['provide 0 -', 'fail'], false],
    [1, ['provide 0 -', 'fail'], true],
    [1, ['fail', 'provide 0 -'], false],
  ]) {
    const component = ['component', 0, '-', '0', '-', '-', program.length].join(' ')
    const command = ['certify', bound, 0, 0].join(' ')
    const receipt = JSON.parse(run([component, ...program, command, ''].join('\n')))
    assert.deepEqual(receipt, { liveness, noStartupSpawn: true, childGlobalsInherited: true })
  }

  const start = ['install 0 0', 'install 1 1', 'install 2 2', 'install 3 3']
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

function stableRootIdentities(api, run) {
  const plan = {
    roots: ['worker', 'other'],
    components: {
      worker: { requires: [], private: [], exports: {}, program: [] },
      other: { requires: [], private: [], exports: {}, program: [] },
    },
  }
  const actions = [
    'install 0 702',
    ['install 1 702', false],
    'install 0 703',
    'dispose 0',
    ['install 0 702', false],
    'remove 0',
    'install 0 702',
  ]
  const { trace } = runFixture(api, run, plan, [], actions)
  assert.deepEqual(fiber(trace[1], 0)[6], root(702))
  assert.deepEqual(fiber(trace[3], 1)[6], root(703))
  assert.equal(trace[5].next, 2)
  assert.equal(fiber(trace.at(-1), 0), undefined)
  assert.deepEqual(fiber(trace.at(-1), 2)[6], root(702))
  return trace.length
}

function interleavedStaticAssembly(api, run) {
  const provider = (priority, value) => ({
    requires: [],
    private: [],
    exports: { catalog: priority },
    program: [provide('catalog', { source: value })],
  })
  const plan = {
    roots: ['fallback', 'client', 'temporary'],
    components: {
      fallback: provider(1, 'fallback'),
      client: {
        requires: [{ kind: 'global', key: 'catalog' }],
        private: [],
        exports: {},
        program: [put('catalog', 'client', 'value')],
      },
      temporary: provider(2, 'temporary'),
    },
  }
  const observed = ['catalog']
  const start = ['install 0 500', ...activate(0), 'install 1 501', ...activate(2)]
  const dynamic = [
    ...start,
    'install 2 700',
    ...activate(4),
    'leave 2',
    'undo 2',
    'unloaded 2',
    ...activate(2),
    'dispose 4',
    'leave 4',
    'leave 2',
    'undo 2',
    'unloaded 2',
    'undo 4',
    'unloaded 4',
    'remove 4',
    ...activate(2),
  ]
  const assembled = ['install 0 500', 'install 1 501', ...activate(0), ...activate(1)]
  const certificate = { instanceLabels: dynamic, ranks: [0, 1, 0], bound: 1, rankBound: 1 }
  const left = runFixture(api, run, plan, observed, dynamic, certificate).trace
  const right = runFixture(api, run, plan, observed, assembled, certificate).trace
  const lastLeft = left.at(-1)
  const lastRight = right.at(-1)
  for (const state of [lastLeft, lastRight]) {
    assert.deepEqual(state.enabled, [])
    assert.ok(state.fibers.every((entry) => entry[5] === 0))
    assert.deepEqual(exportState(state).slice(0, 3), [0, root(500), false])
  }
  const observation = (state) => ({
    fibers: state.fibers.map(([, component, , life, , , scope, view]) => [
      scope,
      component,
      life,
      view.map(([key]) => key),
    ]),
    bindings: state.bindings.map(([key, owner, , visible, entries, slots]) => [
      key,
      fiber(state, owner)[6],
      visible,
      entries.map(([tag, ...entry]) => [Number(tag > 0), ...entry]),
      slots,
    ]),
    exports: state.exports,
  })
  assert.deepEqual(fiber(lastLeft, 2)[6], fiber(lastRight, 1)[6])
  assert.deepEqual(observation(lastLeft), observation(lastRight))
  return left.length + right.length
}

export function verifyScopedReference(api, run) {
  const scenarios = [
    isolatedPrivateScopes,
    globalSelection,
    inheritedChildSelection,
    concurrentProvidingReactions,
  ]
  const count = scenarios.reduce((sum, scenario) => sum + scenario(api, run), 0)
  const confluenceStates = certifiedControlConfluence(api, run)
  const dynamicStates = stableRootIdentities(api, run) + interleavedStaticAssembly(api, run)
  console.log(
    `Rocq scoped-key differential: ${count} matching states across ${scenarios.length} traces.`,
  )
  console.log(
    'Rocq scoped certificate and control confluence: ' +
      confluenceStates +
      ' matching states across 2 traces.',
  )
  console.log(
    'Rocq stable scoped root IDs and static assembly: ' +
      dynamicStates +
      ' matching states across 3 traces.',
  )
  return count + confluenceStates + dynamicStates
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
    childGlobalsInherited: spawnConfluence.declarationEligible,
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
    childGlobalsInherited: false,
  })

  const primary = ['install 0 0', 'begin 0', ...Array(5).fill('step 0'), ...activate(4)]
  const start = [...primary, 'install 2 6', ...activate(6)]
  const tie = [
    'install 1 8',
    'begin 8',
    ...Array(5).fill('step 8'),
    ...activate(12),
    'leave 6',
    'undo 6',
    'unloaded 6',
    ['begin 6', false],
  ]
  const primaryDrain = [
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
  ]
  const replacement = [...primaryDrain, ...activate(6)]
  const { trace } = runFixture(api, run, plan, names, [...start, ...tie, ...replacement])
  assert.deepEqual(exportState(trace[start.length]).slice(0, 3), [0, root(0), false])
  assert.deepEqual(exportState(trace[start.length + tie.length]).slice(0, 3), [0, null, true])
  assert.deepEqual(exportState(trace.at(-1)).slice(0, 3), [0, root(8), false])
  assert.deepEqual(trace.at(-1).enabled, [])
  const duplicateStart = [...start, 'install 2 8', ...activate(8), 'restart 6']
  const duplicates = runFixture(api, run, plan, names, [
    ...duplicateStart,
    'undo 6',
    'unloaded 6',
    ...activate(6),
  ]).trace
  const routesKey = ids.names.values.indexOf('routes')
  const readySlot = ids.slots.values.indexOf('/ready')
  const readyEntries = (state, provider = 0) =>
    state.bindings
      .find(
        ([[scope, key]]) =>
          key === routesKey && JSON.stringify(scope) === JSON.stringify(root(provider)),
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
  const monitor = ids.components.values.indexOf('monitor')
  const monitorStart = [
    ...primary,
    `install ${monitor} 6`,
    'begin 6',
    'step 6',
    'step 6',
    'react 6 0',
    ...activate(8),
    'react 6 0',
  ]
  const monitorTie = [
    'install 1 11',
    'begin 11',
    ...Array(5).fill('step 11'),
    ['begin 7', false],
    ['begin 10', false],
  ]
  const monitorDrain = [
    'leave 6',
    'retire-child 6',
    'remove 10',
    'undo 6',
    'retire-child 6',
    'leave 8',
    'undo 8',
    'unloaded 8',
    'remove 8',
    'undo 6',
    'retire-child 6',
    'remove 7',
    'undo 6',
    'unloaded 6',
  ]
  const inherited = runFixture(api, run, plan, names, [
    ...monitorStart,
    ...monitorTie,
    ...monitorDrain,
    ...primaryDrain,
    'begin 6',
    'step 6',
    'step 6',
    ...activate(16),
    ...activate(15),
  ]).trace
  const started = inherited[monitorStart.length]
  assert.deepEqual(fiber(started, 8)[7], fiber(started, 6)[7])
  assert.equal(readyEntries(started).length, 1)
  const atTie = inherited[monitorStart.length + monitorTie.length]
  assert.deepEqual(exportState(atTie).slice(0, 3), [routesKey, null, true])
  const drained = inherited[monitorStart.length + monitorTie.length + monitorDrain.length]
  assert.deepEqual(readyEntries(drained), [])
  const rebound = inherited.at(-1)
  assert.deepEqual(exportState(rebound).slice(0, 3), [routesKey, root(11), false])
  assert.deepEqual(fiber(rebound, 16)[7], fiber(rebound, 6)[7])
  assert.deepEqual(fiber(rebound, 16)[6], fiber(started, 7)[6])
  assert.equal(readyEntries(rebound, 11).length, 1)
  assert.deepEqual(rebound.enabled, [])

  const count = trace.length + duplicates.length + inherited.length
  console.log(`Rocq scoped source-compiled effects: ${count} matching states across 3 traces.`)
  return count
}
