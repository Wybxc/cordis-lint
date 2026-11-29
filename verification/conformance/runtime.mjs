import assert from 'node:assert/strict'
import { rocqRevision } from '../extraction/build-reference.mjs'

export function internKey(value) {
  if (Array.isArray(value)) return `[${value.map(internKey).join(',')}]`
  if (value !== null && typeof value === 'object') {
    return `{${Object.keys(value)
      .sort()
      .map((key) => `${JSON.stringify(key)}:${internKey(value[key])}`)
      .join(',')}}`
  }
  return JSON.stringify(value)
}

export function makeInterner(initial = []) {
  const table = new Map()
  const values = []
  const intern = (value) => {
    const key = internKey(value)
    let id = table.get(key)
    if (id === undefined) {
      id = values.length
      table.set(key, id)
      values.push(value)
    }
    return id
  }
  initial.forEach(intern)
  return { intern, values }
}

export function encodePlan(plan, model = 'core') {
  const names = Object.keys(plan.components)
  const components = makeInterner(names)
  const keys = makeInterner()
  const slots = makeInterner()
  const values = makeInterner()
  const payloads = makeInterner()
  const requests = makeInterner()
  const bindings = makeInterner()
  const payloadId = (value) => (value === undefined ? 0 : 1 + payloads.intern(value))
  const priorities = new Set([0])
  for (const component of Object.values(plan.components)) {
    for (const program of [
      component.program,
      ...(component.variants ?? []).map((variant) => variant.program),
    ]) {
      for (const instruction of program) {
        if (instruction.op === 'put' || instruction.op === 'acquire' || instruction.op === 'put-read') {
          priorities.add(instruction.priority ?? 0)
        }
      }
    }
  }
  // Rocq's model uses natural priorities. Rank compression is order-preserving
  // throughout the full safe-integer range.
  const priority = makeInterner([...priorities].sort((a, b) => a - b))
  const list = (xs) => (xs.length ? xs.join(',') : '-')
  const commands = []
  const encodeProgram = (program) => {
    for (const op of program) {
      switch (op.op) {
        case 'provide': {
          const initial = Object.entries(op.initial ?? {}).map(
            ([slot, value]) => `${slots.intern(slot)}:${values.intern(value)}`,
          )
          commands.push(`provide ${keys.intern(op.key)} ${list(initial)}`)
          break
        }
        case 'put':
        case 'acquire':
          commands.push(
            `${op.op} ${keys.intern(op.key)} ${slots.intern(op.slot)} ${priority.intern(op.priority ?? 0)} ${values.intern(op.value)}`,
          )
          break
        case 'read':
          commands.push(`read ${requests.intern(op.request)} ${bindings.intern(op.as)}`)
          break
        case 'put-read':
          commands.push(
            `put-read ${keys.intern(op.key)} ${slots.intern(op.slot)} ${priority.intern(op.priority ?? 0)} ${bindings.intern(op.from)}`,
          )
          break
        case 'spawn':
          commands.push(`spawn ${components.intern(op.component)}`)
          break
        case 'fail':
          commands.push('fail')
          break
        default:
          throw new Error(`Rocq encoder does not handle ${op.op}`)
      }
    }
  }
  for (const name of names) {
    const component = plan.components[name]
    const required = list(component.requires.map(keys.intern))
    const optional = list((component.optional ?? []).map(keys.intern))
    const provided = list(component.provides.map(keys.intern))
    const handlers = Object.values(component.reactions ?? {})
    const variants = component.variants ?? []
    commands.push(
      `component ${components.intern(name)} ${required} ${optional} ${provided} ${handlers.length} ${component.program.length} ${variants.length}`,
    )
    for (const handler of handlers) {
      const cases =
        typeof handler === 'string'
          ? [[0, handler]]
          : Object.entries(handler.cases).map(([payload, target]) => [payloadId(payload), target])
      commands.push(
        `handler ${list(cases.map(([id, target]) => `${id}:${components.intern(target)}`))}`,
      )
    }
    if (model === 'prepared-reads') {
      const outcomes = Object.entries(component.world ?? {}).map(([request, answer]) => {
        const reply = answer.kind === 'refused' ? 'none' : values.intern(answer.value)
        return `${requests.intern(request)}:${reply}`
      })
      commands.push(`world ${list(outcomes)}`)
    }
    encodeProgram(component.program)
    for (const variant of variants) {
      const when = component.optional.filter((key) => variant.when.includes(key)).map(keys.intern)
      commands.push(`variant ${list(when)} ${variant.program.length}`)
      encodeProgram(variant.program)
    }
  }

  function handlerIndex(component, event) {
    const events = Object.keys(plan.components[component]?.reactions ?? {})
    const index = events.indexOf(event)
    return index < 0 ? events.length : index
  }

  return {
    commands: [`model ${model}`, `keys ${list(keys.values.map((_, index) => index))}`, ...commands],
    components,
    keys,
    slots,
    values,
    priority,
    handlerIndex,
    payloadId,
  }
}

const failures = [null, 'user', 'operation', 'unresolved', 'conflict']
const statuses = ['inactive', 'inactive', 'loading', 'active', 'unloading']
const listBy = (entries, index) => entries.sort((left, right) => left[index] - right[index])
const pairOrder = (left, right) => left[1] - right[1] || left[0].localeCompare(right[0])
const normalizedLabel = ({ kind, fiber }) => [kind, fiber]

export function expectedState(state, ids) {
  const fibers = state.fibers.map(
    ([id, component, parent, life, disposed, failure, view, undo, optional, history]) => ({
      id,
      component: ids.components.values[component],
      parent,
      status: statuses[life],
      disposed,
      failure: failures[failure],
      optional: optional.map((key) => ids.keys.values[key]),
      failureView: history?.map(([key, provision]) => [ids.keys.values[key], provision]) ?? null,
      view: view.map(([key, provision]) => [ids.keys.values[key], provision]),
      undo: undo.map(([kind, name, provision, token]) => {
        if (kind === 2) return ['child', name]
        if (kind === 1) return ['provide', ids.keys.values[name], provision]
        return ['put', ids.keys.values[name], provision, token]
      }),
    }),
  )
  const bindings = state.bindings.map(([key, owner, provision, , entries]) => ({
    key: ids.keys.values[key],
    owner,
    provision,
    initial: listBy(
      entries.filter(([tag]) => tag === 0),
      1,
    ).map(([, slot, , value]) => [ids.slots.values[slot], internKey(ids.values.values[value])]),
    entries: listBy(
      entries.filter(([tag]) => tag !== 0),
      0,
    ).map(([tag, slot, priority, value]) => [
      tag - 1,
      ids.slots.values[slot],
      ids.priority.values[priority],
      internKey(ids.values.values[value]),
    ]),
  }))
  const services = state.bindings
    .filter(([, , , visible]) => visible)
    .map(([key, owner, , , , resolved]) => ({
      key: ids.keys.values[key],
      owner,
      slots: listBy(
        resolved.filter(([, kind]) => kind !== 0),
        0,
      ).map(([slot, kind, value]) =>
        kind === 2
          ? [ids.slots.values[slot], 'conflict']
          : [ids.slots.values[slot], 'value', internKey(ids.values.values[value])],
      ),
    }))
  return { next: state.next, enabled: state.enabled.sort(pairOrder), fibers, bindings, services }
}

export function actualState(runtime, ids) {
  const inspected = runtime.inspect()
  const orderSlots = (left, right) => ids.slots.intern(left[0]) - ids.slots.intern(right[0])
  const orderKeys = (left, right) => ids.keys.intern(left.key) - ids.keys.intern(right.key)
  const fibers = [...inspected.fibers]
    .sort((a, b) => a.id - b.id)
    .map(({ id, component, parent, status, disposed, failure, view, undo, optional, failureView }) => ({
      id,
      component,
      parent,
      status,
      disposed,
      failure: failure ?? null,
      optional: optional ?? [],
      failureView: failureView?.map(({ key, provision }) => [key, provision]) ?? null,
      view: view.map(({ key, provision }) => [key, provision]),
      undo: undo.map((item) => {
        if (item.kind === 'child') return ['child', item.child]
        if (item.kind === 'provide') return ['provide', item.key, item.provision]
        return ['put', item.key, item.provision, item.token]
      }),
    }))
  const bindings = [...inspected.bindings]
    .sort(orderKeys)
    .map(({ key, owner, provision, initial, entries }) => ({
      key,
      owner,
      provision,
      initial: Object.entries(initial)
        .map(([slot, value]) => [slot, internKey(value)])
        .sort(orderSlots),
      entries: listBy(
        entries.map(({ token, slot, priority, value }) => [token, slot, priority, internKey(value)]),
        0,
      ),
    }))
  const services = [...runtime.snapshot().services].sort(orderKeys).map(({ key, owner, slots }) => ({
    key,
    owner,
    slots: slots
      .map(({ slot, resolution }) =>
        resolution.kind === 'value'
          ? [slot, 'value', internKey(resolution.value)]
          : [slot, resolution.kind],
      )
      .sort(orderSlots),
  }))
  return {
    next: inspected.next,
    enabled: runtime.enabled().map(normalizedLabel).sort(pairOrder),
    fibers,
    bindings,
    services,
  }
}

export function recordScenario(api, { name, plan, admittedPlan, script, model = 'core', profile }) {
  const ids = encodePlan(plan ?? { components: api.componentsOf(admittedPlan) }, model)
  const runtime = api.createRuntime(
    admittedPlan ?? api.definePlan(plan),
    profile ? { profile } : undefined,
  )
  const states = [{ command: 'new', accepted: true, state: actualState(runtime, ids) }]
  const capture = (words, accepted) => {
    states.push({ command: `apply ${words.join(' ')}`, accepted, state: actualState(runtime, ids) })
  }
  const orchestrate = (kind, runtimeArgs, oracleArgs, accept = true, label = kind) => {
    const next = runtime.inspect().next
    if (!accept) {
      assert.throws(() => runtime[kind](...runtimeArgs), `${name}: ${kind} should reject`)
      capture([label, ...oracleArgs], false)
      return
    }
    const result = runtime[kind](...runtimeArgs)
    if (kind === 'install' || kind === 'react')
      assert.equal(result, next, `${name}: ${kind} did not return the new fiber id`)
    capture([label, ...oracleArgs], true)
    return result
  }

  const advance = (kind, fiber, accept = true) => {
    const label = { kind, fiber }
    const transition = runtime.advance(label)
    assert.equal(transition !== undefined, accept, `${name}: unexpected result for ${kind} ${fiber}`)
    if (transition) assert.deepEqual(normalizedLabel(transition.label), [kind, fiber])
    capture([kind, fiber], accept)
  }

  const settle = (seed = 0) => {
    for (let steps = 0; steps < 1000; steps++) {
      const labels = runtime.enabled()
      if (labels.length === 0) {
        assert.deepEqual(
          [...runtime.settle()],
          [],
          `${name}: settled runtime yielded additional transitions`,
        )
        return
      }
      const { kind, fiber } = labels[(seed + steps * 17) % labels.length]
      advance(kind, fiber)
    }
    assert.fail(`${name}: lifecycle exceeded the fixture's 1000-step budget`)
  }

  const react = (fiber, event, payload, accept) => {
    const component = runtime.inspect().fibers.find((f) => f.id === fiber)?.component
    const handler = ids.handlerIndex(component, event)
    return model === 'intersection'
      ? orchestrate(
          'react',
          [fiber, event, payload],
          [fiber, handler, ids.payloadId(payload)],
          accept,
          'react-payload',
        )
      : orchestrate('react', [fiber, event], [fiber, handler], accept)
  }
  script({
    install: (component, accept) =>
      orchestrate('install', [component], [ids.components.intern(component)], accept),
    dispose: (fiber, accept) => orchestrate('dispose', [fiber], [fiber], accept),
    restart: (fiber, accept) => orchestrate('restart', [fiber], [fiber], accept),
    reset: (fiber, accept) => orchestrate('reset', [fiber], [fiber], accept),
    react: (fiber, event, accept) => react(fiber, event, undefined, accept),
    reactPayload: (fiber, event, payload, accept) => react(fiber, event, payload, accept),
    advance,
    settle,
    runtime,
  })
  const input = [...ids.commands, ...states.map(({ command }) => command)].join('\n') + '\n'
  return { name, input, states, ids }
}

export function replay(run, { name, input, states, ids }) {
  const responses = run(input)
    .trimEnd()
    .split('\n')
    .map((line) => JSON.parse(line))
  assert.equal(
    responses.length,
    states.length,
    `${name}: Rocq returned the wrong number of replay states`,
  )
  for (let index = 0; index < states.length; index++) {
    const { command, accepted, state } = states[index]
    const response = responses[index]
    const label = `${name}, observation ${index} (${command})`
    assert.equal(state.next, response.next, `${label}: identity allocation diverged`)
    assert.equal(response.accepted, accepted, `${label}: transition admissibility diverged`)
    assert.deepEqual(state, expectedState(response, ids), label)
  }
  return states.length
}

const component = (requires, provides, program, reactions) => ({
  requires,
  provides,
  program,
  ...(reactions ? { reactions } : {}),
})
const put = (key, slot, value, priority = 0) => ({ op: 'put', key, slot, value, priority })
const provide = (key, initial) => ({ op: 'provide', key, initial })
const spawn = (component) => ({ op: 'spawn', component })
const workingPlan = {
  components: {
    catalog: component(
      [],
      ['catalog'],
      [
        provide('catalog', { equal: { fallback: true }, route: 'built-in', retained: ['initial'] }),
        put('catalog', 'provider', 'still present during dependent teardown'),
      ],
    ),
    feature: component(
      ['catalog'],
      [],
      [
        put('catalog', 'equal', { nested: [1, true], x: null }, 0),
        spawn('child'),
        put('catalog', 'route', 'extension', Number.MAX_SAFE_INTEGER),
      ],
      { click: 'effect' },
    ),
    child: component(['catalog'], [], [put('catalog', 'child', 'child')]),
    peer: component(
      ['catalog'],
      [],
      [
        put('catalog', 'equal', { x: null, nested: [1, true] }, 0),
        put('catalog', 'route', 'another extension', Number.MAX_SAFE_INTEGER),
        put('catalog', 'route', 'losing candidate', 0),
      ],
    ),
    effect: component(['catalog'], [], [put('catalog', 'runtime', { effect: true })]),
    failing: component(['catalog'], [], [put('catalog', 'temporary', null), { op: 'fail' }]),
    pending: component(['catalog'], [], []),
  },
}

const optionalPlan = {
  components: {
    catalog: component([], ['catalog'], [provide('catalog', { configuration: true })]),
    amber: component([], ['amber'], [provide('amber', {})]),
    blue: component([], ['blue'], [provide('blue', {})]),
    subscriber: {
      requires: ['catalog'],
      optional: ['amber', 'blue'],
      provides: ['subscriptions'],
      program: [provide('subscriptions', { selected: 'none' }), put('catalog', 'default', true)],
      variants: [
        {
          when: ['amber'],
          program: [
            provide('subscriptions', { selected: 'amber' }),
            put('amber', 'subscriptions', true),
          ],
        },
        {
          when: ['blue'],
          program: [provide('subscriptions', { selected: 'blue' }), put('blue', 'subscriptions', true)],
        },
        {
          when: ['blue', 'amber'],
          program: [
            provide('subscriptions', { selected: 'both' }),
            put('amber', 'subscriptions', true),
            put('blue', 'subscriptions', true),
          ],
        },
      ],
    },
    downstream: component(['subscriptions'], [], [put('subscriptions', 'observed', true)]),
  },
}

const intersectionPlan = {
  components: {
    catalog: component([], ['catalog'], [provide('catalog', {})]),
    host: component(['catalog'], ['host'], [provide('host', {})], {
      audit: 'audit',
      sync: { cases: { start: 'start', finish: 'finish' } },
    }),
    start: component(
      ['catalog', 'host'],
      [],
      [put('catalog', 'running', true), put('host', 'leased', 'start')],
    ),
    finish: component(
      ['catalog', 'host'],
      [],
      [put('catalog', 'finished', true), put('host', 'leased', 'finish')],
    ),
    audit: component(['host'], [], [put('host', 'audited', true)]),
  },
}

function visibleObservation(runtime) {
  const { fibers, services } = runtime.snapshot()
  return {
    fibers: fibers.map(({ component, status, failure }) => [component, status, failure ?? null]).sort(),
    services: services
      .map(({ key, slots }) => [
        key,
        slots.map(({ slot, resolution }) => [slot, internKey(resolution)]).sort(),
      ])
      .sort(),
  }
}

function fixtures() {
  const scenarios = [
    {
      name: 'report C2 managed route recovery after provider replacement',
      plan: {
        components: {
          web: {
            requires: [],
            provides: ['reportWeb'],
            program: [{ op: 'provide', key: 'reportWeb' }],
          },
          settings: {
            requires: ['reportWeb'],
            provides: [],
            program: [{ op: 'put', key: 'reportWeb', slot: '/api/settings', value: 'settings' }],
          },
        },
      },
      script({ install, restart, settle, runtime, dispose }) {
        const web = install('web')
        const settings = install('settings')
        const verifyRoute = (expected) => {
          const { bindings, fibers } = runtime.inspect()
          const binding = bindings.find(({ key }) => key === 'reportWeb')
          assert.equal(binding.entries.length, 1)
          assert.deepEqual([binding.provision, binding.entries[0].token], expected)
          const owner = fibers.find(({ id }) => id === settings)
          assert.equal(owner.status, 'active')
          assert.deepEqual(owner.view, [{ key: 'reportWeb', provision: binding.provision }])
          assert.deepEqual(runtime.read('reportWeb', '/api/settings'), {
            kind: 'value',
            value: 'settings',
          })
        }
        settle()
        verifyRoute([2, 3])
        restart(web)
        settle()
        verifyRoute([4, 5])
        dispose(settings)
        settle()
        assert.deepEqual(runtime.read('reportWeb', '/api/settings'), { kind: 'absent' })
      },
    },
    {
      name: 'admission, strict LIFO, repeated reactions, equal withdrawal, failure/reset',
      plan: workingPlan,
      script: ({ install, restart, dispose, reset, react, advance, settle }) => {
        const feature = install('feature')
        const provider = install('catalog')
        install('catalog', false)
        reset(feature, false)
        react(feature, 'click', false)
        advance('undo', provider, false)
        const peer = install('peer')
        const secondPeer = install('peer')
        settle()
        const one = react(feature, 'click')
        const two = react(feature, 'click')
        react(feature, 'unknown', false)
        settle()
        dispose(one)
        settle()
        dispose(peer)
        settle()
        restart(provider)
        advance('undo', provider, false)
        settle()
        dispose(two, false) // Parent restart retired every old child.
        dispose(feature)
        settle()
        const failure = install('failing')
        settle()
        reset(failure)
        settle()
        dispose(failure)
        dispose(secondPeer)
        dispose(provider)
        settle()
      },
    },
    {
      name: 'superseded load with an inertial instruction and whole-provider guard',
      plan: workingPlan,
      script: ({ install, restart, dispose, advance, settle }) => {
        const provider = install('catalog')
        settle()
        const feature = install('feature')
        advance('begin', feature)
        advance('step', feature)
        restart(provider)
        advance('undo', provider, false)
        advance('step', feature) // Core permits a non-final in-flight instruction to land.
        advance('divert', feature)
        advance('undo', feature, false) // Spawn entry is at the top, so the child must retire first.
        settle()
        dispose(provider)
        settle()
        dispose(feature)
        settle()
      },
    },
  ]

  scenarios.push(
    {
      name: 'optional presence variants, reordered declarations, and provider generations',
      plan: optionalPlan,
      model: 'optional',
      script: ({ install, dispose, restart, settle, runtime }) => {
        const selected = (expected) => {
          const subscriptions = runtime.snapshot().services.find(({ key }) => key === 'subscriptions')
          assert.deepEqual(subscriptions?.slots.find(({ slot }) => slot === 'selected')?.resolution, {
            kind: 'value',
            value: expected,
          })
        }
        install('catalog')
        const subscriber = install('subscriber')
        install('downstream')
        settle()
        selected('none')
        const blue = install('blue')
        settle(1)
        selected('blue')
        const amber = install('amber')
        settle(2)
        selected('both')
        assert.deepEqual(runtime.inspect().fibers.find((fiber) => fiber.id === subscriber).optional, [
          'amber',
          'blue',
        ])
        restart(blue)
        settle(1)
        selected('both')
        dispose(amber)
        settle(2)
        selected('blue')
        dispose(blue)
        settle()
        selected('none')
      },
    },
    {
      name: 'optional appearance prevents an obsolete loading instruction from committing',
      plan: optionalPlan,
      model: 'optional',
      script: ({ install, advance, settle }) => {
        install('catalog')
        settle()
        const subscriber = install('subscriber')
        advance('begin', subscriber)
        advance('step', subscriber)
        const amber = install('amber')
        advance('begin', amber)
        advance('step', amber)
        advance('step', amber)
        advance('step', subscriber, false)
        advance('divert', subscriber)
        settle()
      },
    },
  )

  scenarios.push(
    {
      name: 'superseded failure leaves no error in the obsolete dependency view',
      plan: workingPlan,
      model: 'superseded',
      profile: 'superseded',
      script: ({ install, restart, dispose, advance, settle, runtime }) => {
        const provider = install('catalog')
        settle()
        const obsolete = install('failing')
        advance('begin', obsolete)
        advance('step', obsolete)
        restart(provider)
        advance('step', obsolete)
        assert.equal(runtime.inspect().fibers.find((fiber) => fiber.id === obsolete).failure, undefined)
        dispose(obsolete)
        settle()
        const current = install('failing')
        settle()
        assert.equal(runtime.inspect().fibers.find((fiber) => fiber.id === current).failure, 'user')
      },
    },
    {
      name: 'view-scoped failure clears only when the committed provider generation changes',
      plan: workingPlan,
      model: 'view-scoped-failures',
      profile: 'view-scoped-failures',
      script: ({ install, restart, advance, settle, runtime }) => {
        const provider = install('catalog')
        const failing = install('failing')
        settle()
        const inspect = () => runtime.inspect().fibers.find((fiber) => fiber.id === failing)
        const history = inspect().failureView
        assert.equal(inspect().failure, 'user')
        advance('clear-failure', failing, false)
        restart(provider)
        advance('clear-failure', failing)
        assert.equal(inspect().failure, undefined)
        assert.deepEqual(inspect().failureView, history)
        settle()
        assert.equal(inspect().failure, 'user')
        assert.notDeepEqual(inspect().failureView, history)
        advance('clear-failure', failing, false)
      },
    },
  )

  scenarios.push({
    name: 'payload reactions live within the parent and every provider',
    plan: intersectionPlan,
    model: 'intersection',
    script: ({ install, react, reactPayload, dispose, restart, advance, settle }) => {
      const catalog = install('catalog')
      const host = install('host')
      settle()
      react(host, 'sync', false)
      reactPayload(host, 'sync', 'unknown', false)
      reactPayload(host, 'audit', 'start', false)
      reactPayload(host, 'unknown', 'start', false)
      const start = reactPayload(host, 'sync', 'start')
      const finish = reactPayload(host, 'sync', 'finish')
      const audit = react(host, 'audit')
      settle()
      dispose(start)
      settle()
      restart(catalog)
      advance('undo', catalog, false)
      settle()
      dispose(finish, false)
      dispose(audit, false)
      reactPayload(host, 'sync', 'start')
      settle()
      dispose(host)
      settle()
    },
  })

  let first
  for (let seed = 0; seed < 16; seed++) {
    scenarios.push({
      name: `dynamic/static assembly, scheduler ${seed}`,
      plan: workingPlan,
      script: ({ install, dispose, settle, runtime }) => {
        const removed = install('feature')
        if (seed % 2 === 0) settle(seed)
        install('catalog')
        install('peer')
        settle(seed)
        dispose(removed)
        if (seed % 3 === 0) settle(seed)
        install('feature')
        settle(seed)
        const observed = visibleObservation(runtime)
        if (first === undefined) first = observed
        else assert.deepEqual(observed, first, 'quiet observations must agree across schedules')
      },
    })
  }
  scenarios.push({
    name: 'static assembly of the surviving roots',
    plan: workingPlan,
    script: ({ install, settle, runtime }) => {
      install('catalog')
      install('peer')
      install('feature')
      settle()
      assert.deepEqual(
        visibleObservation(runtime),
        first,
        'dynamic run must agree with static assembly',
      )
    },
  })
  return scenarios
}

export function verifyRuntime(api, run) {
  const paths = fixtures().map((scenario) => recordScenario(api, scenario))
  const observations = paths.reduce((count, path) => count + replay(run, path), 0)
  console.log(
    `Rocq ${rocqRevision}: matched ${observations} states and enabled sets across ${paths.length} runtime traces.`,
  )
}
