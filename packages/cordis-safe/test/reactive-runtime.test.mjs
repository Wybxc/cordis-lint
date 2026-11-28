import assert from 'node:assert/strict'
import { test } from 'node:test'
import { fileURLToPath } from 'node:url'
import ts from 'typescript'
import {
  callback,
  createLifecycleRuntime,
  defineComponent,
  defineService,
  operation,
  priorityRegister,
  select,
} from '../lib/index.js'

function components(build, maxEffects) {
  const Input = defineService('input', { prompt: priorityRegister() })
  const Output = defineService('derived', { read: operation() })
  const Router = defineService('router', { route: callback() })
  const Read = select(Input, { invoke: ['prompt'] })
  const Base = defineComponent({ name: 'base', exports: [Input] }, (ctx) => {
    ctx.provide(Input)
    ctx.use(Input).prompt('key', { value: { kind: 'A' }, priority: 0 })
  })
  const Overlay = defineComponent({ name: 'overlay', requires: [Input] }, (ctx, kind) => {
    ctx.use(Input).prompt('key', { value: { kind }, priority: 1 })
  })
  const Derived = defineComponent(
    { name: 'derived', requires: [Read], exports: [Output, Router], maxEffects },
    (ctx) => {
      ctx.derive({ service: Read, member: 'prompt', keys: ['key'] }, Output, build)
      ctx.provide(Router)
      ctx.use(Router).route((gate, scope) => scope.use(Output).read(gate))
    },
  )
  return { Base, Overlay, Derived, Router }
}

function loaded(build, maxEffects) {
  const { Base, Overlay, Derived, Router } = components(build, maxEffects)
  const runtime = createLifecycleRuntime({
    roots: [Base, Overlay, Derived],
    traceReactive: true,
    traceLifecycle: true,
  })
  const base = runtime.install(Base, undefined)
  const derived = runtime.install(Derived, undefined)
  return {
    runtime,
    base,
    derived,
    overlay: (value) => runtime.install(Overlay, value),
    read: (gate) => runtime.bind(Router).route(gate),
  }
}

test('reactive observation rejects the old side of ABA and holds the replaced draft for work already admitted', async () => {
  const delayed = [Promise.withResolvers(), Promise.withResolvers()]
  const started = [Promise.withResolvers(), Promise.withResolvers()]
  const acquired = []
  const released = []
  const releaseObsolete = [Promise.withResolvers(), Promise.withResolvers()]
  const signals = []
  const { runtime, base, derived, overlay, read } = loaded(
    async ({ revision, observation }, attempt) => {
      assert.equal(observation.kind, 'value')
      assert.ok(Object.isFrozen(observation.value))
      const lease = await attempt.acquire({
        async acquire(signal) {
          signals[revision] = signal
          started[revision]?.resolve()
          if (delayed[revision]) await delayed[revision].promise
          acquired.push(revision)
          return { alive: true, revision }
        },
        release(lease) {
          assert.equal(lease.alive, true)
          lease.alive = false
          released.push(lease.revision)
          releaseObsolete[lease.revision]?.resolve()
        },
      })
      return {
        async read(gate) {
          gate?.entered.resolve()
          if (gate) await gate.leave.promise
          assert.equal(lease.alive, true)
          return `${observation.value.kind}:${lease.revision}`
        },
      }
    },
  )
  await started[0].promise
  await assert.rejects(read(), /No current derivation/)
  const b = overlay('B')
  await started[1].promise
  await runtime.dispose(b)
  await runtime.settle()
  assert.deepEqual(await read(), { kind: 'value', value: 'A:2' })
  assert.equal(signals[0].aborted, true)
  assert.equal(signals[1].aborted, true)
  delayed.forEach((gate) => gate.resolve())
  await Promise.all(releaseObsolete.map(({ promise }) => promise))
  assert.deepEqual(acquired, [2, 0, 1])
  assert.deepEqual(released, [0, 1])
  const gate = { entered: Promise.withResolvers(), leave: Promise.withResolvers() }
  const old = read(gate)
  await gate.entered.promise
  const c = overlay('C')
  await runtime.settle()
  assert.deepEqual(await read(), { kind: 'value', value: 'C:3' })
  assert.deepEqual(released, [0, 1])
  gate.leave.resolve()
  assert.deepEqual(await old, { kind: 'value', value: 'A:2' })
  assert.deepEqual(released, [0, 1, 2])
  await Promise.all([runtime.dispose(derived), runtime.dispose(c), runtime.dispose(base)])
  assert.deepEqual(released, [0, 1, 2, 3])
  const trace = runtime.takeReactiveTrace()
  const direct = runtime.takeLifecycleTrace()
  const watch = trace.find(({ kind }) => kind === 'watch')
  assert.deepEqual(
    trace.filter(({ kind }) => kind === 'publish').map(({ revision }) => revision),
    [2, 3],
  )
  const begin = direct.find(({ kind, generation }) => kind === 'begin' && generation === watch.owner)
  assert.ok(
    begin.view.some(([service, provider]) => service === watch.service && provider === watch.provider),
  )
  const revisions = trace.filter(({ kind }) => kind === 'revision')
  assert.deepEqual(revisions[1].tokens, watch.tokens)
  assert.notDeepEqual(revisions[0].tokens, watch.tokens)
  assert.ok(Object.isFrozen(watch.tokens))
  for (const token of new Set([watch, ...revisions].flatMap(({ tokens }) => tokens))) {
    assert.ok(
      direct.some(
        (event) =>
          event.kind === 'own' &&
          event.token === token &&
          event.resource === 'data' &&
          event.binding[0] === watch.service &&
          event.binding[1] === watch.provider,
      ),
    )
  }
  const index = (kind, draft, action) =>
    trace.findIndex(
      (event) =>
        event.kind === kind &&
        event.draft === draft &&
        (action === undefined || action === event.action),
    )
  assert.ok(
    index('retire', 2) < trace.findLastIndex((event) => event.kind === 'ack' && event.draft === 2),
  )
  assert.ok(
    trace.findLastIndex((event) => event.kind === 'ack' && event.draft === 2) <
      index('lease', 2, 'claim'),
  )
})

test('a refused current attempt is visible, retains last result and never retains escaped or duplicate lease authority', async () => {
  const refusal = new Error('driver refused')
  let escaped
  let duplicateDriverRan = false
  let releases = 0
  const { runtime, base, derived, overlay, read } = loaded(async ({ revision }, attempt) => {
    if (revision === 0) {
      escaped = attempt
      return {
        async read() {
          return 'last'
        },
      }
    }
    await assert.rejects(
      escaped.acquire({
        acquire() {
          throw new Error('escaped driver ran')
        },
        release() {},
      }),
      /scope is closed/,
    )
    if (revision === 1) {
      await attempt.acquire({
        acquire() {
          throw refusal
        },
        release() {},
      })
    }
    const started = Promise.withResolvers()
    const finish = Promise.withResolvers()
    const pending = attempt.acquire({
      async acquire() {
        started.resolve()
        await finish.promise
        return 'owned'
      },
      release() {
        releases++
      },
    })
    await started.promise
    await assert.rejects(
      attempt.acquire({
        acquire() {
          duplicateDriverRan = true
        },
        release() {},
      }),
      /await the pending derivation acquisition/i,
    )
    finish.resolve()
    await assert.rejects(pending, /no longer current/)
    return {
      async read() {
        return 'inadmissible'
      },
    }
  })
  await runtime.settle()
  assert.deepEqual(await read(), { kind: 'value', value: 'last' })
  const overlayHandle = overlay('B')
  await runtime.settle()
  const failure = () =>
    runtime.inspect().instances.find(({ component }) => component === 'derived').derivationFailures[0]
  assert.deepEqual(failure(), { service: 'derived', revision: 1, error: refusal })
  assert.deepEqual(await read(), { kind: 'value', value: 'last' })
  await runtime.dispose(overlayHandle)
  await runtime.settle()
  assert.equal(failure().revision, 2)
  assert.match(failure().error.message, /await the pending derivation acquisition/i)
  assert.equal(duplicateDriverRan, false)
  assert.deepEqual(await read(), { kind: 'value', value: 'last' })
  await Promise.all([runtime.dispose(derived), runtime.dispose(base)])
  assert.equal(releases, 1)
})

test('unrelated data and rolled-back contributions do not create a watch revision', async () => {
  const snapshots = []
  const Input = defineService('shared source', { prompt: priorityRegister() })
  const Output = defineService('derived', { read: operation() })
  const Provider = defineComponent({ name: 'source provider', exports: [Input] }, (ctx) => {
    ctx.provide(Input)
  })
  const Consumer = defineComponent(
    { name: 'consumer', requires: [Input], exports: [Output] },
    (ctx) => {
      const keys = [['watched']]
      ctx.derive({ service: Input, member: 'prompt', keys }, Output, (snapshot) => {
        snapshots.push(snapshot)
        return { async read() {} }
      })
      keys[0][0] = 'wrong'
    },
  )
  const PerKey = defineComponent({ name: 'writes chosen key', requires: [Input] }, (ctx, key) => {
    ctx.use(Input).prompt([key], { value: key })
  })
  const Failed = defineComponent({ name: 'fails after contributing', requires: [Input] }, (ctx) => {
    ctx.use(Input).prompt(['watched'], { value: 'fault', priority: 10 })
    throw new Error('staging failure')
  })
  const runtime = createLifecycleRuntime({ roots: [Provider, Consumer, PerKey, Failed] })
  const provider = runtime.install(Provider, undefined)
  const consumer = runtime.install(Consumer, undefined)
  await runtime.settle()
  const wrongKey = runtime.install(PerKey, 'wrong')
  const failed = runtime.install(Failed, undefined)
  await runtime.settle()
  assert.deepEqual(snapshots, [{ revision: 0, observation: { kind: 'absent' } }])
  const rightKey = runtime.install(PerKey, 'watched')
  await runtime.settle()
  assert.deepEqual(snapshots[1], { revision: 1, observation: { kind: 'value', value: 'watched' } })
  await runtime.dispose(wrongKey)
  await runtime.settle()
  assert.equal(snapshots.length, 2)
  await Promise.all([consumer, provider, rightKey, failed].map((handle) => runtime.dispose(handle)))
})

test('sequential draft leases drain independently and in reverse order after the last admitted call', async () => {
  const allowSecond = [Promise.withResolvers(), Promise.withResolvers()]
  const startedSecond = [Promise.withResolvers(), Promise.withResolvers()]
  const finishedOld = Promise.withResolvers()
  const released = []
  const attempts = []
  const unreleased = new Error('old second release failed')
  const { runtime, base, derived, overlay, read } = loaded(async ({ revision }, attempt) => {
    attempts[revision] = attempt
    const resource = (name) => ({
      async acquire() {
        if (name === 'index' && allowSecond[revision]) {
          startedSecond[revision].resolve()
          await allowSecond[revision].promise
        }
        return { name, alive: true }
      },
      release(lease) {
        assert.equal(lease.alive, true)
        lease.alive = false
        released.push([revision, lease.name])
        if (revision === 0 && lease.name === 'index') throw unreleased
        if (revision === 0 && lease.name === 'file') finishedOld.resolve()
      },
    })
    const file = await attempt.acquire(resource('file'))
    const index = await attempt.acquire(resource('index'))
    assert.notEqual(revision, 0, 'the late old index cannot reach its builder')
    return {
      async read(gate) {
        gate?.entered.resolve()
        if (gate) await gate.leave.promise
        assert.equal(file.alive, true)
        assert.equal(index.alive, true)
        return `${revision}:${file.name}/${index.name}`
      },
    }
  })
  await startedSecond[0].promise
  const next = overlay('newer')
  await startedSecond[1].promise
  let foreignRan = false
  await assert.rejects(
    attempts[1].acquire({
      acquire() {
        foreignRan = true
      },
      release() {},
    }),
    /scope is closed/,
  )
  assert.equal(foreignRan, false)
  allowSecond[1].resolve()
  await runtime.settle()
  assert.deepEqual(await read(), { kind: 'value', value: '1:file/index' })
  allowSecond[0].resolve()
  await finishedOld.promise
  assert.deepEqual(released, [
    [0, 'index'],
    [0, 'file'],
  ])
  assert.equal(runtime.inspect().cleanupFailures[0].error, unreleased)
  const gate = { entered: Promise.withResolvers(), leave: Promise.withResolvers() }
  const held = read(gate)
  await gate.entered.promise
  await runtime.dispose(next)
  await runtime.settle()
  assert.deepEqual(await read(), { kind: 'value', value: '2:file/index' })
  assert.deepEqual(released, [
    [0, 'index'],
    [0, 'file'],
  ])
  gate.leave.resolve()
  assert.deepEqual(await held, { kind: 'value', value: '1:file/index' })
  await Promise.all([runtime.dispose(derived), runtime.dispose(base)])
  const trace = runtime.takeReactiveTrace()
  const tickets = (draft, action) =>
    trace
      .filter((event) => event.kind === 'lease' && event.draft === draft && event.action === action)
      .map(({ ticket }) => ticket)
  assert.deepEqual(tickets(0, 'start'), [0, 1])
  assert.deepEqual(tickets(0, 'prepared'), [0])
  assert.deepEqual(tickets(0, 'claim'), [1, 0])
  assert.deepEqual(tickets(0, 'leaked'), [1])
  assert.deepEqual(tickets(0, 'released'), [0])
  assert.deepEqual(tickets(1, 'prepared'), [0, 1])
  assert.deepEqual(tickets(1, 'released'), [1, 0])
  assert.deepEqual(tickets(2, 'released'), [1, 0])
  const lastAck = trace.findLastIndex(({ kind, draft }) => kind === 'ack' && draft === 1)
  const firstClaim = trace.findIndex(
    ({ kind, draft, action }) => kind === 'lease' && draft === 1 && action === 'claim',
  )
  assert.ok(lastAck < firstClaim)
})

test('a draft budget resets by revision and refusing its next lease preserves the prior output', async () => {
  const starts = []
  const { runtime, base, derived, overlay, read } = loaded(async ({ revision }, attempt) => {
    const driver = (id) => ({
      acquire() {
        starts.push([revision, id])
        return id
      },
      release() {},
    })
    const a = await attempt.acquire(driver(0))
    const b = await attempt.acquire(driver(1))
    const c = await attempt.acquire(driver(2))
    if (revision === 1) await assert.rejects(attempt.acquire(driver(3)), /exceeded its lease limit/)
    return {
      async read() {
        return `${revision}:${a}${b}${c}`
      },
    }
  }, 3)
  await runtime.settle()
  assert.deepEqual(await read(), { kind: 'value', value: '0:012' })
  const next = overlay('overbudget')
  await runtime.settle()
  const failed = runtime.inspect().instances.find(({ component }) => component === 'derived')
  assert.equal(failed.derivationFailures[0].revision, 1)
  assert.match(failed.derivationFailures[0].error.message, /exceeded its lease limit/)
  assert.deepEqual(await read(), { kind: 'value', value: '0:012' })
  await runtime.dispose(next)
  await runtime.settle()
  assert.deepEqual(await read(), { kind: 'value', value: '2:012' })
  assert.deepEqual(
    starts,
    [0, 1, 2].flatMap((revision) => [0, 1, 2].map((id) => [revision, id])),
  )
  await Promise.all([runtime.dispose(derived), runtime.dispose(base)])
})

test('a builder returning with an admitted detached acquisition drains before refusing publication', async () => {
  const started = Promise.withResolvers()
  const returned = Promise.withResolvers()
  const raw = Promise.withResolvers()
  const released = []
  const { runtime, base, derived, read } = loaded(async (_input, attempt) => {
    await attempt.acquire({
      acquire() {
        return 'first'
      },
      release(lease) {
        released.push(lease)
      },
    })
    void attempt.acquire({
      acquire() {
        started.resolve()
        return raw.promise
      },
      release(lease) {
        released.push(lease)
      },
    })
    await started.promise
    returned.resolve()
    return {
      async read() {
        return 'invalid incomplete publication'
      },
    }
  })
  await returned.promise
  let settled = false
  const settlement = runtime.settle().then(() => {
    settled = true
  })
  await new Promise((resolve) => setImmediate(resolve))
  assert.equal(settled, false)
  await assert.rejects(read(), /No current derivation/)
  raw.resolve('detached')
  await settlement
  await assert.rejects(read(), /No current derivation/)
  await Promise.all([runtime.dispose(derived), runtime.dispose(base)])
  assert.deepEqual(released, ['detached', 'first'])
  const phases = runtime.takeReactiveTrace().filter(({ kind }) => kind === 'lease')
  assert.deepEqual(
    phases.filter(({ action }) => action === 'prepared').map(({ ticket }) => ticket),
    [0],
  )
})

test('reactive types require exact observed phase grants and async operational outputs', () => {
  const program = ts.createProgram([fileURLToPath(new URL('./reactive.types.ts', import.meta.url))], {
    module: ts.ModuleKind.NodeNext,
    target: ts.ScriptTarget.ES2022,
    noEmit: true,
    strict: true,
    skipLibCheck: true,
  })
  assert.deepEqual(
    ts
      .getPreEmitDiagnostics(program)
      .map(({ messageText }) => ts.flattenDiagnosticMessageText(messageText, '\n')),
    [],
  )
})

function groupedComponents(onVector) {
  const Prompts = defineService('prompts', { prompt: priorityRegister() })
  const Mode = defineService('mode', { mode: priorityRegister() })
  const Read = select(Prompts, { invoke: ['prompt'] })
  const SecondRead = select(Prompts, { invoke: ['prompt'] })
  const Output = defineService('response', { read: operation() })
  const Gate = defineService('close wave', { signal: operation() })
  const Providers = defineComponent({ name: 'sources', exports: [Prompts, Mode] }, (ctx) => {
    ctx.provide(Prompts)
    ctx.provide(Mode)
    ctx.use(Prompts).prompt(['target'], { value: 'default' })
    ctx.use(Mode).mode({ value: false })
  })
  const Derived = defineComponent(
    { name: 'grouped reader', requires: [Read, Mode, SecondRead], provides: [Output] },
    (ctx) => {
      const key = ['target']
      const inputs = [
        { service: Read, member: 'prompt', keys: [key] },
        { service: Mode, member: 'mode', keys: [] },
        { service: SecondRead, member: 'prompt', keys: [['target']] },
      ]
      ctx.derive(inputs, Output, ({ revision, observations }) => {
        assert.ok(Object.isFrozen(observations))
        assert.ok(observations.every(Object.isFrozen))
        onVector({ revision, values: observations.map(({ value }) => value) })
        return {
          async read() {
            return observations
          },
        }
      })
      key[0] = 'neighbor'
      inputs.splice(0, inputs.length)
    },
  )
  const Together = defineComponent({ name: 'both changes', requires: [Prompts, Mode] }, (ctx) => {
    ctx.use(Prompts).prompt(['target'], { value: 'update', priority: 1 })
    ctx.use(Mode).mode({ value: true, priority: 1 })
  })
  const Neighbor = defineComponent({ name: 'other key', requires: [Prompts] }, (ctx) => {
    ctx.use(Prompts).prompt(['neighbor'], { value: 'ineligible', priority: 50 })
  })
  const Trigger = defineComponent({ name: 'trigger', exports: [Gate] }, (ctx) =>
    ctx.provide(Gate, { signal() {} }),
  )
  const First = defineComponent({ name: 'first peer', requires: [Prompts, Gate] }, (ctx) => {
    ctx.use(Prompts).prompt(['target'], { value: 'peer', priority: 2 })
  })
  const Second = defineComponent({ name: 'second peer', requires: [Mode, Gate] }, (ctx) => {
    ctx.use(Mode).mode({ value: true, priority: 2 })
  })
  return { Providers, Derived, Together, Neighbor, Trigger, First, Second }
}

test('one grouped revision observes all affected coordinates across atomic publish and close', async () => {
  const builds = []
  const { Providers, Derived, Together, Neighbor, Trigger, First, Second } = groupedComponents(
    (vector) => builds.push(vector),
  )
  const runtime = createLifecycleRuntime({
    roots: [Providers, Derived, Together, Neighbor, Trigger, First, Second],
    traceChronological: true,
  })
  const providers = runtime.install(Providers, undefined)
  const derived = runtime.install(Derived, undefined)
  await runtime.settle()
  const both = runtime.install(Together, undefined)
  await runtime.settle()
  const neighbor = runtime.install(Neighbor, undefined)
  await runtime.settle()
  assert.equal(builds.length, 2)
  const trigger = runtime.install(Trigger, undefined)
  const first = runtime.install(First, undefined)
  await runtime.settle()
  const second = runtime.install(Second, undefined)
  await runtime.settle()
  await runtime.dispose(trigger)
  await runtime.settle()
  await runtime.dispose(both)
  await runtime.settle()
  assert.deepEqual(builds, [
    { revision: 0, values: ['default', false, 'default'] },
    { revision: 1, values: ['update', true, 'update'] },
    { revision: 2, values: ['peer', true, 'peer'] },
    { revision: 3, values: ['peer', true, 'peer'] },
    { revision: 4, values: ['update', true, 'update'] },
    { revision: 5, values: ['default', false, 'default'] },
  ])
  const raw = runtime.takeLifecycleTrace()
  const intent = raw.find((event) => event.kind === 'provide' && event.derive).derive
  assert.equal(intent.sources.length, 3)
  assert.equal(intent.sources[0].position, intent.sources[2].position)
  assert.equal(intent.sources[0].service, intent.sources[2].service)
  assert.notEqual(intent.sources[0].authority.projection, intent.sources[2].authority.projection)
  const receipts = runtime.takeReactiveTrace()
  const session = receipts.find(({ kind }) => kind === 'watch-group')
  assert.equal(session.watch, intent.watch)
  assert.deepEqual(
    session.sources,
    intent.sources.map(({ service, provider }) => ({ service, provider })),
  )
  const revisions = receipts.filter(({ kind }) => kind === 'revision-group')
  assert.deepEqual(
    revisions.map(({ revision }) => revision),
    [1, 2, 3, 4, 5],
  )
  assert.deepEqual(revisions[0].tokens, revisions[3].tokens)
  assert.deepEqual(session.tokens, revisions[4].tokens)
  assert.deepEqual(revisions[2].tokens[0], revisions[2].tokens[2])
  assert.ok(
    receipts.every(({ kind, observations }) => kind !== 'attempt' || observations === undefined),
  )
  const chronological = runtime.takeChronologicalTrace()
  const sweep = chronological.findIndex(
    ({ kind, action, generations }) =>
      kind === 'visibility-cut' && action === 'close' && generations.length === 2,
  )
  assert.ok(sweep > 0)
  assert.deepEqual(
    chronological.slice(sweep + 1, sweep + 3).map(({ kind, event }) => event?.kind ?? kind),
    ['revision-group', 'visibility-end'],
  )
  const change = chronological[sweep + 1].event
  assert.deepEqual(change.tokens, revisions[3].tokens)
  const attempt = chronological.find(
    ({ event }) => event?.kind === 'attempt' && event.revision === change.revision,
  ).event
  assert.deepEqual(attempt.observations, [
    { kind: 'value', value: '"update"' },
    { kind: 'value', value: 'true' },
    { kind: 'value', value: '"update"' },
  ])
  await Promise.all(
    [neighbor, first, second, derived, providers].map((handle) => runtime.dispose(handle)),
  )
})

test('standalone trace drains retain group provenance independently and invalid grouping opens no watch', async () => {
  const { Providers, Derived } = groupedComponents(() => {})
  for (const flag of ['traceLifecycle', 'traceReactive']) {
    const runtime = createLifecycleRuntime({ roots: [Providers, Derived], [flag]: true })
    const sources = runtime.install(Providers, undefined)
    const target = runtime.install(Derived, undefined)
    await runtime.settle()
    const physical = runtime
      .takeLifecycleTrace()
      .find((event) => event.kind === 'provide' && event.derive)
    const group = runtime.takeReactiveTrace().find(({ kind }) => kind === 'watch-group')
    if (flag === 'traceLifecycle') {
      assert.equal(group, undefined)
      assert.equal(physical.derive.sources.length, 3)
      assert.equal(physical.derive.sources[0].position, physical.derive.sources[2].position)
    } else {
      assert.equal(physical, undefined)
      const [first, other, repeated] = group.sources
      assert.notEqual(first.service, other.service)
      assert.deepEqual(first, repeated)
    }
    assert.deepEqual(runtime.takeChronologicalTrace(), [])
    await Promise.all([target, sources].map((handle) => runtime.dispose(handle)))
  }

  const Data = defineService('projections', { value: priorityRegister() })
  const Allowed = select(Data, { invoke: ['value'] })
  const Unlisted = select(Data, { invoke: ['value'] })
  const Output = defineService('blocked output', { read: operation() })
  const Source = defineComponent({ name: 'source', exports: [Data] }, (ctx) => ctx.provide(Data))
  const valid = { service: Allowed, member: 'value', keys: [] }
  let effects = 0
  const invalid = [
    [valid, { ...valid, service: Unlisted }],
    [
      valid,
      {
        ...valid,
        get keys() {
          effects++
          return []
        },
      },
    ],
    [],
  ]
  const Bad = invalid.map((coordinates, i) =>
    defineComponent({ name: `bad group ${i}`, requires: [Allowed], provides: [Output] }, (ctx) => {
      ctx.derive(coordinates, Output, () => {
        effects++
        return { async read() {} }
      })
    }),
  )
  const runtime = createLifecycleRuntime({ roots: [Source, ...Bad], traceChronological: true })
  const handles = [Source, ...Bad].map((component) => runtime.install(component, undefined))
  await runtime.settle()
  assert.deepEqual(
    runtime.inspect().instances.map(({ phase }) => phase),
    ['active', 'failed', 'failed', 'failed'],
  )
  assert.equal(effects, 0)
  assert.ok(
    runtime
      .takeChronologicalTrace()
      .every(({ event }) => !event?.derive && event?.kind !== 'watch-group'),
  )
  await Promise.all(handles.map((handle) => runtime.dispose(handle)))
})

test('drainRetired waits old draft acknowledgement and release while settle serves new traffic', async () => {
  const releaseStarted = Promise.withResolvers()
  const allowRelease = Promise.withResolvers()
  const { runtime, base, derived, overlay, read } = loaded(async ({ revision }, attempt) => {
    const version = await attempt.acquire({
      acquire: () => revision,
      async release(value) {
        if (value === 0) {
          releaseStarted.resolve()
          await allowRelease.promise
        }
      },
    })
    return {
      async read(gate) {
        gate.entered.resolve()
        await gate.leave.promise
        return version
      },
    }
  })
  const newGate = () => ({ entered: Promise.withResolvers(), leave: Promise.withResolvers() })
  await runtime.settle()
  const oldGate = newGate()
  const old = read(oldGate)
  await oldGate.entered.promise
  await runtime.drainRetired()

  const next = overlay('newest')
  await runtime.settle()
  let drained = false
  const retiring = runtime.drainRetired().then(() => {
    drained = true
  })
  const currentGate = newGate()
  const current = read(currentGate)
  await currentGate.entered.promise
  assert.equal(drained, false)

  oldGate.leave.resolve()
  assert.deepEqual(await old, { kind: 'value', value: 0 })
  await releaseStarted.promise
  assert.equal(drained, false)
  allowRelease.resolve()
  await retiring
  assert.equal(drained, true)
  currentGate.leave.resolve()
  assert.deepEqual(await current, { kind: 'value', value: 1 })
  await Promise.all([derived, next, base].map((handle) => runtime.dispose(handle)))
})
