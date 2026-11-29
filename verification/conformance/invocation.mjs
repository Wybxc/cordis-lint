import assert from 'node:assert/strict'

const list = (items) => (items.length ? items.join(',') : '-')

export function wire(event) {
  const { kind, invocation, ticket } = event
  switch (kind) {
    case 'publish':
    case 'close':
      return `${kind} ${event.generation}`
    case 'dispose':
      return `${kind} ${event.generation} ${Number(event.baseReady)}`
    case 'admit':
      return `${kind} ${invocation} ${event.owner} ${event.registry} ${list(event.providers.map(([service, generation]) => `${service}:${generation}`))} ${list(event.ancestors)} ${list(event.resources)}`
    case 'call-start':
      return `${kind} ${invocation} ${ticket} ${event.provider.join(' ')}`
    case 'reserve':
      return `${kind} ${invocation} ${event.resource} ${ticket}`
    case 'claim':
      return `${kind} ${invocation} ${ticket} ${event.reason}`
    case 'signal':
    case 'body-end':
    case 'ack':
      return `${kind} ${invocation}`
    default:
      return `${kind} ${invocation} ${ticket}`
  }
}

export function assertReplay(replay, commands, label = 'Invocation') {
  const results = replay(commands.map(([command]) => command).join('\n') + '\n')
    .trimEnd()
    .split('\n')
    .map(JSON.parse)
  assert.equal(results.length, commands.length)
  for (const [index, [command, accepted]] of commands.entries()) {
    assert.equal(results[index].accepted, accepted, `${label} replay command ${index + 1}: ${command}`)
  }
}

/** Replay actual emitted ownership actions together with refused variants of the
 * same trace. The replay consumes observed dispatch and teardown facts. */
export async function verifyInvocationRuntime(api, replay) {
  const Routes = api.defineRegistryService('routes')
  const Events = api.defineRegistryService('events')
  const Database = api.defineOperationalService('db', ['wait', 'read'])
  const Temporary = api.defineOperationalService('request file', ['read'])
  const body = Promise.withResolvers()
  const work = Promise.withResolvers()
  const lateAcquire = Promise.withResolvers()
  const ready = Promise.withResolvers()
  const compensation = Promise.withResolvers()
  const lifetime = []
  const registries = api.defineComponent(
    { name: 'registry host', exports: [Routes, Events] },
    (ctx) => {
      ctx.provide(Routes)
      ctx.provide(Events)
    },
  )
  const provider = api.defineComponent({ name: 'database', exports: [Database] }, (ctx) => {
    const state = ctx.acquire({
      acquire: () => ({ open: true }),
      release: (state) => {
        state.open = false
        lifetime.push('database closed')
      },
    })
    ctx.provide(Database, {
      read: () => {
        assert.equal(state.open, true)
        return 'database'
      },
      async wait() {
        await work.promise
        assert.equal(state.open, true)
      },
    })
  })
  const child = api.defineComponent(
    {
      name: 'client',
      requires: [Routes, Database, Events],
      resources: [Temporary],
    },
    (ctx) => {
      ctx.use(Events).register('echo', (value) => value)
      ctx.use(Routes).register('normal', async (_, scope) => {
        const resource = await scope.acquire(Temporary, {
          acquire: async () => ({ read: () => 'temporary' }),
          release: () => {
            lifetime.push('normal release')
          },
        })
        const database = scope.use(Database).read()
        const response = await scope.dispatch(Events, 'echo', `${database},${resource.read()}`)
        assert.equal(response.kind, 'value')
        return response.value
      })
      ctx.use(Routes).register('held', async (_, scope) => {
        void scope.use(Database).wait()
        void scope.acquire(Temporary, {
          acquire: async () => lateAcquire.promise,
          release: () => {
            lifetime.push('late release')
            compensation.resolve()
          },
        })
        ready.resolve()
        await body.promise
      })
      ctx.use(Routes).register('refused-resource', async (_, scope) => {
        await scope.acquire(Temporary, {
          acquire: async () => {
            throw new Error('acquire failed')
          },
          release: () => assert.fail('nothing was acquired'),
        })
      })
      ctx.use(Routes).register('leaked-resource', async (_, scope) => {
        await scope.acquire(Temporary, {
          acquire: async () => ({}),
          release: () => {
            throw new Error('release failed')
          },
        })
      })
    },
  )
  const parent = api.defineComponent(
    {
      name: 'parent',
      requires: [Routes, Database, Events],
      children: [child],
    },
    (ctx) => ctx.spawn(child, undefined),
  )
  const failed = api.defineComponent({ name: 'unpublished failure' }, () => {
    throw new Error('no published episode')
  })
  const runtime = api.createLifecycleRuntime({
    roots: [registries, provider, parent, failed],
    traceInvocations: true,
    traceLifecycle: true,
  })
  const registry = runtime.install(registries, undefined)
  const database = runtime.install(provider, undefined)
  const owner = runtime.install(parent, undefined)
  const failedInstance = runtime.install(failed, undefined)
  await runtime.settle()
  const providerGeneration = runtime
    .inspect()
    .instances.find(({ component }) => component === 'database').generation
  assert.deepEqual(await runtime.dispatch(Routes, 'normal', undefined), {
    kind: 'value',
    value: 'database,temporary',
  })
  await assert.rejects(runtime.dispatch(Routes, 'refused-resource', undefined), /acquire failed/)
  await assert.rejects(runtime.dispatch(Routes, 'leaked-resource', undefined), AggregateError)
  const recorded = [...runtime.takeInvocationTrace()]
  assert.equal(recorded.filter(({ kind }) => kind === 'publish').length, 4)
  assert.equal(recorded.filter(({ kind }) => kind === 'refused').length, 1)
  assert.equal(recorded.filter(({ kind }) => kind === 'leaked').length, 1)
  assert.ok(recorded.some(({ kind, ancestors }) => kind === 'admit' && ancestors.length === 1))

  const abort = new AbortController()
  const pending = runtime.dispatch(Routes, 'held', undefined, { signal: abort.signal })
  const cancelled = assert.rejects(pending, /request cancelled/)
  await ready.promise
  const held = runtime.takeInvocationTrace()
  const admission = held.find(({ kind }) => kind === 'admit')
  recorded.push(...held)
  const retired = runtime.dispose(database)
  abort.abort(new Error('request cancelled'))
  assert.deepEqual(await runtime.dispatch(Routes, 'held', undefined), { kind: 'absent' })
  lateAcquire.resolve({ read: () => assert.fail('late facade escaped') })
  await compensation.promise
  assert.deepEqual(lifetime, ['normal release', 'late release'])
  body.resolve()
  // The body finishes while a prior provider operation is still held.
  await Promise.resolve()
  assert.deepEqual(lifetime, ['normal release', 'late release'])
  work.resolve()
  await cancelled
  await retired
  assert.deepEqual(lifetime, ['normal release', 'late release', 'database closed'])
  await Promise.all([
    runtime.dispose(registry),
    runtime.dispose(owner),
    runtime.dispose(failedInstance),
  ])
  recorded.push(...runtime.takeInvocationTrace())
  assert.deepEqual(runtime.takeInvocationTrace(), [])
  const late = recorded.find(
    ({ kind, invocation }) => kind === 'claim' && invocation === admission.invocation,
  )
  assert.equal(late.reason, 'signal')
  const bodyEnd = recorded.findIndex(
    ({ kind, invocation }) => kind === 'body-end' && invocation === admission.invocation,
  )
  const operationEnd = recorded.findIndex(
    ({ kind, invocation }) => kind === 'operation-finish' && invocation === admission.invocation,
  )
  assert.ok(bodyEnd >= 0 && bodyEnd < operationEnd)

  const commands = []
  const add = (event, accepted) => commands.push([wire(event), accepted])
  let badProvider = false
  let badDriver = false
  for (const event of recorded) {
    if (event.kind === 'call-start' && !badProvider) {
      add({ ...event, provider: [event.provider[0], 9999] }, false)
      badProvider = true
    }
    if (event.kind === 'reserve' && !badDriver) {
      add({ ...event, resource: 9999 }, false)
      badDriver = true
    }
    if (event.kind === 'dispose') add({ ...event, baseReady: false }, false)
    add(event, true)
    if (event.kind === 'close' && event.generation === providerGeneration) {
      add({ kind: 'dispose', generation: event.generation, baseReady: true }, false)
      add({ ...admission, invocation: 9999 }, false)
    }
    if (event.kind === 'body-end' && event.invocation === admission.invocation) {
      add({ kind: 'ack', invocation: event.invocation }, false)
    }
    if (event.kind === 'claim') add(event, false)
  }
  assert.ok(badProvider && badDriver)
  assertReplay(replay, commands)
  console.log(
    `Rocq invocation replay: ${recorded.length} runtime actions, ${commands.length - recorded.length} refused probes.`,
  )
  return [
    { trace: runtime.takeLifecycleTrace(), note: 'legacy scoped registry', checkLocalActions: true },
    { trace: await verifyMulticastRuntime(api, replay), note: 'legacy multicast' },
    { trace: await verifyMixedProtocolRuntime(api, replay), note: 'mixed protocol call holds' },
  ]
}

async function verifyMulticastRuntime(api, replay) {
  const Events = api.defineEventService('multicast')
  const Data = api.defineOperationalService('multicast data', ['read'])
  const Resource = api.defineOperationalService('listener resource', ['read'])
  const finishBodies = Promise.withResolvers()
  const finishCleanup = Promise.withResolvers()
  const turn = () => new Promise((resolve) => setImmediate(resolve))
  const entered = new Set()
  const later = []
  const resourcesRead = []
  const startedCleanup = []
  const instances = new Map()
  let sharedCalls = 0
  let beforeFirstBody
  let retiring
  let disposed = false

  const sharedHandler = () => {
    sharedCalls++
  }
  const provider = api.defineComponent(
    { name: 'multicast provider', exports: [Events, Data] },
    (ctx) => {
      ctx.provide(Events)
      ctx.provide(Data, { read: () => 'captured' })
    },
  )
  const listenerNames = ['listener A', 'listener B']
  const listeners = listenerNames.map((name) =>
    api.defineComponent({ name, requires: [Events, Data], resources: [Resource] }, (ctx) => {
      ctx.use(Events).on('shared', sharedHandler)
      ctx.use(Events).on('work', async (wave, scope) => {
        if (wave === 'later') {
          later.push(name)
          return
        }
        if (entered.size === 0) {
          beforeFirstBody = runtime.takeInvocationTrace()
          retiring = listenerNames.find((other) => other !== name)
          runtime.requestDispose(instances.get(retiring))
        }
        entered.add(name)
        const captured = scope.use(Data).read()
        const resource = await scope.acquire(Resource, {
          acquire: () => ({ read: () => captured }),
          release: () => {
            startedCleanup.push(name)
            if (name === retiring) return finishCleanup.promise
          },
        })
        resourcesRead.push([name, resource.read()])
        await finishBodies.promise
      })
    }),
  )
  const runtime = api.createLifecycleRuntime({
    roots: [provider, ...listeners],
    traceInvocations: true,
    traceLifecycle: true,
  })
  const host = runtime.install(provider, undefined)
  for (const [index, component] of listeners.entries()) {
    instances.set(listenerNames[index], runtime.install(component, undefined))
  }
  await runtime.settle()

  const generations = new Map(
    runtime.inspect().instances.map(({ component, generation }) => [component, generation]),
  )
  const providerGeneration = generations.get('multicast provider')
  assert.deepEqual(await runtime.emit(Events, 'shared', undefined), {
    kind: 'delivered',
    fulfilled: 2,
    rejected: [],
  })
  assert.equal(sharedCalls, 2)
  const recorded = [...runtime.takeInvocationTrace()]

  const overlap = runtime.emit(Events, 'work', 'overlap')
  await turn()
  assert.deepEqual(entered, new Set(listenerNames))
  const retirement = runtime.dispose(instances.get(retiring)).then(() => {
    disposed = true
  })
  assert.equal(beforeFirstBody.length, 2)
  assert.ok(beforeFirstBody.every(({ kind }) => kind === 'admit'))
  assert.deepEqual(
    new Set(beforeFirstBody.map(({ owner }) => owner)),
    new Set(listenerNames.map((name) => generations.get(name))),
  )
  for (const { registry, providers } of beforeFirstBody) {
    assert.equal(registry, providerGeneration)
    assert.ok(providers.some(([, generation]) => generation === providerGeneration))
  }
  recorded.push(...beforeFirstBody)
  assert.equal(disposed, false)
  assert.deepEqual(new Map(resourcesRead), new Map(listenerNames.map((name) => [name, 'captured'])))
  assert.deepEqual(await runtime.emit(Events, 'work', 'later'), {
    kind: 'delivered',
    fulfilled: 1,
    rejected: [],
  })
  assert.deepEqual(
    later,
    listenerNames.filter((name) => name !== retiring),
  )

  finishBodies.resolve()
  await turn()
  assert.ok(startedCleanup.includes(retiring))
  assert.equal(disposed, false)
  finishCleanup.resolve()
  assert.deepEqual(await overlap, { kind: 'delivered', fulfilled: 2, rejected: [] })
  await retirement
  assert.equal(disposed, true)
  assert.deepEqual(await runtime.emit(Events, 'shared', undefined), {
    kind: 'delivered',
    fulfilled: 1,
    rejected: [],
  })
  assert.equal(sharedCalls, 3)
  await runtime.dispose(host)
  recorded.push(...runtime.takeInvocationTrace())

  const retiredGeneration = generations.get(retiring)
  const retiredAdmission = beforeFirstBody.find(({ owner }) => owner === retiredGeneration)
  const retiredInvocation = retiredAdmission.invocation
  const closeIndex = recorded.findIndex(
    ({ kind, generation }) => kind === 'close' && generation === retiredGeneration,
  )
  const retiredCallIndex = recorded.findIndex(
    ({ kind, invocation }) => kind === 'call-start' && invocation === retiredInvocation,
  )
  assert.ok(closeIndex >= 0 && retiredCallIndex > closeIndex)

  const commands = []
  const prematureDispose = wire({ kind: 'dispose', generation: retiredGeneration, baseReady: true })
  for (const event of recorded) {
    commands.push([wire(event), true])
    if (event.kind === 'close' && event.generation === retiredGeneration) {
      commands.push([prematureDispose, false])
      commands.push([wire({ ...retiredAdmission, invocation: 9999 }), false])
    }
    if (event.kind === 'claim' && event.invocation === retiredInvocation) {
      commands.push([prematureDispose, false])
      commands.push([wire({ kind: 'ack', invocation: retiredInvocation }), false])
    }
  }
  assert.equal(commands.length - recorded.length, 4)
  assertReplay(replay, commands)
  console.log(`Rocq multicast invocation replay: ${recorded.length} runtime actions, 4 refused probes.`)
  return runtime.takeLifecycleTrace()
}

async function verifyMixedProtocolRuntime(api, replay) {
  const Workspace = api.defineProtocol('mixed workspace', {
    read: api.operation(),
    changed: api.multicast(),
    render: api.callback(),
    preview: api.callback(),
  })
  const entered = Promise.withResolvers()
  const resume = Promise.withResolvers()
  const observations = []
  let open = false
  const provider = api.defineComponent({ name: 'mixed provider', exports: [Workspace] }, (ctx) => {
    ctx.acquire({
      acquire: () => {
        open = true
      },
      release: () => {
        open = false
      },
    })
    ctx.provide(Workspace, {
      read: () => {
        assert.ok(open)
        return 'captured provider'
      },
    })
  })
  const plugin = api.defineComponent({ name: 'mixed plugin', requires: [Workspace] }, (ctx) => {
    const registration = ctx.use(Workspace)
    registration.preview(['doc', [0, 1n]], () => 'preview')
    registration.changed((payload, scope) => {
      observations.push([payload, scope.use(Workspace).read()])
    })
    registration.render(['doc', [0, 1n]], async (payload, scope) => {
      const workspace = scope.use(Workspace)
      assert.deepEqual(await workspace.changed(payload), {
        kind: 'delivered',
        fulfilled: 1,
        rejected: [],
      })
      entered.resolve()
      await resume.promise
      return workspace.read()
    })
  })
  const runtime = api.createLifecycleRuntime({
    roots: [provider, plugin],
    traceInvocations: true,
    traceLifecycle: true,
  })
  const providerHandle = runtime.install(provider, undefined)
  const pluginHandle = runtime.install(plugin, undefined)
  await runtime.settle()
  const generation = runtime
    .inspect()
    .instances.find(({ component }) => component === 'mixed provider').generation
  const host = runtime.bind(Workspace)
  const key = () => ['doc', [-0, 1n]]
  assert.deepEqual(await host.preview(key(), null), { kind: 'value', value: 'preview' })
  assert.deepEqual(await host.preview(['doc', [0, '1']], null), { kind: 'absent' })
  const request = host.render(key(), 'change')
  assert.equal(await Promise.race([entered.promise, request]), undefined)
  const retire = runtime.dispose(providerHandle)
  assert.deepEqual(await host.render(key(), 'closed'), { kind: 'absent' })
  assert.ok(open)
  resume.resolve()
  assert.deepEqual(await request, { kind: 'value', value: 'captured provider' })
  assert.deepEqual(observations, [['change', 'captured provider']])
  await retire
  assert.equal(open, false)
  await runtime.dispose(pluginHandle)

  const recorded = runtime.takeInvocationTrace()
  const admissions = recorded.filter(({ kind }) => kind === 'admit')
  assert.equal(admissions.length, 3)
  for (const { registry, providers } of admissions) {
    assert.equal(registry, generation)
    assert.ok(providers.some(([, pinned]) => pinned === generation))
  }
  const close = recorded.findIndex((event) => event.kind === 'close' && event.generation === generation)
  const outer = admissions[1].invocation
  const read = recorded.findIndex(
    ({ kind, invocation, provider }, index) =>
      index > close && kind === 'call-start' && invocation === outer && provider[1] === generation,
  )
  assert.ok(close >= 0 && read > close)
  const commands = recorded.flatMap((event, index) => [
    [wire(event), true],
    ...(index === read ? [[wire({ kind: 'dispose', generation, baseReady: true }), false]] : []),
  ])
  assertReplay(replay, commands)
  console.log(`Rocq mixed protocol replay: ${recorded.length} runtime actions, 1 refused probe.`)
  return runtime.takeLifecycleTrace()
}
