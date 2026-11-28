import assert from 'node:assert/strict'

const list = (items) => (items.length ? items.join(',') : '-')

function wire(event) {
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
  const results = replay(commands.map(([command]) => command).join('\n') + '\n')
    .trimEnd()
    .split('\n')
    .map(JSON.parse)
  assert.equal(results.length, commands.length)
  for (const [index, [command, accepted]] of commands.entries()) {
    assert.equal(
      results[index].accepted,
      accepted,
      `Invocation replay command ${index + 1}: ${command}`,
    )
  }
  console.log(
    `Rocq invocation replay: ${recorded.length} runtime actions, ${commands.length - recorded.length} refused probes.`,
  )
}
