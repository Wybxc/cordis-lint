import assert from 'node:assert/strict'

const absent = { kind: 'absent' }
const value = (value) => ({ kind: 'value', value })

function record(runtime) {
  const trace = []
  function checkpoint() {
    trace.push(...runtime.takeLifecycleTrace())
    return { after: trace.length, instances: runtime.inspect().instances }
  }
  return { trace, checkpoint }
}

function eventIndex(trace, kind, generation) {
  const index = trace.findIndex((event) => event.kind === kind && event.generation === generation)
  assert.ok(index >= 0, `Missing ${kind} for generation ${generation}.`)
  return index
}

async function leafRoot(api) {
  const { callback, createLifecycleRuntime, defineComponent, defineService } = api
  const First = defineService('retiring leaf first', { read: callback() })
  const Second = defineService('retiring leaf second', { read: callback() })
  let version = 0
  const Leaf = defineComponent({ name: 'retiring leaf', exports: [First, Second] }, (ctx, label) => {
    const generation = `${label}-${++version}`
    ctx.provide(First)
    ctx.provide(Second)
    ctx.use(First).read(() => `${generation}:first`)
    ctx.use(Second).read(() => `${generation}:second`)
  })
  const runtime = createLifecycleRuntime({ roots: [Leaf], traceLifecycle: true })
  const { trace, checkpoint } = record(runtime)
  const first = runtime.bind(First)
  const second = runtime.bind(Second)
  const slot = 71

  async function serving(label) {
    assert.deepEqual(await first.read(undefined), label ? value(`${label}:first`) : absent)
    assert.deepEqual(await second.read(undefined), label ? value(`${label}:second`) : absent)
  }

  const leaf = runtime.install(Leaf, 'leaf', { instance: slot })
  let replacement
  try {
    await runtime.settle()
    await serving('leaf-1')
    const initial = checkpoint()
    const [before] = initial.instances
    const restarting = runtime.restart(leaf)
    const restartPending = checkpoint()
    assert.equal(restartPending.instances[0].phase, 'draining')
    assert.throws(() => runtime.install(Leaf, 'premature', { instance: slot }), /already live/)
    await serving()
    await restarting
    await serving('leaf-2')
    const restarted = checkpoint()
    const [after] = restarted.instances
    assert.equal(after.instance, before.instance)
    assert.deepEqual(after.scope, before.scope)
    assert.notEqual(after.generation, before.generation)

    const disposing = runtime.dispose(leaf)
    const disposePending = checkpoint()
    assert.equal(disposePending.instances[0].phase, 'draining')
    assert.throws(() => runtime.install(Leaf, 'premature', { instance: slot }), /already live/)
    await serving()
    await disposing
    const disposed = checkpoint()
    assert.deepEqual(disposed.instances, [])

    replacement = runtime.install(Leaf, 'reused', { instance: slot })
    await runtime.settle()
    await serving('reused-3')
    const reused = checkpoint()
    const [next] = reused.instances
    assert.notEqual(next.instance, before.instance)
    assert.deepEqual(next.scope, [['root', slot]])
    assert.equal(new Set([before.generation, after.generation, next.generation]).size, 3)
    await runtime.dispose(replacement)
    await serving()
    const finished = checkpoint()
    assert.deepEqual(runtime.inspect(), { instances: [], cleanupFailures: [] })

    const services = trace
      .filter((event) => event.kind === 'provide' && event.generation === before.generation)
      .map(({ service }) => service)
    assert.equal(new Set(services).size, 2)
    for (const { generation } of [before, after, next]) {
      assert.deepEqual(
        trace
          .filter((event) => event.kind === 'provide' && event.generation === generation)
          .map(({ service }) => service),
        services,
      )
      assert.ok(eventIndex(trace, 'close', generation) < eventIndex(trace, 'finish', generation))
    }
    return {
      trace,
      slot,
      services,
      checkpoints: { initial, restartPending, restarted, disposePending, disposed, reused, finished },
    }
  } finally {
    if (replacement) await runtime.dispose(replacement)
    await runtime.dispose(leaf)
  }
}

async function heldDependent(api) {
  const { callback, createLifecycleRuntime, defineComponent, defineService, operation } = api
  const First = defineService('held first service', { read: operation() })
  const Second = defineService('held second service', { read: operation() })
  const Read = defineService('held dependent route', { read: callback() })
  const entered = Promise.withResolvers()
  const resume = Promise.withResolvers()
  const released = []

  function lease(ctx, name) {
    return ctx.acquire({
      acquire: () => ({ open: true }),
      release(resource) {
        resource.open = false
        released.push(name)
      },
    })
  }

  const Provider = defineComponent({ name: 'held provider', exports: [First, Second] }, (ctx) => {
    const state = lease(ctx, 'provider')
    function read(label) {
      assert.equal(state.open, true)
      return label
    }
    ctx.provide(First, { read: () => read('first') })
    ctx.provide(Second, { read: () => read('second') })
  })
  const Consumer = defineComponent(
    { name: 'held consumer', requires: [First, Second], exports: [Read] },
    (ctx) => {
      const state = lease(ctx, 'consumer')
      ctx.provide(Read)
      ctx.use(Read).read(async (_, scope) => {
        function read() {
          assert.equal(state.open, true)
          return [scope.use(First).read(), scope.use(Second).read()]
        }
        const before = read()
        entered.resolve(before)
        await resume.promise
        return { before, after: read() }
      })
    },
  )
  const runtime = createLifecycleRuntime({ roots: [Provider, Consumer], traceLifecycle: true })
  const { trace, checkpoint } = record(runtime)
  const host = runtime.bind(Read)
  const providerHandle = runtime.install(Provider, undefined)
  const consumerHandle = runtime.install(Consumer, undefined)
  const expected = ['first', 'second']
  let request
  let retiring

  try {
    await runtime.settle()
    const initial = checkpoint()
    const [provider, consumer] = initial.instances
    assert.deepEqual(
      consumer.dependencies.map(({ generation }) => generation),
      [provider.generation, provider.generation],
    )
    request = host.read(undefined)
    assert.deepEqual(await Promise.race([entered.promise, request]), expected)
    const pinned = checkpoint()
    assert.equal(pinned.instances[0].callsAndDependents, 2)

    retiring = runtime.dispose(providerHandle)
    const draining = checkpoint()
    assert.deepEqual(
      draining.instances.map(({ phase }) => phase),
      ['draining', 'draining'],
    )
    assert.deepEqual(await host.read(undefined), absent)
    assert.deepEqual(released, [])

    resume.resolve()
    assert.deepEqual(await request, value({ before: expected, after: expected }))
    await retiring
    const drained = checkpoint()
    assert.deepEqual(released, ['consumer', 'provider'])
    assert.deepEqual(
      drained.instances.map(({ phase }) => phase),
      ['waiting'],
    )
    await runtime.dispose(consumerHandle)
    const finished = checkpoint()
    assert.deepEqual(runtime.inspect(), { instances: [], cleanupFailures: [] })

    const heldCall = trace.find((event) => event.kind === 'call' && event.owner === consumer.generation)
    assert.ok(heldCall)
    assert.equal(heldCall.pins.filter((generation) => generation === provider.generation).length, 1)
    const ack = trace.findIndex(({ kind, call }) => kind === 'ack' && call === heldCall.call)
    assert.ok(
      eventIndex(trace, 'close', provider.generation) < eventIndex(trace, 'close', consumer.generation),
    )
    assert.ok(eventIndex(trace, 'close', consumer.generation) < ack)
    assert.ok(ack < eventIndex(trace, 'finish', consumer.generation))
    assert.ok(
      eventIndex(trace, 'finish', consumer.generation) <
        eventIndex(trace, 'clean', provider.generation),
    )
    return {
      trace,
      provider,
      consumer,
      heldCall,
      checkpoints: { initial, pinned, draining, drained, finished },
    }
  } finally {
    resume.resolve()
    try {
      await Promise.allSettled([request, retiring])
    } finally {
      await runtime.dispose(consumerHandle)
      await runtime.dispose(providerHandle)
    }
  }
}

async function nestedRetirement(api) {
  const { callback, createLifecycleRuntime, defineComponent, defineService, local, operation } = api
  const RootState = defineService('nested retirement root state', { read: operation() })
  const BranchState = defineService('nested retirement branch state', { read: operation() })
  const Read = defineService('nested retirement reader', { read: callback() })
  const Leaf = defineComponent(
    {
      name: 'nested retirement leaf',
      requires: [local(RootState), local(BranchState)],
      exports: [Read],
    },
    (ctx) => {
      ctx.provide(Read)
      ctx.use(Read).read((_, scope) => [scope.use(RootState).read(), scope.use(BranchState).read()])
    },
  )
  const Branch = defineComponent(
    {
      name: 'nested retirement branch',
      requires: [local(RootState)],
      provides: [BranchState],
      children: [Leaf],
    },
    (ctx) => {
      ctx.provide(BranchState, { read: () => 'branch' })
      ctx.spawn(Leaf, undefined)
    },
  )
  const Root = defineComponent(
    { name: 'nested retirement root', provides: [RootState], children: [Branch] },
    (ctx) => {
      ctx.provide(RootState, { read: () => 'root' })
      ctx.spawn(Branch, undefined)
    },
  )
  const runtime = createLifecycleRuntime({ roots: [Root], traceLifecycle: true })
  const { trace, checkpoint } = record(runtime)
  const host = runtime.bind(Read)
  const rootHandle = runtime.install(Root, undefined)

  try {
    await runtime.settle()
    assert.deepEqual(await host.read(undefined), value(['root', 'branch']))
    const initial = checkpoint()
    const [root, branch, leaf] = initial.instances
    assert.equal(branch.parent, root.instance)
    assert.equal(leaf.parent, branch.instance)
    assert.deepEqual(
      leaf.dependencies.map(({ generation }) => generation),
      [root.generation, branch.generation],
    )

    const retiring = runtime.dispose(rootHandle)
    const draining = checkpoint()
    assert.deepEqual(
      draining.instances.map(({ phase }) => phase),
      ['draining', 'draining', 'draining'],
    )
    assert.deepEqual(await host.read(undefined), absent)
    await retiring
    const finished = checkpoint()
    assert.deepEqual(runtime.inspect(), { instances: [], cleanupFailures: [] })
    const firstClose = eventIndex(trace, 'close', root.generation)
    assert.deepEqual(trace[firstClose].generations, [
      root.generation,
      branch.generation,
      leaf.generation,
    ])
    assert.deepEqual(
      trace.filter(({ kind }) => kind === 'finish').map(({ generation }) => generation),
      [leaf.generation, branch.generation, root.generation],
    )
    return { trace, firstClose, root, branch, leaf, checkpoints: { initial, draining, finished } }
  } finally {
    await runtime.dispose(rootHandle)
  }
}

export async function runScopedRetirementEvidence(api) {
  const leaf = await leafRoot(api)
  const held = await heldDependent(api)
  const nested = await nestedRetirement(api)
  return { leaf, held, nested }
}
