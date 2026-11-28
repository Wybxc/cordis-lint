import assert from 'node:assert/strict'

const value = (value) => ({ kind: 'value', value })

export async function runScopedBeginEvidence(api) {
  const { callback, createLifecycleRuntime, defineComponent, defineService, local, operation } = api
  const names = {
    router: 'scoped begin router',
    fallback: 'scoped begin catalog fallback',
    preferred: 'scoped begin catalog preferred',
    root: 'scoped begin workspace',
    middle: 'scoped begin section',
    leaf: 'scoped begin reader',
  }
  const routesName = 'scoped begin routes'
  const catalogName = 'scoped begin catalog'
  const searchName = 'scoped begin search'
  const tenantName = 'scoped begin tenant'
  const regionName = 'scoped begin region'
  const Routes = defineService(routesName, { read: callback() })
  const Catalog = defineService(catalogName, { read: operation() })
  const Search = defineService(searchName, { read: operation() })
  const globals = [Routes, Catalog, Search]
  const Tenant = defineService(tenantName, { read: operation() })
  const Region = defineService(regionName, { read: operation() })

  const Router = defineComponent({ name: names.router, exports: [Routes] }, (ctx) => {
    ctx.provide(Routes)
  })
  function provider(name, priority) {
    return defineComponent(
      {
        name,
        exports: [
          { service: Catalog, priority },
          { service: Search, priority },
        ],
      },
      (ctx, label) => {
        ctx.provide(Catalog, { read: () => `${label} catalog` })
        ctx.provide(Search, { read: () => `${label} search` })
      },
    )
  }
  const Fallback = provider(names.fallback, 1)
  const Preferred = provider(names.preferred, 4)
  const Reader = defineComponent(
    { name: names.leaf, requires: [...globals, local(Tenant), local(Region)] },
    (ctx, { key }) => {
      ctx.use(Routes).read(key, (_, scope) => ({
        catalog: scope.use(Catalog).read(),
        search: scope.use(Search).read(),
        tenant: scope.use(Tenant).read(),
        region: scope.use(Region).read(),
      }))
    },
  )
  const Section = defineComponent(
    {
      name: names.middle,
      requires: [...globals, local(Region)],
      provides: [Tenant],
      children: [Reader],
    },
    (ctx, settings) => {
      ctx.provide(Tenant, { read: () => `section ${settings.key}` })
      ctx.spawn(Reader, settings)
    },
  )
  const Workspace = defineComponent(
    { name: names.root, requires: globals, provides: [Tenant, Region], children: [Section] },
    (ctx, settings) => {
      ctx.provide(Tenant, { read: () => `workspace ${settings.key}` })
      ctx.provide(Region, { read: () => settings.region })
      ctx.spawn(Section, settings)
    },
  )
  const rootSlots = { router: 11, fallback: 22, preferred: 33, east: 41, west: 42 }
  const workspaces = [
    { key: 'east', region: 'Shanghai' },
    { key: 'west', region: 'Chengdu' },
  ]
  const live = new Set()
  const runtime = createLifecycleRuntime({
    roots: [Router, Fallback, Preferred, Workspace],
    traceLifecycle: true,
  })
  const host = runtime.bind(Routes)
  function install(component, config, instance) {
    const handle = runtime.install(component, config, { instance })
    live.add(handle)
    return handle
  }
  async function dispose(handle) {
    await runtime.dispose(handle)
    live.delete(handle)
  }
  function checkpoint(backend) {
    const { instances } = runtime.inspect()
    function at(name, scope) {
      const found = instances.find(
        (instance) =>
          instance.component === name && (scope === undefined || instance.scope.at(-1)[1] === scope),
      )
      assert.ok(found, `Missing ${name} in root scope ${scope}.`)
      assert.equal(found.phase, 'active')
      return found
    }

    const router = at(names.router)
    const fallback = at(names.fallback)
    const provider = backend === 'preferred' ? at(names.preferred) : fallback
    const globalBindings = [
      { service: routesName, generation: router.generation },
      { service: catalogName, generation: provider.generation },
      { service: searchName, generation: provider.generation },
    ]
    return {
      router,
      fallback,
      provider,
      sites: workspaces.map(({ key }) => {
        const root = at(names.root, rootSlots[key])
        const middle = at(names.middle, rootSlots[key])
        const leaf = at(names.leaf, rootSlots[key])
        assert.deepEqual(root.scope, [['root', rootSlots[key]]])
        assert.deepEqual(middle.scope, [['spawn', 0], ...root.scope])
        assert.deepEqual(leaf.scope, [['spawn', 0], ...middle.scope])
        assert.equal(middle.parent, root.instance)
        assert.equal(leaf.parent, middle.instance)
        const region = { service: regionName, generation: root.generation }
        assert.deepEqual(root.dependencies, globalBindings)
        assert.deepEqual(middle.dependencies, [...globalBindings, region])
        assert.deepEqual(leaf.dependencies, [
          ...globalBindings,
          { service: tenantName, generation: middle.generation },
          region,
        ])
        return { root, middle, leaf }
      }),
    }
  }
  async function serving(label) {
    for (const { key, region } of workspaces) {
      assert.deepEqual(
        await host.read(key, undefined),
        value({
          catalog: `${label} catalog`,
          search: `${label} search`,
          tenant: `section ${key}`,
          region,
        }),
      )
    }
  }

  try {
    install(Router, undefined, rootSlots.router)
    install(Fallback, 'fallback', rootSlots.fallback)
    const preferred = install(Preferred, 'preferred', rootSlots.preferred)
    const siteHandles = workspaces.map((site) => install(Workspace, site, rootSlots[site.key]))
    await runtime.settle()
    const initial = checkpoint('preferred')
    assert.notEqual(initial.fallback.generation, initial.provider.generation)
    // The upstream begin profile covers this initial publish-only prefix.
    const scopedPrefix = runtime.takeLifecycleTrace()
    await serving('preferred')

    await dispose(preferred)
    await runtime.settle()
    const downgraded = checkpoint('fallback')
    await serving('fallback')

    install(Preferred, 'replacement', rootSlots.preferred)
    await runtime.settle()
    const upgraded = checkpoint('preferred')
    await serving('replacement')
    assert.equal(upgraded.router.generation, initial.router.generation)
    assert.equal(upgraded.fallback.generation, initial.fallback.generation)
    assert.notEqual(upgraded.provider.generation, initial.provider.generation)
    assert.notEqual(upgraded.provider.instance, initial.provider.instance)
    for (const [index, site] of initial.sites.entries()) {
      assert.equal(downgraded.sites[index].root.instance, site.root.instance)
      assert.equal(upgraded.sites[index].root.instance, site.root.instance)
      assert.equal(
        new Set(
          [site, downgraded.sites[index], upgraded.sites[index]].map(({ leaf }) => leaf.generation),
        ).size,
        3,
      )
    }

    await dispose(siteHandles[0])
    assert.deepEqual(await host.read('east', undefined), { kind: 'absent' })
    assert.equal((await host.read('west', undefined)).kind, 'value')
    await dispose(siteHandles[1])
    for (const handle of [...live].reverse()) await dispose(handle)
    assert.deepEqual(runtime.inspect(), { instances: [], cleanupFailures: [] })

    const trace = [...scopedPrefix, ...runtime.takeLifecycleTrace()]
    const replacementPublication = trace.findIndex(
      (event) => event.kind === 'publish' && event.generation === upgraded.provider.generation,
    )
    assert.ok(replacementPublication >= scopedPrefix.length)
    const restarted = trace.slice(replacementPublication + 1).filter((event) => event.kind === 'begin')
    const stable = upgraded.sites.flatMap(({ root, middle, leaf }) => [root, middle, leaf])
    assert.equal(restarted.length, stable.length)
    assert.deepEqual(
      new Set(restarted.map(({ generation }) => generation)),
      new Set(stable.map(({ generation }) => generation)),
    )
    for (const { view } of restarted) {
      assert.equal(
        view.filter(([, generation]) => generation === upgraded.provider.generation).length,
        2,
      )
    }
    return {
      trace,
      scopedPrefix,
      initial,
      downgraded,
      upgraded,
    }
  } finally {
    for (const handle of [...live].reverse()) await dispose(handle)
  }
}

export async function runOptionalInheritedBegin(api, { withFallback = false } = {}) {
  const { createLifecycleRuntime, defineComponent, defineRegistryService } = api
  const Clock = defineRegistryService('optional inherited clock')
  const Trigger = defineRegistryService('optional inherited trigger')
  const Switch = defineRegistryService('optional inherited switch')
  const ClockRoot = defineComponent(
    { name: 'optional clock', exports: [{ service: Clock, priority: 1 }] },
    (ctx) => ctx.provide(Clock),
  )
  const FallbackClock = defineComponent({ name: 'fallback clock', exports: [Clock] }, (ctx) =>
    ctx.provide(Clock),
  )
  const TriggerRoot = defineComponent({ name: 'parent trigger', exports: [Trigger] }, (ctx) => {
    ctx.provide(Trigger)
  })
  const childViews = []
  const Child = defineComponent({ name: 'optional child', optional: [Clock] }, (ctx) => {
    childViews.push(ctx.has(Clock))
  })
  const Parent = defineComponent(
    { name: 'optional parent', requires: [Clock, Trigger], exports: [Switch], children: [Child] },
    (ctx) => {
      ctx.provide(Switch)
      ctx.spawn(Child, undefined)
    },
  )
  let clock
  let retirement
  const Watcher = defineComponent({ name: 'switch watcher', optional: [Switch] }, (ctx) => {
    const signal = ctx.signal
    ctx.acquire({
      acquire() {
        const abort = () => {
          retirement ??= runtime.dispose(clock)
        }
        signal.addEventListener('abort', abort, { once: true })
        return abort
      },
      release(abort) {
        signal.removeEventListener('abort', abort)
      },
    })
  })
  const runtime = createLifecycleRuntime({
    roots: [ClockRoot, FallbackClock, Parent, Watcher, TriggerRoot],
    traceLifecycle: true,
  })
  const live = []
  function install(component) {
    const handle = runtime.install(component, undefined)
    live.push(handle)
    return handle
  }
  try {
    clock = install(ClockRoot)
    const clockGeneration = runtime.inspect().instances[0].generation
    if (withFallback) install(FallbackClock)
    const fallback = runtime.inspect().instances.find(({ component }) => component === 'fallback clock')
    // Parent is scanned before Watcher but waits to activate until Trigger publishes.
    install(Parent)
    install(Watcher)
    install(TriggerRoot)
    assert.ok(retirement, 'The watcher must retire the clock from its activation abort listener.')
    assert.deepEqual(childViews, [false])
    await retirement
    while (live.length) await runtime.dispose(live.pop())
    assert.deepEqual(runtime.inspect(), { instances: [], cleanupFailures: [] })

    const trace = runtime.takeLifecycleTrace()
    const spawn = trace.find(({ kind }) => kind === 'spawn')
    assert.ok(spawn)
    const child = trace.find((event) => event.kind === 'begin' && event.instance === spawn.instance)
    assert.ok(child)
    assert.deepEqual(child.view, [])
    const clockClose = trace.findIndex(
      (event) => event.kind === 'close' && event.generation === clockGeneration,
    )
    const parentClose = trace.findIndex(
      (event) => event.kind === 'close' && event.generation === spawn.generation,
    )
    assert.ok(0 <= clockClose && clockClose < trace.indexOf(child))
    if (withFallback) {
      assert.ok(fallback?.generation !== undefined)
      const fallbackClose = trace.findIndex(
        (event) => event.kind === 'close' && event.generation === fallback.generation,
      )
      assert.ok(
        trace.indexOf(child) < fallbackClose,
        'A different clock remains visible at child Begin.',
      )
    }
    assert.ok(trace.indexOf(child) < parentClose)
    assert.ok(trace[parentClose].generations.includes(child.generation))
    return trace
  } finally {
    while (live.length) await runtime.dispose(live.pop())
  }
}
