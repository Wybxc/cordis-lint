import assert from 'node:assert/strict'

const value = (value) => ({ kind: 'value', value })

function instance(runtime, component) {
  const match = runtime.inspect().instances.find((row) => row.component === component)
  assert.ok(match, `Missing ${component}.`)
  return match
}

function eventIndex(trace, name, predicate) {
  const index = trace.findIndex(predicate)
  assert.ok(index >= 0, `Missing ${name}.`)
  return index
}

export async function runScopedCutEvidence(api) {
  const { callback, createLifecycleRuntime, defineComponent, defineService, operation } = api
  const ParentState = defineService('cut parent state', { read: operation() })
  const ChildRoutes = defineService('cut child routes', { read: callback() })
  const HoldingRoutes = defineService('cut holding routes', { hold: callback() })
  const entered = Promise.withResolvers()
  const resume = Promise.withResolvers()
  const Child = defineComponent(
    { name: 'cut child', exports: [{ service: ChildRoutes, priority: 10 }] },
    (ctx) => {
      ctx.provide(ChildRoutes)
      ctx.use(ChildRoutes).read(() => 'preferred')
    },
  )
  const Parent = defineComponent(
    { name: 'cut parent', children: [Child], exports: [ParentState] },
    (ctx) => {
      ctx.spawn(Child, undefined)
      ctx.provide(ParentState, { read: () => 'pinned parent' })
    },
  )
  const Fallback = defineComponent(
    { name: 'cut fallback', exports: [{ service: ChildRoutes, priority: 1 }] },
    (ctx) => {
      ctx.provide(ChildRoutes)
      ctx.use(ChildRoutes).read(() => 'fallback')
    },
  )
  const Holder = defineComponent(
    { name: 'cut holder', requires: [ParentState], exports: [HoldingRoutes] },
    (ctx) => {
      ctx.provide(HoldingRoutes)
      ctx.use(HoldingRoutes).hold(async (barrier, scope) => {
        if (barrier) {
          barrier.entered.resolve()
          await barrier.resume.promise
        }
        return scope.use(ParentState).read()
      })
    },
  )
  const Probe = defineComponent({ name: 'cut probe', requires: [ChildRoutes] }, () => {})
  const roots = [Fallback, Parent, Holder, Probe]
  const slots = [81, 82, 83, 84]
  const newRuntime = () => createLifecycleRuntime({ roots, traceLifecycle: true })

  // The runtime interns component ordinals in installation order. Align the
  // planned mounts and the parent's declared child across runs by their roles.
  function componentOrdinals(trace, fallbackSlot) {
    const bySlot = new Map(
      trace.filter(({ kind }) => kind === 'root').map(({ root, component }) => [root, component]),
    )
    const ordinals = [fallbackSlot, ...slots.slice(1)].map((slot) => bySlot.get(slot))
    assert.ok(ordinals.every((component) => component !== undefined))
    const { children } = trace.find(
      (event) => event.kind === 'declare' && event.component === ordinals[1],
    )
    assert.equal(children.length, 1)
    return [...ordinals, children[0]]
  }

  function alignAssembly(assembly, fallbackSlot, canonical) {
    const names = componentOrdinals(assembly.trace, fallbackSlot)
    const ids = new Map(names.map((name, index) => [name, canonical[index]]))
    assert.equal(ids.size, canonical.length)
    function id(name) {
      const canonicalId = ids.get(name)
      assert.notEqual(canonicalId, undefined)
      return canonicalId
    }
    const modelTrace = assembly.trace.map((event) => {
      if (event.kind === 'declare') {
        return { ...event, component: id(event.component), children: event.children.map(id) }
      }
      if (event.kind === 'root' || event.kind === 'spawn') {
        return { ...event, component: id(event.component) }
      }
      return event
    })
    return {
      ...assembly,
      modelTrace,
      rootManifest: assembly.rootManifest.map(([root, component]) => [root, id(component)]),
    }
  }

  function quietEndpoint(runtime, prefix, observations) {
    const { instances, cleanupFailures } = runtime.inspect()
    assert.deepEqual(cleanupFailures, [])
    assert.equal(instances.length, 5)
    assert.ok(instances.every(({ phase }) => phase === 'active'))
    const openCalls = new Set()
    for (const { kind, call } of prefix) {
      if (kind === 'call') openCalls.add(call)
      if (kind === 'ack') openCalls.delete(call)
    }
    assert.equal(openCalls.size, 0)
    const rootByInstance = new Map(
      prefix.filter(({ kind }) => kind === 'root').map((event) => [event.instance, event]),
    )
    const rootManifest = instances
      .filter(({ parent }) => parent === undefined)
      .map(({ instance, scope }) => {
        const { root, component } = rootByInstance.get(instance)
        assert.deepEqual(scope, [['root', root]])
        return [root, component]
      })
      .sort(([left], [right]) => left - right)
    assert.equal(rootManifest.length, 4)
    return { settled: prefix.length, rootManifest, instances, observations }
  }

  async function assemble(fallbackSlot) {
    const runtime = newRuntime()
    const handles = []
    try {
      // Assemble the surviving roots with the probe before the holder.
      for (const index of [0, 1, 3, 2]) {
        const slot = index === 0 ? fallbackSlot : slots[index]
        handles.push(runtime.install(roots[index], undefined, { instance: slot }))
      }
      await runtime.settle()
      const route = await runtime.bind(ChildRoutes).read(undefined)
      const parent = await runtime.bind(HoldingRoutes).hold(undefined)
      const prefix = runtime.takeLifecycleTrace()
      const endpoint = quietEndpoint(runtime, prefix, { route, parent })
      const child = instance(runtime, 'cut child')
      const probe = instance(runtime, 'cut probe')
      const fallback = instance(runtime, 'cut fallback')
      const begins = prefix.filter(
        (event) => event.kind === 'begin' && event.instance === probe.instance,
      )
      assert.equal(begins.length, 1)
      assert.deepEqual(probe.dependencies, [
        { service: 'cut child routes', generation: child.generation },
      ])
      assert.ok(!prefix.some(({ kind }) => kind === 'close' || kind === 'request'))
      assert.ok(
        !prefix.some((event) => event.kind === 'route' && event.generation === fallback.generation),
      )
      while (handles.length) await runtime.dispose(handles.pop())
      assert.deepEqual(runtime.inspect(), { instances: [], cleanupFailures: [] })
      return { ...endpoint, trace: [...prefix, ...runtime.takeLifecycleTrace()] }
    } finally {
      while (handles.length) await runtime.dispose(handles.pop())
    }
  }

  const runtime = newRuntime()
  const live = []
  function install(component, slot) {
    const handle = runtime.install(component, undefined, { instance: slot })
    live.push(handle)
    return handle
  }
  const snapshot = () => ({
    fallback: instance(runtime, 'cut fallback'),
    parent: instance(runtime, 'cut parent'),
    child: instance(runtime, 'cut child'),
    holder: instance(runtime, 'cut holder'),
  })
  const read = runtime.bind(ChildRoutes).read
  const hold = runtime.bind(HoldingRoutes).hold
  let holding
  try {
    install(Fallback, slots[0])
    const parent = install(Parent, slots[1])
    install(Holder, slots[2])
    const old = snapshot()
    assert.deepEqual(old.child.scope, [['spawn', 0], ...old.parent.scope])
    assert.deepEqual(await read(undefined), value('preferred'))

    holding = hold({ entered, resume })
    assert.equal(
      await Promise.race([entered.promise.then(() => true), holding.then(() => false)]),
      true,
    )
    const restarted = runtime.restart(parent)
    await new Promise((resolve) => setImmediate(resolve))
    assert.equal(instance(runtime, 'cut parent').phase, 'draining')
    assert.equal(instance(runtime, 'cut holder').phase, 'draining')
    assert.ok(!runtime.inspect().instances.some(({ component }) => component === 'cut child'))

    install(Probe, slots[3])
    const fallbackProbe = instance(runtime, 'cut probe')
    assert.equal(fallbackProbe.phase, 'active')
    assert.deepEqual(fallbackProbe.dependencies, [
      { service: 'cut child routes', generation: old.fallback.generation },
    ])
    assert.deepEqual(await read(undefined), value('fallback'))

    resume.resolve()
    assert.deepEqual(await holding, value('pinned parent'))
    await restarted
    const replacement = snapshot()
    const reboundProbe = instance(runtime, 'cut probe')
    assert.equal(replacement.parent.instance, old.parent.instance)
    assert.notEqual(replacement.parent.generation, old.parent.generation)
    assert.notEqual(replacement.child.instance, old.child.instance)
    assert.deepEqual(replacement.child.scope, old.child.scope)
    assert.equal(reboundProbe.instance, fallbackProbe.instance)
    assert.notEqual(reboundProbe.generation, fallbackProbe.generation)
    assert.deepEqual(reboundProbe.dependencies, [
      { service: 'cut child routes', generation: replacement.child.generation },
    ])
    const observations = { route: await read(undefined), parent: await hold(undefined) }
    assert.deepEqual(observations, { route: value('preferred'), parent: value('pinned parent') })
    const prefix = runtime.takeLifecycleTrace()
    const endpoint = quietEndpoint(runtime, prefix, observations)

    while (live.length) await runtime.dispose(live.pop())
    assert.deepEqual(await read(undefined), { kind: 'absent' })
    assert.deepEqual(runtime.inspect(), { instances: [], cleanupFailures: [] })
    const trace = [...prefix, ...runtime.takeLifecycleTrace()]
    const generation = (kind, id) => (event) => event.kind === kind && event.generation === id
    const holderAdmission = eventIndex(
      trace,
      'held invocation',
      (event) => event.kind === 'call' && event.owner === old.holder.generation,
    )
    const held = trace[holderAdmission]
    assert.deepEqual(new Set(held.pins), new Set([old.holder.generation, old.parent.generation]))
    const parentClose = eventIndex(
      trace,
      'old parent close',
      generation('close', old.parent.generation),
    )
    assert.deepEqual(trace[parentClose].generations, [old.parent.generation, old.child.generation])
    const checkpoints = {
      holderAdmission,
      parentClose,
      childRemoval: eventIndex(
        trace,
        'old child removal',
        (event) => event.kind === 'remove' && event.instance === old.child.instance,
      ),
      fallbackBegin: eventIndex(
        trace,
        'probe fallback begin',
        generation('begin', fallbackProbe.generation),
      ),
      fallbackRoute: eventIndex(
        trace,
        'fallback host route',
        (event) =>
          event.kind === 'route' &&
          event.caller === null &&
          event.generation === old.fallback.generation,
      ),
      holderAck: eventIndex(
        trace,
        'held invocation acknowledgement',
        (event) => event.kind === 'ack' && event.call === held.call,
      ),
      holderFinish: eventIndex(trace, 'old holder finish', generation('finish', old.holder.generation)),
      parentClean: eventIndex(trace, 'old parent clean', generation('clean', old.parent.generation)),
      replacementBegin: eventIndex(
        trace,
        'parent replacement begin',
        generation('begin', replacement.parent.generation),
      ),
      preferredBegin: eventIndex(
        trace,
        'probe preferred begin',
        generation('begin', reboundProbe.generation),
      ),
    }
    const steps = Object.values(checkpoints)
    assert.ok(steps.every((at, index) => index === 0 || steps[index - 1] < at))
    const childProvide = trace.find(generation('provide', old.child.generation))
    assert.ok(childProvide)
    assert.equal(trace[checkpoints.fallbackRoute].service, childProvide.service)
    assert.deepEqual(trace[checkpoints.fallbackBegin].view, [
      [childProvide.service, old.fallback.generation],
    ])
    const hostSelections = trace
      .filter(
        (event) =>
          event.kind === 'route' && event.caller === null && event.service === childProvide.service,
      )
      .map(({ result, generation }) => [result, generation])
    assert.deepEqual(hostSelections, [
      ['value', old.child.generation],
      ['value', old.fallback.generation],
      ['value', replacement.child.generation],
      ['absent', undefined],
    ])
    const changedSlot = 85
    const canonical = componentOrdinals(trace, slots[0])
    const assembled = alignAssembly(await assemble(slots[0]), slots[0], canonical)
    const changed = alignAssembly(await assemble(changedSlot), changedSlot, canonical)
    const declarations = (events) =>
      events
        .filter(({ kind }) => kind === 'declare')
        .sort((left, right) => left.component - right.component)
    const insertionOrder = (events) =>
      events.filter(({ kind }) => kind === 'root').map(({ root }) => root)
    for (const run of [assembled, changed]) {
      assert.deepEqual(declarations(run.modelTrace), declarations(trace))
      assert.deepEqual(run.observations, observations)
    }
    assert.deepEqual(assembled.rootManifest, endpoint.rootManifest)
    assert.notDeepEqual(insertionOrder(assembled.trace), insertionOrder(trace))
    const [[fallbackSlot, fallbackComponent], ...otherRoots] = endpoint.rootManifest
    assert.equal(fallbackSlot, slots[0])
    assert.deepEqual(changed.rootManifest, [...otherRoots, [changedSlot, fallbackComponent]])
    assert.notEqual(
      assembled.instances.find(({ component }) => component === 'cut child').instance,
      replacement.child.instance,
    )
    return {
      ...endpoint,
      static: assembled,
      changed,
      trace,
      old,
      replacement,
      probe: { fallback: fallbackProbe, preferred: reboundProbe },
      checkpoints,
    }
  } finally {
    resume.resolve()
    await holding?.catch(() => {})
    while (live.length) await runtime.dispose(live.pop())
  }
}

export async function runScopedUnbegunChildEvidence(api) {
  const { createLifecycleRuntime, defineComponent, defineService, operation } = api
  const Switch = defineService('unbegun switch', { read: operation() })
  const Trigger = defineService('unbegun trigger', { read: operation() })
  const Fallback = defineComponent({ name: 'unbegun fallback', exports: [Switch] }, (ctx) => {
    ctx.provide(Switch, { read: () => 'fallback' })
  })
  const TriggerRoot = defineComponent({ name: 'unbegun trigger', exports: [Trigger] }, (ctx) => {
    ctx.provide(Trigger, { read: () => 'ready' })
  })
  let begins = 0
  const Child = defineComponent({ name: 'unbegun child' }, () => {
    begins++
  })
  const Parent = defineComponent(
    {
      name: 'unbegun parent',
      requires: [Trigger],
      exports: [{ service: Switch, priority: 1 }],
      children: [Child],
    },
    (ctx) => {
      ctx.spawn(Child, undefined)
      ctx.provide(Switch, { read: () => 'preferred' })
    },
  )
  let parent
  let retirement
  let ancestor
  let child
  const Watcher = defineComponent({ name: 'unbegun watcher', requires: [Switch] }, (ctx) => {
    const signal = ctx.signal
    ctx.acquire({
      acquire() {
        const closeParent = () => {
          if (retirement || !parent) return
          const { instances } = runtime.inspect()
          ancestor = instances.find(({ component }) => component === 'unbegun parent')
          child = instances.find(({ component }) => component === 'unbegun child')
          retirement = runtime.dispose(parent)
        }
        signal.addEventListener('abort', closeParent, { once: true })
        return closeParent
      },
      release(closeParent) {
        signal.removeEventListener('abort', closeParent)
      },
    })
  })
  const runtime = createLifecycleRuntime({
    roots: [Fallback, Parent, Watcher, TriggerRoot],
    traceLifecycle: true,
  })
  const live = []
  function install(component, slot) {
    const handle = runtime.install(component, undefined, { instance: slot })
    live.push(handle)
    return handle
  }

  try {
    install(Fallback, 91)
    // Parent is encountered before Watcher in the scan, but waits for Trigger.
    parent = install(Parent, 92)
    install(Watcher, 93)
    install(TriggerRoot, 94)
    assert.ok(retirement, 'The watcher must dispose the parent from its abort listener.')
    assert.ok(ancestor)
    assert.ok(child)
    assert.equal(ancestor.phase, 'active')
    assert.equal(child.phase, 'waiting')
    assert.equal(child.generation, undefined)
    assert.equal(child.parent, ancestor.instance)
    assert.deepEqual(child.scope, [['spawn', 0], ...ancestor.scope])
    await retirement
    await runtime.settle()
    while (live.length) await runtime.dispose(live.pop())
    assert.deepEqual(runtime.inspect(), { instances: [], cleanupFailures: [] })
    assert.equal(begins, 0)

    const trace = runtime.takeLifecycleTrace()
    const checkpoints = {
      spawn: eventIndex(
        trace,
        'unbegun child spawn',
        (event) =>
          event.kind === 'spawn' &&
          event.generation === ancestor.generation &&
          event.instance === child.instance,
      ),
      ancestorClose: eventIndex(
        trace,
        'ancestor close',
        (event) => event.kind === 'close' && event.generation === ancestor.generation,
      ),
      childRemoval: eventIndex(
        trace,
        'unbegun child removal',
        (event) => event.kind === 'remove' && event.instance === child.instance,
      ),
      ancestorClean: eventIndex(
        trace,
        'ancestor clean',
        (event) => event.kind === 'clean' && event.generation === ancestor.generation,
      ),
    }
    const steps = Object.values(checkpoints)
    assert.ok(steps.every((at, index) => index === 0 || steps[index - 1] < at))
    assert.deepEqual(trace[checkpoints.ancestorClose].generations, [ancestor.generation])
    assert.ok(!trace.some((event) => event.kind === 'begin' && event.instance === child.instance))
    return { trace, ancestor, child, checkpoints }
  } finally {
    while (live.length) await runtime.dispose(live.pop())
  }
}
