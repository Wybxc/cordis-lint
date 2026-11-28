import assert from 'node:assert/strict'
import { mkdtemp, open, readFile, rm } from 'node:fs/promises'
import { tmpdir } from 'node:os'
import { join } from 'node:path'

export async function runStartupIntersection(api) {
  const { callback, createLifecycleRuntime, defineComponent, defineService, local, operation } = api
  const ParentState = defineService('startup intersection parent state', { read: operation() })
  const ChildStatus = defineService('startup intersection child status', { read: callback() })
  const parentName = 'startup intersection parent'
  const childName = 'startup intersection child'
  const faultedName = 'fault before starting'
  const entered = Promise.withResolvers()
  const allowLateLease = Promise.withResolvers()
  const compensating = Promise.withResolvers()
  const allowRelease = Promise.withResolvers()
  const lifetime = []
  const payload = 'late startup lease'
  const failure = new Error('synchronous activation fault after reservation')
  let childSignal
  let observedInParentAbort
  let skippedAcquires = 0
  let skippedReleases = 0
  let faultAcquires = 0
  let faultReleases = 0

  const Child = defineComponent(
    {
      name: childName,
      requires: [local(ParentState)],
      exports: [ChildStatus],
    },
    (ctx) => {
      ctx.provide(ChildStatus)
      ctx.use(ChildStatus).read((_, scope) => scope.use(ParentState).read())
      ctx.start({
        async acquire(signal) {
          childSignal = signal
          signal.addEventListener('abort', () => lifetime.push('child abort'), { once: true })
          entered.resolve()
          await allowLateLease.promise
          const file = await open(filename, 'wx+')
          try {
            await file.writeFile(payload)
            return file
          } catch (error) {
            await file.close()
            throw error
          }
        },
        async release(file) {
          lifetime.push('child compensating')
          compensating.resolve(file)
          await allowRelease.promise
          await file.close()
          lifetime.push('child released')
        },
      })
      ctx.start({
        async acquire() {
          skippedAcquires++
        },
        release() {
          skippedReleases++
        },
      })
    },
  )
  const Parent = defineComponent(
    { name: parentName, provides: [ParentState], children: [Child] },
    (ctx) => {
      function observe() {
        const child = inspect(childName)
        observedInParentAbort = {
          parentPhase: inspect(parentName)?.phase,
          childPhase: child?.phase,
          childSignalAborted: childSignal?.aborted,
        }
        lifetime.push('parent abort')
      }
      ctx.acquire({
        acquire(signal) {
          signal.addEventListener('abort', observe, { once: true })
          return signal
        },
        release(signal) {
          signal.removeEventListener('abort', observe)
          lifetime.push('parent released')
        },
      })
      ctx.provide(ParentState, { read: () => 'live parent' })
      ctx.spawn(Child, undefined)
    },
  )
  const Faulted = defineComponent({ name: faultedName }, (ctx) => {
    ctx.start({
      async acquire() {
        faultAcquires++
      },
      release() {
        faultReleases++
      },
    })
    throw failure
  })
  const runtime = createLifecycleRuntime({ roots: [Parent, Faulted], traceLifecycle: true })
  const inspect = (name) => runtime.inspect().instances.find((instance) => instance.component === name)
  const scratch = await mkdtemp(join(tmpdir(), 'cordis-startup-intersection-'))
  const filename = join(scratch, 'late-lease.txt')
  let mounted
  let retirement
  let faultedHandle

  try {
    mounted = runtime.install(Parent, undefined)
    assert.equal(
      await Promise.race([
        entered.promise.then(() => 'acquiring'),
        runtime.settle().then(() => 'settled'),
      ]),
      'acquiring',
    )
    const parent = inspect(parentName)
    const child = inspect(childName)
    assert.equal(parent.phase, 'active')
    assert.equal(child.phase, 'starting')
    assert.equal(child.parent, parent.instance)
    assert.deepEqual(child.dependencies, [
      { service: 'startup intersection parent state', generation: parent.generation },
    ])
    assert.equal(childSignal.aborted, false)
    const status = runtime.bind(ChildStatus)
    assert.deepEqual(await status.read(undefined), { kind: 'absent' })

    retirement = runtime.dispose(mounted)
    assert.deepEqual(observedInParentAbort, {
      parentPhase: 'draining',
      childPhase: 'draining',
      childSignalAborted: false,
    })
    assert.equal(childSignal.aborted, true)
    assert.deepEqual(lifetime, ['parent abort', 'child abort'])
    assert.deepEqual(await status.read(undefined), { kind: 'absent' })

    allowLateLease.resolve()
    const file = await Promise.race([compensating.promise, retirement.then(() => undefined)])
    assert.ok(file, 'retirement finished before the late lease entered compensation')
    assert.equal(await readFile(filename, 'utf8'), payload)
    assert.ok(file.fd >= 0)
    assert.equal(inspect(childName).phase, 'draining')
    assert.equal(inspect(parentName).phase, 'draining')
    assert.deepEqual(lifetime, ['parent abort', 'child abort', 'child compensating'])

    allowRelease.resolve()
    await retirement
    mounted = undefined
    assert.equal(file.fd, -1)
    assert.deepEqual(lifetime, [
      'parent abort',
      'child abort',
      'child compensating',
      'child released',
      'parent released',
    ])
    assert.deepEqual([skippedAcquires, skippedReleases], [0, 0])
    assert.deepEqual(runtime.inspect(), { instances: [], cleanupFailures: [] })

    faultedHandle = runtime.install(Faulted, undefined)
    await runtime.settle()
    assert.equal(inspect(faultedName).phase, 'failed')
    assert.equal(inspect(faultedName).failure, failure)
    await runtime.dispose(faultedHandle)
    faultedHandle = undefined
    assert.deepEqual([faultAcquires, faultReleases], [0, 0])
    assert.deepEqual(runtime.inspect(), { instances: [], cleanupFailures: [] })

    const trace = runtime.takeLifecycleTrace()
    const closed = trace.find(
      (event) => event.kind === 'close' && event.generation === parent.generation,
    )
    assert.deepEqual(closed.generations, [parent.generation, child.generation])
    const activeTicket = 0
    const skippedTicket = 1
    const childEvents = trace.filter((event) => event.generation === child.generation)
    assert.deepEqual(
      childEvents
        .filter(({ kind }) => kind === 'startup')
        .map(({ ticket, action }) => [ticket, action]),
      [
        [activeTicket, 'start'],
        [activeTicket, 'acquired'],
        [activeTicket, 'claim'],
        [activeTicket, 'released'],
      ],
    )
    const childLeases = childEvents.filter(({ kind }) => kind === 'startup-lease')
    assert.deepEqual(
      childLeases.map(({ ticket }) => ticket),
      [activeTicket],
    )
    const childRegistrations = childEvents
      .filter(({ kind, resource }) => kind === 'own' && resource === 'registry')
      .map(({ token }) => token)
    assert.equal(childRegistrations.length, 1)
    assert.deepEqual(
      childEvents.filter(({ kind }) => kind === 'undo').map(({ token }) => token),
      [...childLeases.map(({ token }) => token), ...childRegistrations],
    )
    const faulted = trace.find(({ kind }) => kind === 'fault').generation
    const faultedEvents = trace.filter((event) => event.generation === faulted)
    assert.ok(faultedEvents.some(({ kind }) => kind === 'startup-job'))
    assert.ok(!faultedEvents.some(({ kind }) => kind === 'starting' || kind === 'startup-lease'))
    return {
      trace,
      parent: parent.generation,
      child: child.generation,
      faulted,
      activeTicket,
      skippedTicket,
    }
  } finally {
    try {
      const stopping = mounted && runtime.dispose(mounted)
      allowLateLease.resolve()
      allowRelease.resolve()
      await Promise.all([retirement, stopping, faultedHandle && runtime.dispose(faultedHandle)])
    } finally {
      await rm(scratch, { force: true, recursive: true })
    }
  }
}
