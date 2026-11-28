import assert from 'node:assert/strict'

const absent = { kind: 'absent' }
const value = (value) => ({ kind: 'value', value })

function wire({ kind, generation, dependencies, ticket }) {
  if (kind === 'begin')
    return `begin ${generation} ${dependencies.length ? dependencies.join(',') : '-'}`
  return ticket === undefined ? `${kind} ${generation}` : `${kind} ${generation} ${ticket}`
}

async function lateSuccess(api) {
  const Source = api.defineProtocol('startup source', { fetch: api.callback(), read: api.operation() })
  const Consumer = api.defineProtocol('startup consumer', { ping: api.callback() })
  const prepared = Promise.withResolvers()
  const later = Promise.withResolvers()
  const finishLater = Promise.withResolvers()
  const started = Promise.withResolvers()
  const lease = Promise.withResolvers()
  const releasing = Promise.withResolvers()
  const finishRelease = Promise.withResolvers()
  const calls = []
  const base = api.defineComponent({ name: 'startup source', exports: [Source] }, (ctx) => {
    ctx.provideAsync(Source, {
      acquire: () => prepared.promise,
      operations(resource) {
        calls.push('project source')
        return { read: () => resource }
      },
      release: () => calls.push('release source'),
    })
    ctx.use(Source).fetch((_, scope) => scope.use(Source).read())
    ctx.start({
      acquire() {
        later.resolve()
        return finishLater.promise
      },
      release: () => calls.push('release later'),
    })
  })
  const dependent = api.defineComponent(
    { name: 'startup consumer', requires: [Source], exports: [Consumer] },
    (ctx) => {
      ctx.provide(Consumer)
      ctx.use(Consumer).ping(() => 'unpublished')
      ctx.start({
        acquire(signal) {
          signal.addEventListener('abort', () => calls.push('abort consumer'))
          started.resolve()
          return lease.promise
        },
        async release(resource) {
          calls.push(`release ${resource}`)
          releasing.resolve()
          await finishRelease.promise
          throw new Error('late cleanup failed')
        },
      })
      ctx.start({
        acquire: () => assert.fail('the closed startup must skip its second ticket'),
        release: () => assert.fail('the skipped ticket owns no lease'),
      })
    },
  )

  const runtime = api.createLifecycleRuntime({
    roots: [base, dependent],
    traceStartup: true,
    traceLifecycle: true,
  })
  const root = runtime.install(base, undefined)
  const source = runtime.bind(Source)
  const consumer = runtime.bind(Consumer)
  const settled = runtime.settle()
  assert.deepEqual(await source.fetch(undefined), absent)
  assert.equal(runtime.inspect().instances[0].phase, 'starting')
  prepared.resolve('source lease')
  await later.promise
  assert.deepEqual(await source.fetch(undefined), absent)
  finishLater.resolve()
  await settled
  assert.deepEqual(await source.fetch(undefined), value('source lease'))
  const child = runtime.install(dependent, undefined)
  await started.promise
  const retirement = runtime.dispose(root)
  const childRetirement = runtime.dispose(child)
  assert.deepEqual(await source.fetch(undefined), absent)
  assert.deepEqual(await consumer.ping(undefined), absent)
  assert.deepEqual(calls, ['project source', 'abort consumer'])
  lease.resolve('late consumer lease')
  await releasing.promise
  assert.deepEqual(calls, ['project source', 'abort consumer', 'release late consumer lease'])
  assert.ok(runtime.inspect().instances.every(({ phase }) => phase === 'draining'))
  finishRelease.resolve()
  await Promise.all([retirement, childRetirement])
  assert.deepEqual(calls, [
    'project source',
    'abort consumer',
    'release late consumer lease',
    'release later',
    'release source',
  ])
  assert.equal(runtime.inspect().cleanupFailures.length, 1)
  const trace = runtime.takeStartupTrace()
  const [p, d] = trace.filter(({ kind }) => kind === 'begin')
  assert.deepEqual(p.dependencies, [])
  assert.deepEqual(d.dependencies, [p.generation])
  const provider = p.generation
  const consumerGeneration = d.generation
  const lifecycle = (generation) =>
    trace.filter((event) => event.generation === generation).map(({ kind }) => kind)
  assert.deepEqual(lifecycle(provider), [
    'begin',
    'reserve',
    'reserve',
    'start',
    'acquired',
    'prepared',
    'start',
    'acquired',
    'prepared',
    'publish',
    'close',
    'claim',
    'released',
    'claim',
    'released',
    'dispose',
  ])
  assert.deepEqual(lifecycle(consumerGeneration), [
    'begin',
    'reserve',
    'reserve',
    'start',
    'close',
    'acquired',
    'claim',
    'leaked',
    'dispose',
  ])
  const extra = (event) => {
    const { kind, generation, ticket } = event
    if (generation === provider && kind === 'reserve' && ticket === 1)
      return [`start ${provider} 1`, `publish ${provider}`]
    if (generation === provider && kind === 'close')
      return [`claim ${provider} 1`, `dispose ${provider}`]
    if (generation === consumerGeneration && kind === 'close')
      return [`start ${consumerGeneration} 1`, `dispose ${consumerGeneration}`]
    if (generation === consumerGeneration && kind === 'acquired')
      return [`prepared ${consumerGeneration} 0`, `publish ${consumerGeneration}`]
    if (generation === consumerGeneration && kind === 'claim')
      return [`claim ${consumerGeneration} 0`, `dispose ${consumerGeneration}`]
    if (generation === consumerGeneration && kind === 'dispose') return [`claim ${provider} 0`]
    return []
  }
  return {
    trace,
    extra,
    joined: {
      trace: runtime.takeLifecycleTrace(),
      note: 'late startup with a skipped ticket and a failed compensation',
      checkStartupOutcomes: true,
    },
  }
}

async function retry(api) {
  const Option = api.defineProtocol('replacement option', { available: api.operation() })
  const Service = api.defineProtocol('retried startup', {
    fetch: api.callback(),
    read: api.operation(),
  })
  const entered = Promise.withResolvers()
  const obsolete = Promise.withResolvers()
  let attempts = 0
  const released = []
  const source = api.defineComponent({ name: 'replacement option', exports: [Option] }, (ctx) => {
    ctx.provide(Option, { available: () => true })
  })
  const worker = api.defineComponent(
    { name: 'retried startup', optional: [Option], exports: [Service] },
    (ctx) => {
      const changed = ctx.has(Option)
      ctx.provideAsync(Service, {
        acquire() {
          attempts++
          if (!changed) {
            entered.resolve()
            return obsolete.promise
          }
          return attempts
        },
        operations(lease) {
          if (lease === 2) throw new Error('bad projection')
          return { read: () => lease }
        },
        release: (lease) => released.push(lease),
      })
      ctx.use(Service).fetch((_, scope) => scope.use(Service).read())
    },
  )
  const runtime = api.createLifecycleRuntime({
    roots: [source, worker],
    traceStartup: true,
    traceLifecycle: true,
  })
  const owner = runtime.install(worker, undefined)
  await entered.promise
  const option = runtime.install(source, undefined)
  obsolete.reject(new Error('obsolete refusal'))
  await runtime.settle()
  assert.equal(attempts, 2)
  assert.deepEqual(released, [2])
  const service = runtime.bind(Service)
  assert.deepEqual(await service.fetch(undefined), absent)
  await runtime.restart(owner)
  assert.deepEqual(await service.fetch(undefined), value(3))
  await runtime.dispose(owner)
  await runtime.dispose(option)
  assert.deepEqual(released, [2, 3])

  const trace = runtime.takeStartupTrace()
  const [old, failed, replacement] = trace.filter(({ kind }) => kind === 'begin')
  assert.deepEqual(old.dependencies, [])
  assert.equal(failed.dependencies.length, 1)
  assert.deepEqual(replacement.dependencies, failed.dependencies)
  const actions = (generation) =>
    trace.filter((event) => event.generation === generation).map(({ kind }) => kind)
  assert.deepEqual(actions(old.generation), [
    'begin',
    'reserve',
    'start',
    'close',
    'refused',
    'dispose',
  ])
  assert.deepEqual(actions(failed.generation), [
    'begin',
    'reserve',
    'start',
    'acquired',
    'close',
    'claim',
    'released',
    'dispose',
  ])
  assert.ok(actions(replacement.generation).includes('publish'))
  const extra = ({ kind, generation }) =>
    generation === failed.generation && kind === 'acquired' ? [`publish ${generation}`] : []
  return {
    trace,
    extra,
    joined: {
      trace: runtime.takeLifecycleTrace(),
      note: 'startup view change and projection refusal',
      checkStartupFreshness: true,
    },
  }
}

export async function verifyStartupRuntime(api, replay) {
  const schedules = [await lateSuccess(api), await retry(api)]
  let accepted = 0
  let refused = 0
  for (const { trace, extra } of schedules) {
    const commands = trace.flatMap((event) => [
      [wire(event), true],
      ...extra(event).map((command) => [command, false]),
    ])
    const replies = replay(commands.map(([command]) => command).join('\n') + '\n')
      .trim()
      .split('\n')
      .map(JSON.parse)
    assert.equal(replies.length, commands.length)
    for (const [index, [command, expected]] of commands.entries()) {
      assert.equal(replies[index].accepted, expected, command)
    }
    accepted += trace.length
    refused += commands.length - trace.length
  }
  console.log(`Rocq asynchronous startup: ${accepted} runtime actions, ${refused} refused probes.`)
  return schedules.map(({ joined }) => joined)
}
