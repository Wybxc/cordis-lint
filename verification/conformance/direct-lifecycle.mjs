import assert from 'node:assert/strict'
import { runManagedBlueGreen } from './report-blue-green.mjs'
import { runStartupIntersection } from './startup-intersection.mjs'
import {
  runDispatchEvidence,
  runDispatchSignalEvidence,
  runNamedCallbackEvidence,
} from './dispatch-evidence.mjs'
import { runInvocationAckGap } from './joint-invocation.mjs'

const absent = { kind: 'absent' }
const value = (value) => ({ kind: 'value', value })
const list = (items) => (items.length ? items.join(',') : '-')
const pair = ([left, right]) => `${left}:${right}`
const optional = (item) => item ?? '-'
const authorityWire = ({ projection, member }) => `${projection} ${member}`
const authorityPair = (authority) => (authority ? pair([authority.projection, authority.member]) : '-')
const importWire = ({ protocol, from, allow }) => {
  const grant =
    allow === undefined ? '~' : allow.length === 0 ? '-' : allow.map((entry) => entry ?? 'b').join('/')
  return `${protocol}:${from}:${grant}`
}
const textUnits = (key) => list(Array.from({ length: key.length }, (_, index) => key.charCodeAt(index)))
const resourceCodes = { registry: 0, data: 1, 'sync-resource': 2, startup: 3 }

function invocationWire(action) {
  switch (action.kind) {
    case 'call-start':
      return `${action.kind} ${action.ticket} ${action.provider.join(' ')}`
    case 'reserve':
      return `${action.kind} ${action.resource} ${action.ticket}`
    case 'claim':
      return `${action.kind} ${action.ticket} ${action.reason}`
    case 'signal':
    case 'body-end':
    case 'scope-closed':
      return action.kind
    default:
      return `${action.kind} ${action.ticket}`
  }
}

export function wireDirectLifecycle(event) {
  const { kind, component, instance, generation, token } = event
  switch (kind) {
    case 'realm':
      return `realm ${event.realm} ${list(event.imports.map(importWire))}`
    case 'lane':
      return `lane ${event.lane} ${event.realm} ${event.protocol}`
    case 'realm-placement':
      return `realm-placement ${component} ${event.realm} ${event.definition}`
    case 'realm-admit':
      return `realm-admit ${list(event.roots)}`
    case 'declare': {
      const declaration = `${component} ${event.budget} ${list(event.dependencies.map(([service, local, optional]) => `${service}:${Number(local)}:${Number(optional)}`))} ${list(event.provisions.map(([service, priority]) => `${service}:${priority ?? -1}`))} ${list(event.children)} ${list(event.resources)}`
      const grants = event.projectionGrants
      let command
      if (event.published) {
        const members = list(
          event.published.map(
            ([service, names]) => `${service}:${names.length ? names.join('/') : '-'}`,
          ),
        )
        command = `declare-published ${declaration} ${Number(!!grants)} ${list(grants?.projections ?? [])} ${list(grants?.bases ?? [])} ${members}`
      } else if (grants) {
        command = `declare-projected ${declaration} ${list(grants.projections)} ${list(grants.bases)}`
      } else {
        command = `declare ${declaration}`
      }
      if (!event.reactions?.length) return command
      const edges = list(
        event.reactions.map(
          ({ component, service, projection }) => `${component}:${service}:${optional(projection)}`,
        ),
      )
      return `declare-reactions ${edges} ${command}`
    }
    case 'projection': {
      const projection = `projection ${event.projection} ${event.service} ${list(event.activate)} ${list(event.invoke)}`
      return event.startup ? `${projection} ${list(event.startup)}` : projection
    }
    case 'snapshot-seal':
      return `snapshot-seal ${generation} ${event.service} ${event.member} ${textUnits(event.value)}`
    case 'snapshot-read': {
      const authority = authorityPair(event.authority)
      return `snapshot-read ${generation} ${event.job} ${event.provider} ${event.service} ${event.member} ${textUnits(event.value)} ${authority}`
    }
    case 'projection-observe':
      if (event.realm !== undefined) {
        return `realm-observe ${event.realm} ${event.service} ${event.result} ${optional(event.generation)} ${authorityPair(event.authority)}`
      }
      return `projection-observe ${event.service} ${event.result} ${optional(event.generation)} ${authorityWire(event.authority)}`
    case 'root':
      return event.realm === undefined
        ? `root ${instance} ${component} ${event.root}`
        : `realm-root ${instance} ${component} ${event.root} ${event.realm}`
    case 'request':
      return `request ${instance} ${event.action}`
    case 'begin':
      return `begin ${instance} ${generation} ${list(event.view.map(pair))}`
    case 'effect-end':
      return `effect-end ${generation} ${Number(event.successful)}`
    case 'provide':
      return `provide ${generation} ${event.service} ${event.asynchronous ? 'async' : 'sync'}`
    case 'spawn':
      return `spawn ${generation} ${instance} ${component} ${event.slot}`
    case 'attach-reaction':
      return `attach-reaction ${event.owner} ${event.subject} ${event.service} ${event.edge} ${component} ${instance}`
    case 'own': {
      const code = resourceCodes[event.resource]
      assert.ok(code !== undefined)
      const entry = `${generation} ${token} ${code} ${event.binding ? pair(event.binding) : '-'} ${optional(event.position)} ${optional(event.priority)}`
      const key = event.orderKey
      if (event.authority) {
        return `projection-own ${entry} ${key === undefined ? '-' : textUnits(key)} ${authorityWire(event.authority)}`
      }
      return key === undefined ? `own ${entry}` : `own-ordered ${entry} ${textUnits(key)}`
    }
    case 'close':
      return `close ${generation} ${list(event.generations)}`
    case 'route': {
      if (event.realm !== undefined) {
        assert.equal(optional(event.caller), '-')
        assert.equal(optional(event.work), '-')
        return `realm-route ${event.realm} ${event.request} ${event.service} ${event.mode} ${event.result} ${optional(event.generation)} ${authorityPair(event.authority)}`
      }
      const request = `${event.request} ${optional(event.caller)} ${optional(event.work)} ${event.service} ${event.mode} ${event.result} ${optional(event.generation)}`
      return event.authority
        ? `projection-route ${request} ${authorityWire(event.authority)}`
        : `route ${request}`
    }
    case 'select':
      return `select ${event.request} ${event.position} ${event.result} ${list(event.registrations)}`
    case 'call':
      return `call ${event.request} ${event.call} ${event.owner} ${event.registry} ${event.registration} ${list(event.pins)}`
    case 'local-scope':
      return `local-scope ${event.parent} ${event.work} ${event.call}`
    case 'provider-call':
      return `provider-call ${event.parent} ${event.work} ${event.call} ${event.service} ${generation} ${list(event.pins)}`
    case 'ordered-enter':
    case 'ordered-discard':
      return `${kind} ${event.request} ${event.index} ${event.call}`
    case 'ordered-next':
    case 'ordered-next-refused':
      return `${kind} ${event.request} ${event.index} ${event.call} ${event.work}`
    case 'route-end':
      return `route-end ${event.request} ${Number(event.successful)}`
    case 'routing-complete':
    case 'joint-complete':
      return kind
    case 'invocation': {
      const action = event.action
      if (action.kind === 'call-start' && action.authority) {
        return `projection-start-call ${event.call} ${action.provider.join(' ')} ${action.ticket} ${authorityWire(action.authority)}`
      }
      return `invocation ${event.call} ${invocationWire(action)}`
    }
    case 'startup':
      return `startup ${generation} ${event.ticket} ${event.action}`
    case 'startup-job':
      assert.ok(event.mode === 'legacy' || event.mode === 'scope')
      return `${kind} ${generation} ${event.job} ${Number(event.mode === 'scope')}`
    case 'startup-job-start':
      return `${kind} ${generation} ${event.job}`
    case 'startup-lease':
      return `${kind} ${generation} ${event.job} ${event.ticket} ${event.token}`
    case 'startup-provide':
      return `${kind} ${generation} ${event.job} ${event.service}`
    case 'startup-job-end':
      return `${kind} ${generation} ${event.job} ${Number(event.successful)}`
    case 'ack':
      return `ack ${event.call}`
    case 'claim':
    case 'undo':
      return `${kind} ${generation} ${token}`
    case 'remove':
      return `remove ${instance}`
    case 'effect':
    case 'fault':
    case 'starting':
    case 'startup-done':
    case 'publish':
    case 'clean':
    case 'finish':
      return `${kind} ${generation}`
    default:
      throw new Error(`Unknown direct lifecycle event ${kind}.`)
  }
}

export function checkReplay(replay, commands, note) {
  const results = replay(commands.map(({ command }) => command).join('\n') + '\n')
    .trimEnd()
    .split('\n')
    .map(JSON.parse)
  assert.equal(results.length, commands.length)
  for (const [index, { command, probe }] of commands.entries()) {
    assert.equal(
      results[index].accepted,
      probe === undefined,
      `Joint lifecycle ${note} at ${index + 1}: ${probe ?? 'recorded transition'} (${command})`,
    )
  }
  return results
}

function assertReplay(replay, trace, variants, note, complete = true) {
  const commands = trace.map((event) => ({ command: wireDirectLifecycle(event) }))
  if (complete) commands.push({ command: 'joint-complete' })
  const expected = checkReplay(replay, commands, note)
  const withProbes = commands.flatMap((command, index) => [...(variants.get(index) ?? []), command])
  const observed = checkReplay(replay, withProbes, note)
  assert.deepEqual(
    observed.filter((_, index) => withProbes[index].probe === undefined),
    expected,
  )
  return withProbes.length - commands.length
}

function probesFor(trace) {
  const variants = new Map()
  function locate(predicate, note) {
    const index = trace.findIndex(predicate)
    assert.ok(index >= 0, `Missing trace event for ${note}.`)
    return index
  }
  return {
    variants,
    find(predicate, note) {
      return trace[locate(predicate, note)]
    },
    before(predicate, event, probe) {
      const index = locate(predicate, probe)
      const commands = variants.get(index) ?? []
      commands.push({ command: wireDirectLifecycle(event), probe })
      variants.set(index, commands)
    },
    after(predicate, event, probe) {
      const index = locate(predicate, probe) + 1
      assert.ok(index < trace.length, `Missing continuation for ${probe}.`)
      const commands = variants.get(index) ?? []
      commands.push({ command: wireDirectLifecycle(event), probe })
      variants.set(index, commands)
    },
  }
}

async function runLifecycle(api) {
  const Routes = api.defineProtocol('public routes', {
    get: api.callback(),
    inventory: api.multiset(),
  })
  const Clock = api.defineProtocol('clock', { read: api.operation() })
  const Search = api.defineProtocol('search', { read: api.operation() })
  const Tenant = api.defineProtocol('private tenant', { read: api.operation() })
  const entered = Promise.withResolvers()
  const resume = Promise.withResolvers()
  const lifetime = []
  let clockVersion = 0
  let tenantVersion = 0

  function lease(label) {
    return {
      acquire() {
        lifetime.push(['open', label])
        return { open: true }
      },
      release(state) {
        assert.ok(state.open)
        state.open = false
        lifetime.push(['close', label])
      },
    }
  }

  const Router = api.defineComponent({ name: 'router', exports: [Routes] }, (ctx) => {
    ctx.provide(Routes)
  })
  const Time = api.defineComponent({ name: 'clock', exports: [Clock] }, (ctx) => {
    const version = ++clockVersion
    const state = ctx.acquire(lease('clock'))
    ctx.provide(Clock, {
      read() {
        assert.ok(state.open)
        return version
      },
    })
  })
  function searchProvider(name, priority) {
    return api.defineComponent({ name, exports: [{ service: Search, priority }] }, (ctx, label) => {
      ctx.provide(Search, { read: () => label })
    })
  }
  const Fallback = searchProvider('fallback search', 1)
  const Preferred = searchProvider('preferred search', 2)
  const Reader = api.defineComponent(
    {
      name: 'reader',
      requires: [Routes, Clock, api.local(Tenant)],
      optional: [Search],
    },
    (ctx) => {
      const knowsSearch = ctx.has(Search)
      ctx.acquire(lease('child head'))
      ctx.use(Routes).get('notes', async (hold, scope) => {
        const read = () => ({
          clock: scope.use(Clock).read(),
          tenant: scope.use(Tenant).read(),
          search: knowsSearch ? scope.use(Search).read() : null,
        })
        if (!hold) return read()
        const before = read()
        entered.resolve(before)
        await resume.promise
        return { before, after: read() }
      })
      ctx.use(Routes).inventory('reader')
      ctx.acquire(lease('child tail'))
    },
  )
  const Workspace = api.defineComponent(
    {
      name: 'workspace',
      requires: [Routes, Clock],
      optional: [Search],
      provides: [Tenant],
      children: [Reader],
    },
    (ctx) => {
      const version = ++tenantVersion
      const state = ctx.acquire(lease('parent head'))
      ctx.provide(Tenant, {
        read() {
          assert.ok(state.open)
          return version
        },
      })
      ctx.spawn(Reader, undefined)
      ctx.acquire(lease('parent tail'))
    },
  )
  const Broken = api.defineComponent({ name: 'broken prefix', requires: [Routes] }, (ctx) => {
    ctx.acquire(lease('failed prefix'))
    ctx.use(Routes).get('shadow', () => 'unpublished')
    ctx.use(Routes).inventory('unpublished')
    throw new Error('injected failure after owned prefix')
  })

  const runtime = api.createLifecycleRuntime({
    roots: [Router, Time, Fallback, Preferred, Workspace, Broken],
    traceLifecycle: true,
  })
  const host = runtime.bind(Routes)
  function instance(component) {
    const found = runtime.inspect().instances.find((item) => item.component === component)
    assert.ok(found, `Missing ${component}.`)
    return found
  }
  async function read(search, clock) {
    const result = await host.get('notes', false)
    assert.equal(result.kind, 'value')
    assert.equal(result.value.search, search)
    assert.equal(result.value.clock, clock)
    return result.value
  }

  const workspace = runtime.install(Workspace, undefined)
  assert.deepEqual(await host.get('notes', false), absent)
  const router = runtime.install(Router, undefined)
  const clockRoot = 30
  const clock = runtime.install(Time, undefined, { instance: clockRoot })
  await runtime.settle()
  const initial = {
    clock: instance('clock'),
    parent: instance('workspace'),
    child: instance('reader'),
  }
  const oldView = await read(null, 1)
  assert.deepEqual(await host.inventory(), value([{ value: 'reader', count: 1 }]))

  const held = host.get('notes', true)
  const checkpoint = lifetime.length
  let replacement
  try {
    assert.deepEqual(await entered.promise, oldView)
    replacement = runtime.restart(clock)
    assert.throws(() => runtime.install(Time, undefined, { instance: clockRoot }), /already live/)
    assert.deepEqual(await host.get('notes', false), absent)
    assert.deepEqual(lifetime.slice(checkpoint), [])
    resume.resolve()
    assert.deepEqual(await held, value({ before: oldView, after: oldView }))
    await replacement
  } finally {
    resume.resolve()
    await Promise.allSettled([held, replacement])
  }

  const rebound = {
    clock: instance('clock'),
    parent: instance('workspace'),
    child: instance('reader'),
  }
  const newView = await read(null, 2)
  assert.notEqual(newView.tenant, oldView.tenant)
  assert.deepEqual(
    lifetime.slice(checkpoint).filter(([kind]) => kind === 'close'),
    ['child tail', 'child head', 'parent tail', 'parent head', 'clock'].map((label) => [
      'close',
      label,
    ]),
  )

  const fallback = runtime.install(Fallback, 'fallback')
  await runtime.settle()
  await read('fallback', 2)
  const withOptional = instance('reader')
  const primary = runtime.install(Preferred, 'primary')
  await runtime.settle()
  await read('primary', 2)
  const tie = runtime.install(Preferred, 'other')
  await runtime.settle()
  await read(null, 2)
  await runtime.dispose(primary)
  await runtime.settle()
  await read('other', 2)
  await runtime.dispose(tie)
  await runtime.settle()
  await read('fallback', 2)
  await runtime.dispose(fallback)
  await runtime.settle()
  await read(null, 2)

  const prefix = lifetime.length
  const broken = runtime.install(Broken, undefined)
  await runtime.settle()
  const failed = instance('broken prefix')
  assert.equal(failed.phase, 'failed')
  assert.match(failed.failure.message, /injected failure/)
  assert.deepEqual(lifetime.slice(prefix), [
    ['open', 'failed prefix'],
    ['close', 'failed prefix'],
  ])
  assert.deepEqual(await host.get('shadow', false), absent)
  assert.deepEqual(await host.inventory(), value([{ value: 'reader', count: 1 }]))
  await runtime.dispose(broken)

  await runtime.dispose(clock)
  assert.deepEqual(await host.get('notes', false), absent)
  const reused = runtime.install(Time, undefined, { instance: clockRoot })
  await runtime.settle()
  await read(null, 3)
  await runtime.dispose(workspace)
  assert.deepEqual(await host.get('notes', false), absent)
  assert.deepEqual(await host.inventory(), value([]))
  await runtime.dispose(reused)
  await runtime.dispose(router)
  assert.deepEqual(runtime.inspect(), { instances: [], cleanupFailures: [] })
  const trace = runtime.takeLifecycleTrace()
  assert.deepEqual(runtime.takeLifecycleTrace(), [])
  return { trace, clockRoot, initial, rebound, withOptional, failed }
}

function lifecycleProbes(result) {
  const { trace, clockRoot, initial, rebound, withOptional, failed } = result
  const { variants, find, before, after } = probesFor(trace)
  const generation = (kind, id) => (event) => event.kind === kind && event.generation === id
  const root = find((event) => event.kind === 'root' && event.root === clockRoot, 'clock root')
  const allRoots = trace.filter(({ kind }) => kind === 'root')
  const freshInstance =
    1 + Math.max(...trace.flatMap((event) => ('instance' in event ? [event.instance] : [])))
  const freshRoot = 1 + Math.max(...allRoots.map(({ root }) => root))
  const closeClock = generation('close', initial.clock.generation)
  after(closeClock, { ...root, instance: freshInstance }, 'root scope reused before retirement')
  after(closeClock, { ...root, root: freshRoot }, 'fiber instance reused before retirement')
  after(
    closeClock,
    { kind: 'clean', generation: initial.clock.generation },
    'provider cleanup with dependent pins',
  )

  const firstChild = find(generation('begin', initial.child.generation), 'initial child begin')
  const childStart = find(
    (event) => event.kind === 'spawn' && event.instance === firstChild.instance,
    'child scope',
  )
  const definition = find(
    (event) => event.kind === 'declare' && event.component === childStart.component,
    'child declaration',
  )
  const [privateService] = definition.dependencies.find(([, local]) => local)
  const [optionalService] = definition.dependencies.find(([, , optional]) => optional)
  before(
    (event) => event === firstChild,
    { ...firstChild, view: firstChild.view.filter(([service]) => service !== privateService) },
    'required private binding omitted',
  )
  const optionalBegin = find(generation('begin', withOptional.generation), 'optional child begin')
  assert.ok(optionalBegin.view.some(([service]) => service === optionalService))
  before(
    (event) => event === optionalBegin,
    { ...optionalBegin, view: optionalBegin.view.filter(([service]) => service !== optionalService) },
    'selected optional binding omitted',
  )

  const later = find(generation('begin', rebound.child.generation), 'replacement child begin')
  assert.ok(later.view.some(([, id]) => id === rebound.clock.generation))
  before(
    (event) => event === later,
    {
      ...later,
      view: later.view.map(([service, id]) => [
        service,
        id === rebound.clock.generation ? initial.clock.generation : id,
      ]),
    },
    'child started with a stale inherited global binding',
  )

  const childClose = (event) =>
    event.kind === 'close' && event.generations.includes(initial.child.generation)
  const owns = trace.filter(generation('own', initial.child.generation))
  const heldCall = trace
    .filter((event) => event.kind === 'call' && event.owner === initial.child.generation)
    .at(-1)
  assert.ok(heldCall)
  const ack = find(
    (event) => event.kind === 'ack' && event.call === heldCall.call,
    'held call acknowledgment',
  )
  assert.ok(trace.indexOf(heldCall) < trace.findIndex(childClose))
  assert.ok(trace.findIndex(childClose) < trace.indexOf(ack))
  assert.ok(heldCall.pins.includes(initial.parent.generation))
  assert.ok(heldCall.pins.includes(initial.clock.generation))
  after(
    childClose,
    { kind: 'clean', generation: initial.child.generation },
    'callback owner cleanup before request acknowledgement',
  )
  before(
    (event) => event === heldCall,
    { ...heldCall, pins: heldCall.pins.filter((id) => id !== initial.clock.generation) },
    'request loses its clock provider pin',
  )
  before(
    (event) => event === heldCall,
    { ...heldCall, registration: owns[0].token },
    'resource token substituted for callback registration',
  )
  const registration = find(
    (event) => event.kind === 'own' && event.token === heldCall.registration,
    'actual callback registration',
  )
  assert.ok(registration.binding)
  before(
    (event) => event === registration,
    { ...registration, binding: undefined },
    'registry ownership without a binding',
  )
  const firstClaim = find(generation('claim', initial.child.generation), 'first child inverse')
  assert.equal(firstClaim.token, owns.at(-1).token)
  assert.notEqual(firstClaim.token, owns[0].token)
  before(
    (event) => event === firstClaim,
    { ...firstClaim, token: owns[0].token },
    'claim an older inverse out of LIFO order',
  )
  before(
    (event) => event === firstClaim,
    { kind: 'undo', generation: firstClaim.generation, token: firstClaim.token },
    'undo without a claim',
  )

  const brokenBegin = find(
    (event) => event.kind === 'begin' && event.instance === failed.instance,
    'broken prefix begin',
  )
  const fault = find(generation('fault', brokenBegin.generation), 'broken prefix failure')
  assert.ok(trace.some(generation('own', brokenBegin.generation)))
  after(
    (event) => event === fault,
    { kind: 'publish', generation: brokenBegin.generation },
    'publish a failed owned prefix',
  )
  return variants
}

async function runStartup(api) {
  const Clock = api.defineProtocol('async clock', { read: api.operation() })
  const Reports = api.defineProtocol('startup reports', { read: api.callback() })
  const entered = Promise.withResolvers()
  const late = Promise.withResolvers()
  const lifetime = []
  const Provider = api.defineComponent({ name: 'async clock', exports: [Clock] }, (ctx) => {
    ctx.provideAsync(Clock, {
      async acquire() {
        await Promise.resolve()
        return 'clock lease'
      },
      operations: (lease) => ({ read: () => lease }),
      release(lease) {
        lifetime.push(lease)
      },
    })
  })
  const Worker = api.defineComponent(
    { name: 'starting reader', requires: [Clock], exports: [Reports] },
    (ctx) => {
      ctx.provide(Reports)
      ctx.use(Reports).read((_, scope) => scope.use(Clock).read())
      ctx.start({
        acquire(signal) {
          signal.addEventListener('abort', () => lifetime.push('aborted'), { once: true })
          entered.resolve()
          return late.promise
        },
        release(lease) {
          lifetime.push(lease)
        },
      })
    },
  )
  const runtime = api.createLifecycleRuntime({ roots: [Provider, Worker], traceLifecycle: true })
  const clock = runtime.install(Provider, undefined)
  const reader = runtime.install(Worker, undefined)
  const host = runtime.bind(Reports)
  await entered.promise
  const worker = runtime.inspect().instances.find(({ component }) => component === 'starting reader')
  assert.equal(worker.phase, 'starting')
  assert.deepEqual(await host.read(undefined), absent)
  const withdrawal = runtime.dispose(clock)
  const retiring = runtime.dispose(reader)
  try {
    assert.deepEqual(await host.read(undefined), absent)
    assert.deepEqual(lifetime, ['aborted'])
  } finally {
    late.resolve('late reader lease')
    await Promise.all([withdrawal, retiring])
  }
  assert.deepEqual(lifetime, ['aborted', 'late reader lease', 'clock lease'])
  assert.deepEqual(runtime.inspect(), { instances: [], cleanupFailures: [] })
  const trace = runtime.takeLifecycleTrace()
  const provider = trace.find((event) => event.kind === 'provide' && event.asynchronous)
  assert.ok(provider, 'Missing async provision.')
  return { trace, provider: provider.generation, worker: worker.generation }
}

function startupProbes({ trace, provider, worker }) {
  const { variants, find, after } = probesFor(trace)
  const is =
    (kind, generation = worker) =>
    (event) =>
      event.kind === kind && event.generation === generation
  const ready = find(is('startup-done', provider), 'async provider ready')
  const publish = find(is('publish', provider), 'async provider published')
  assert.ok(trace.indexOf(ready) < trace.indexOf(publish))
  after(
    is('starting'),
    { kind: 'publish', generation: worker },
    'publish while startup still owns a pending ticket',
  )
  after(is('close'), { kind: 'clean', generation: worker }, 'cleanup before late startup settles')
  const done = find(is('startup-done'), 'startup settled after close')
  const close = find(is('close'), 'worker closed')
  assert.ok(trace.indexOf(close) < trace.indexOf(done))
  return variants
}

async function runReentrantEffects(api) {
  const Marker = api.defineProtocol('nested provision', { read: api.operation() })
  const lifetime = []
  const Component = api.defineComponent(
    { name: 'nested effects', exports: [Marker], maxEffects: 2 },
    (ctx, fail) => {
      ctx.acquire({
        acquire() {
          lifetime.push(['open', fail])
          if (fail) {
            try {
              ctx.acquire({
                acquire() {
                  throw new Error('nested resource failure')
                },
                release() {
                  assert.fail('A failed acquisition has no resource to release.')
                },
              })
            } catch (error) {
              assert.match(error.message, /nested resource failure/)
            }
          } else {
            ctx.provide(Marker, { read: () => 'nested' })
          }
          return fail
        },
        release(lease) {
          lifetime.push(['close', lease])
        },
      })
    },
  )
  const runtime = api.createLifecycleRuntime({ roots: [Component], traceLifecycle: true })
  const successful = runtime.install(Component, false)
  await runtime.settle()
  const [active] = runtime.inspect().instances
  assert.equal(active.phase, 'active')
  await runtime.dispose(successful)
  const failed = runtime.install(Component, true)
  await runtime.settle()
  const [failure] = runtime.inspect().instances
  assert.equal(failure.phase, 'failed')
  assert.match(failure.failure.message, /nested resource failure/)
  await runtime.dispose(failed)
  assert.deepEqual(runtime.inspect(), { instances: [], cleanupFailures: [] })
  assert.deepEqual(lifetime, [
    ['open', false],
    ['close', false],
    ['open', true],
    ['close', true],
  ])
  return { trace: runtime.takeLifecycleTrace(), active: active.generation }
}

function nestedEffectProbes({ trace, active }) {
  const { variants, find, before, after } = probesFor(trace)
  const outerOwn = find(
    (event) => event.kind === 'own' && event.generation === active,
    'outer resource journal entry',
  )
  const token = Math.max(...trace.filter(({ kind }) => kind === 'own').map(({ token }) => token)) + 1
  const end = { kind: 'effect-end', generation: active, successful: true }
  before((event) => event === outerOwn, end, 'end an uncommitted outer effect successfully')
  after(
    (event) => event === outerOwn,
    { kind: 'publish', generation: active },
    'publish with a live effect frame',
  )
  after(
    (event) => event === outerOwn,
    { ...outerOwn, token },
    'record two inverses against one effect frame',
  )
  before(
    (event) => event.kind === 'publish' && event.generation === active,
    end,
    'end an absent effect frame',
  )
  return variants
}

function dispatchProbes({ events, baseGeneration, preferredGeneration, replacementGeneration }) {
  const { variants, find, before } = probesFor(events)
  const routeFor = (request) => (event) => event.kind === 'route' && event.request === request
  const selectionFor = (request) => (event) => event.kind === 'select' && event.request === request
  const endFor = (request) => (event) => event.kind === 'route-end' && event.request === request
  const same = (expected) => (event) => event === expected

  const firstLookup = find(
    (event) => event.kind === 'route' && event.generation === baseGeneration,
    'first resolved host route',
  )
  before(
    same(firstLookup),
    { ...firstLookup, result: 'absent', generation: undefined },
    'omit the selected public export',
  )
  const preferredLookup = find(
    (event) => event.kind === 'route' && event.generation === preferredGeneration,
    'reentrant request picks the preferred export',
  )
  before(
    same(preferredLookup),
    { ...preferredLookup, generation: baseGeneration },
    'select the shadowed export during projector reentry',
  )

  const firstSelection = find(selectionFor(firstLookup.request), 'first successful selection')
  assert.equal(firstSelection.result, 'value')
  const firstToken = firstSelection.registrations[0]
  const registration = find(
    (event) => event.kind === 'own' && event.token === firstToken,
    'registered canonical slot',
  )
  assert.equal(firstSelection.position, registration.position)
  before(
    same(registration),
    { ...registration, position: undefined },
    'record a registry effect without its canonical slot',
  )
  before(
    same(firstSelection),
    { ...firstSelection, position: Math.max(...events.map((event) => event.position ?? -1)) + 1 },
    'claim a registration at a distinct key',
  )

  const ambiguous = find(
    (event) => event.kind === 'select' && event.result === 'conflict',
    'top callback tie',
  )
  assert.equal(ambiguous.position, firstSelection.position)
  before(
    same(ambiguous),
    { ...ambiguous, result: 'value', registrations: [firstToken] },
    'use a lower-priority registration through a top tie',
  )

  const nested = find(
    (event) => event.kind === 'route' && event.caller !== null && event.mode === 'selection',
    'nested pinned selection',
  )
  before(
    routeFor(nested.request),
    { ...nested, service: Math.max(...events.map((event) => event.service ?? -1)) + 1 },
    'authorize a service outside the invocation view',
  )

  const retiredBinding = events
    .filter((event) => event.kind === 'route' && event.caller !== null)
    .at(-1)
  assert.equal(retiredBinding?.generation, baseGeneration)
  assert.equal(
    find(selectionFor(retiredBinding.request), 'lookup in the old pinned view').result,
    'absent',
  )
  before(
    same(retiredBinding),
    { ...retiredBinding, generation: replacementGeneration },
    'replace an invocation binding with the current public export',
  )

  const broadcast = find(
    (event) => event.kind === 'route' && event.caller !== null && event.mode === 'broadcast',
    'nested multicast',
  )
  const snapshot = find(selectionFor(broadcast.request), 'all eligible multicast listeners')
  assert.equal(snapshot.registrations.length, 3)
  before(
    same(snapshot),
    { ...snapshot, registrations: snapshot.registrations.slice(0, -1) },
    'omit a duplicate registration from multicast',
  )
  before(
    same(snapshot),
    { ...snapshot, registrations: [...snapshot.registrations].reverse() },
    'change the multicast admission order',
  )
  const admission = find(
    (event) => event.kind === 'call' && event.request === broadcast.request,
    'first multicast admission',
  )
  assert.equal(admission.registration, snapshot.registrations[0])
  before(
    same(admission),
    { kind: 'route-end', request: broadcast.request, successful: true },
    'finish a multicast before admitting its eligible listeners',
  )
  const root = find((event) => event.kind === 'root', 'first existing root')
  before(
    same(admission),
    { kind: 'request', instance: root.instance, action: 'restart' },
    'interleave a lifecycle change inside the multicast admissions',
  )

  const invalidEnd = find(
    (event) => event.kind === 'route-end' && !event.successful,
    'projector threw before lookup',
  )
  assert.ok(!events.some(selectionFor(invalidEnd.request)))
  before(
    endFor(invalidEnd.request),
    { kind: 'routing-complete' },
    'finish a trace with an open projected route',
  )
  before(
    endFor(invalidEnd.request),
    { ...invalidEnd, successful: true },
    'finish a projected route without attempting lookup',
  )
  return variants
}

function ackGapProbes({ trace, call }) {
  const { variants, before, after } = probesFor(trace)
  before(
    (event) =>
      event.kind === 'invocation' && event.call === call.call && event.action.kind === 'scope-closed',
    { kind: 'ack', call: call.call },
    'drop generation holds before the local scope has closed',
  )
  const closing = (event) => event.kind === 'close' && event.generations.includes(call.owner)
  after(
    closing,
    { kind: 'clean', generation: call.owner },
    'start teardown before the scheduler drops the closed scope’s holds',
  )
  after(
    closing,
    { kind: 'joint-complete' },
    'claim the trace is complete while a closed scope still has scheduler pins',
  )
  return variants
}

function jointInvocationProbes(trace) {
  const { variants, find, before } = probesFor(trace)
  const same = (expected) => (event) => event === expected
  const local = (action) => (event) => event.kind === 'invocation' && event.action.kind === action
  const reservation = find(local('reserve'), 'declared resource reservation')
  before(
    same(reservation),
    { ...reservation, action: { ...reservation.action, resource: 1_000_000 } },
    'reserve a resource absent from the owning declaration',
  )
  const cleanup = find(local('claim'), 'local cleanup')
  before(
    same(cleanup),
    { ...cleanup, action: { kind: 'scope-closed' } },
    'close a scope that still owns a resource',
  )
  const nested = find(
    (event) => event.kind === 'route' && event.caller !== null,
    'scoped registry request with originating work',
  )
  assert.ok(Number.isInteger(nested.work))
  before(
    same(nested),
    { ...nested, work: 1_000_000 },
    'dispatch without the parent invocation’s work ticket',
  )
  const operation = find(
    (event) =>
      local('call-start')(event) && event.call === nested.caller && event.action.ticket === nested.work,
    'provider work opening the nested request',
  )
  before(
    same(operation),
    { ...operation, action: { ...operation.action, provider: [nested.service, 1_000_000] } },
    'start scoped work using a substituted provider generation',
  )
  const admission = find(
    (event) => event.kind === 'call' && event.request === nested.request,
    'nested handler admission',
  )
  const childAck = find(
    (event) => event.kind === 'ack' && event.call === admission.call,
    'nested handler scheduler acknowledgment',
  )
  before(
    same(childAck),
    {
      kind: 'invocation',
      call: nested.caller,
      action: { kind: 'operation-finish', ticket: nested.work },
    },
    'finish parent work while a child still holds generation pins',
  )
  before(
    same(childAck),
    { ...nested, request: 1_000_000 },
    'reuse already routed work for another request',
  )
  return variants
}

function snapshotAuthorityProbes(trace) {
  const { variants, find, before, after } = probesFor(trace)
  const read = find(
    (event) => event.kind === 'snapshot-read' && event.authority,
    'projected startup read',
  )
  const seal = find(
    (event) =>
      event.kind === 'snapshot-seal' &&
      event.generation === read.provider &&
      event.service === read.service &&
      event.member === read.member,
    'actual published value',
  )
  const publish = (event) => event.kind === 'publish' && event.generation === read.provider
  before(
    (event) =>
      event.kind === 'startup-job-start' &&
      event.generation === read.generation &&
      event.job === read.job,
    read,
    'observe a captured snapshot before the exact startup job opens',
  )
  before(
    (event) => event === read,
    { ...read, authority: undefined },
    'omit the required startup projection',
  )
  before(
    (event) => event === read,
    { ...read, authority: { ...read.authority, member: read.member + 1 } },
    'reuse projected startup authority for a different member',
  )
  after((event) => event === seal, seal, 're-seal a snapshotted member while its generation is staged')
  after(publish, seal, 'attempt to reseal a published member')
  return { variants, seal, publish }
}

function startupOutcomeProbes(trace) {
  const { variants, find, before, after } = probesFor(trace)
  const startup = (action) => (event) => event.kind === 'startup' && event.action === action
  const firstTicket = find(startup('start'), 'first FIFO startup ticket')
  before(
    (event) => event === firstTicket,
    { ...firstTicket, ticket: firstTicket.ticket + 1 },
    'start the next ticket before the first ticket is prepared',
  )
  before(
    (event) => event === firstTicket,
    { kind: 'joint-complete' },
    'mark a trace complete with a reserved startup worker',
  )
  after(
    (event) => event === firstTicket,
    { kind: 'fault', generation: firstTicket.generation },
    'report startup failure while acquisition is still pending',
  )
  const firstLease = find(
    (event) =>
      event.kind === 'startup-lease' &&
      event.generation === firstTicket.generation &&
      event.ticket === firstTicket.ticket,
    'first startup lease admission',
  )
  before(
    (event) => event === firstLease,
    {
      kind: 'startup-job-end',
      generation: firstLease.generation,
      job: firstLease.job,
      successful: false,
    },
    'report a current legacy driver failure before its actual lease admission',
  )
  const prepared = find(startup('prepared'), 'first startup preparation')
  const preparedJob = find(
    (event) =>
      event.kind === 'startup-job-end' && event.generation === prepared.generation && event.successful,
    'first prepared driver outcome',
  )
  before(
    (event) => event === preparedJob,
    { ...preparedJob, successful: false },
    'report a current legacy driver failure after its lease is successfully prepared',
  )
  after(
    (event) => event.kind === 'startup-done' && event.generation === prepared.generation,
    { kind: 'fault', generation: prepared.generation },
    'fault the worker after it finished successfully',
  )
  before(
    (event) => event === prepared,
    { kind: 'startup-done', generation: prepared.generation },
    'finish a starting worker before preparation completes',
  )

  const leak = find(startup('leaked'), 'late lease with failed compensation')
  const { generation, ticket } = leak
  const reservations = trace.filter(
    (event) => event.kind === 'startup-lease' && event.generation === generation,
  )
  const { token } = reservations.find((entry) => entry.ticket === ticket)
  assert.equal(reservations.length, 1)
  after(
    (event) => event.kind === 'close' && event.generations.includes(generation),
    { kind: 'startup-done', generation },
    'finish a retired worker whose acquire is still in flight',
  )
  before(
    (event) => event.kind === 'claim' && event.generation === generation && event.token === token,
    { ...leak, action: 'claim' },
    'claim a startup lease before the base undo slot is claimed',
  )
  before(
    (event) => startup('claim')(event) && event.generation === generation,
    { ...leak, ticket: ticket + 1, action: 'claim' },
    'attach compensation to an unstarted ticket',
  )
  before(
    (event) => event === leak,
    { kind: 'undo', generation, token },
    'settle the base undo before compensation reports its outcome',
  )
  return variants
}

function startupFaultProbes(trace) {
  const { variants, find, after } = probesFor(trace)
  const fault = find((event) => event.kind === 'fault', 'current projection failure')
  const acquired = find(
    (event) =>
      event.kind === 'startup' && event.generation === fault.generation && event.action === 'acquired',
    'lease that failed projection',
  )
  after(
    (event) => event === fault,
    { ...acquired, action: 'prepared' },
    'prepare an acquired lease after its projection faulted',
  )
  return variants
}

function verifyReplacedStartupView(replay, trace) {
  const start = trace.find((event) => event.kind === 'startup' && event.action === 'start')
  assert.ok(start)
  const published = trace.findIndex(
    (event) => event.kind === 'publish' && event.generation !== start.generation,
  )
  const closing = trace.findIndex(
    (event) => event.kind === 'close' && event.generations.includes(start.generation),
  )
  assert.ok(trace.indexOf(start) < published && published < closing)
  // Branch at real publication, before the scheduler closes the stale dependent.
  // The in-flight driver may return, but its changed capture bars preparation.
  const commands = trace
    .slice(0, published + 1)
    .map((event) => ({ command: wireDirectLifecycle(event) }))
  commands.push({ command: wireDirectLifecycle({ ...start, action: 'acquired' }) })
  commands.push({
    command: wireDirectLifecycle({ ...start, action: 'prepared' }),
    probe: 'prepare from the obsolete optional view before closing its generation',
  })
  checkReplay(replay, commands, 'view replaced during startup')
  return 1
}

function startupIntersectionProbes({ trace, parent, child, faulted, skippedTicket }) {
  const { variants, before, after } = probesFor(trace)
  after(
    (event) => event.kind === 'startup-done' && event.generation === child,
    { kind: 'clean', generation: parent },
    'release the parent while child startup compensation is still required',
  )
  before(
    (event) => event.kind === 'startup' && event.action === 'released' && event.generation === child,
    { kind: 'startup', action: 'released', ticket: skippedTicket, generation: child },
    'report release for a reservation the scheduler skipped',
  )
  before(
    (event) => event.kind === 'finish' && event.generation === faulted,
    { kind: 'startup', action: 'start', ticket: 0, generation: faulted },
    'start a reserved ticket after a synchronous activation fault',
  )
  return variants
}

async function runOrderedNextAbort(api) {
  const { createLifecycleRuntime, defineComponent, defineService, executable, orderedContinuations } =
    api
  const Requests = defineService('cancel ordered next', { run: executable(orderedContinuations()) })
  const controller = new AbortController()
  const reason = new Error('cancel before downstream entry')
  const Provider = defineComponent({ name: 'abort chain', exports: [Requests] }, (ctx) => {
    ctx.provide(Requests)
  })
  const First = defineComponent({ name: 'abort after next', requires: [Requests] }, (ctx) => {
    ctx.use(Requests).run({ key: 'abort', priority: 20 }, (_request, next) => {
      const forwarded = next()
      controller.abort(reason)
      return forwarded
    })
  })
  const released = []
  const Tail = defineComponent({ name: 'unused tail', requires: [Requests] }, (ctx, key) => {
    ctx.acquire({
      acquire: () => key,
      release: (value) => {
        released.push(value)
      },
    })
    ctx.use(Requests).run({ key }, () => assert.fail('A canceled tail must not enter.'))
  })
  const runtime = createLifecycleRuntime({ roots: [Provider, First, Tail], traceLifecycle: true })
  const handles = [
    runtime.install(Provider, undefined),
    runtime.install(First, undefined),
    runtime.install(Tail, 'audit'),
    runtime.install(Tail, 'metrics'),
  ]
  await runtime.settle()
  const host = runtime.bind(Requests, { signal: controller.signal })
  await assert.rejects(host.run('request'), (error) => error === reason)
  const admission = runtime.takeLifecycleTrace()
  const calls = admission.filter(({ kind }) => kind === 'call')
  const entered = admission.filter(({ kind }) => kind === 'ordered-enter')
  const discarded = admission.filter(({ kind }) => kind === 'ordered-discard')
  const drained = admission.filter(({ kind }) => kind === 'ack')
  const forwarded = admission.find(({ kind }) => kind === 'ordered-next')
  const canceled = admission.find(
    ({ kind, call, action }) =>
      kind === 'invocation' && call === calls[0].call && action.kind === 'signal',
  )
  assert.equal(calls.length, 3)
  assert.deepEqual(
    entered.map(({ call }) => call),
    [calls[0].call],
  )
  assert.deepEqual(
    discarded.map(({ call }) => call),
    calls.slice(1).map(({ call }) => call),
  )
  assert.deepEqual(
    drained.map(({ call }) => call).sort((a, b) => a - b),
    calls.map(({ call }) => call),
  )
  assert.ok(forwarded && canceled && admission.indexOf(forwarded) < admission.indexOf(canceled))
  await Promise.all(handles.map((handle) => runtime.dispose(handle)))
  assert.deepEqual(released.sort(), ['audit', 'metrics'])
  const trace = [...admission, ...runtime.takeLifecycleTrace()]
  const probes = [
    {
      index: trace.indexOf(canceled),
      event: discarded[0],
      reason: 'discard the reserved successor while its forwarded work is still authorized',
    },
    {
      index: trace.indexOf(discarded[0]),
      event: { ...discarded[0], kind: 'ordered-enter' },
      reason: 'enter the accepted successor after its parent aborted',
    },
  ]
  return { trace, probes, note: 'ordered continuation canceled before downstream entry' }
}

async function runDetachedOrderedNext(api) {
  const {
    createLifecycleRuntime,
    defineComponent,
    defineService,
    executable,
    operation,
    orderedContinuations,
  } = api
  const Requests = defineService('detached ordered next', { run: executable(orderedContinuations()) })
  const Lease = defineService('scoped business operation', { read: operation() })
  const entered = Promise.withResolvers()
  const resume = Promise.withResolvers()
  let physicallyHeld = false
  const Provider = defineComponent({ name: 'detached chain', exports: [Requests] }, (ctx) => {
    ctx.provide(Requests)
  })
  const First = defineComponent({ name: 'start detached next', requires: [Requests] }, (ctx) => {
    ctx.use(Requests).run({ key: 'outer', priority: 10 }, (_, next) => {
      void next()
      return { kind: 'value', value: 'outer' }
    })
  })
  const Tail = defineComponent(
    { name: 'tail owns a lease', requires: [Requests], resources: [Lease] },
    (ctx) => {
      ctx.use(Requests).run({ key: 'inner' }, async (_, _next, scope) => {
        const lease = await scope.acquire(Lease, {
          acquire() {
            physicallyHeld = true
            return { read: () => physicallyHeld }
          },
          release() {
            physicallyHeld = false
          },
        })
        entered.resolve()
        await resume.promise
        assert.equal(lease.read(), true)
        return { kind: 'value', value: 'inner' }
      })
    },
  )
  const runtime = createLifecycleRuntime({ roots: [Provider, First, Tail], traceLifecycle: true })
  const handles = [Provider, First, Tail].map((component) => runtime.install(component, undefined))
  await runtime.settle()
  const result = runtime.bind(Requests).run('request')
  try {
    assert.equal(
      await Promise.race([entered.promise.then(() => 'entered'), result.then(() => 'finished')]),
      'entered',
    )
    const retired = runtime.dispose(handles[2])
    assert.equal(physicallyHeld, true)
    resume.resolve()
    assert.deepEqual(await result, value('outer'))
    await retired
    assert.equal(physicallyHeld, false)
  } finally {
    resume.resolve()
    await Promise.all(handles.map((handle) => runtime.dispose(handle)))
  }
  const trace = runtime.takeLifecycleTrace()
  const forwarded = trace.find(({ kind }) => kind === 'ordered-next')
  const tail = trace.find(({ kind, index }) => kind === 'ordered-enter' && index === 1)
  const outerEnd = trace.find(
    ({ kind, call, action }) =>
      kind === 'invocation' && call === forwarded?.call && action.kind === 'body-end',
  )
  assert.ok(forwarded && outerEnd && tail && trace.indexOf(outerEnd) < trace.indexOf(tail))
  const probes = [
    {
      index: trace.indexOf(tail),
      event: {
        kind: 'invocation',
        call: forwarded.call,
        action: { kind: 'operation-finish', ticket: forwarded.work },
      },
      reason: 'finish detached work when its exact successor has yet to enter',
    },
  ]
  return { trace, probes, note: 'detached ordered continuation drains after the outer body ends' }
}

export async function verifyDirectLifecycle(api, replay, additionalScenarios = []) {
  const result = await runLifecycle(api)
  const refused = assertReplay(replay, result.trace, lifecycleProbes(result), 'providers and calls')
  const startup = await runStartup(api)
  const startupRefusals = assertReplay(replay, startup.trace, startupProbes(startup), 'pending startup')
  const nested = await runReentrantEffects(api)
  const nestedRefusals = assertReplay(
    replay,
    nested.trace,
    nestedEffectProbes(nested),
    'reentrant effects',
  )
  const dispatch = await runDispatchEvidence(api)
  const dispatchRefusals = assertReplay(
    replay,
    dispatch.events,
    dispatchProbes(dispatch),
    'dispatch admissions',
  )
  const named = await runNamedCallbackEvidence(api)
  const blueGreen = await runManagedBlueGreen(api)
  const nextAbort = await runOrderedNextAbort(api)
  const nextDetached = await runDetachedOrderedNext(api)
  const others = [
    ...additionalScenarios,
    nextAbort,
    nextDetached,
    { trace: named, note: 'legacy named callback' },
    {
      trace: await runDispatchSignalEvidence(api),
      note: 'host signal validation before physical admission',
    },
    { trace: blueGreen, note: 'HTTP and SQLite blue-green handover' },
  ]
  let additionalRefusals = 0
  for (const {
    trace,
    note,
    checkLocalActions,
    checkStartupOutcomes,
    checkStartupFreshness,
    checkPublishedSnapshots,
    probes = [],
  } of others) {
    let variants = new Map()
    if (checkLocalActions) variants = jointInvocationProbes(trace)
    if (checkStartupOutcomes) variants = startupOutcomeProbes(trace)
    if (checkStartupFreshness) variants = startupFaultProbes(trace)
    if (checkPublishedSnapshots) {
      const snapshot = snapshotAuthorityProbes(trace)
      variants = snapshot.variants
      const prefix = trace
        .slice(0, trace.findIndex(snapshot.publish) + 1)
        .filter((event) => event !== snapshot.seal)
      const commands = prefix.map((event) => ({
        command: wireDirectLifecycle(event),
        probe: snapshot.publish(event)
          ? 'publish a generation with a missing sealed member'
          : undefined,
      }))
      checkReplay(replay, commands, note)
      additionalRefusals++
    }
    for (const { index, event, reason } of probes) {
      assert.ok(Number.isInteger(index) && index >= 0 && index <= trace.length)
      const commands = variants.get(index) ?? []
      commands.push({ command: wireDirectLifecycle(event), probe: reason })
      variants.set(index, commands)
    }
    additionalRefusals += assertReplay(replay, trace, variants, note)
    if (checkStartupFreshness) additionalRefusals += verifyReplacedStartupView(replay, trace)
  }
  const intersection = await runStartupIntersection(api)
  const intersectionRefusals = assertReplay(
    replay,
    intersection.trace,
    startupIntersectionProbes(intersection),
    'atomic close across startup compensation',
  )
  const gap = await runInvocationAckGap(api)
  assertReplay(replay, gap.prefix, new Map(), 'scope acknowledgment prefix', false)
  const gapRefusals = assertReplay(replay, gap.trace, ackGapProbes(gap), 'scope acknowledgment gap')
  const count =
    result.trace.length +
    startup.trace.length +
    nested.trace.length +
    dispatch.events.length +
    gap.trace.length +
    intersection.trace.length +
    others.reduce((total, { trace }) => total + trace.length, 0)
  console.log(
    `Rocq joint lifecycle, invocation and startup replay: ${count} runtime actions across ${6 + others.length} traces, ${refused + startupRefusals + nestedRefusals + dispatchRefusals + additionalRefusals + gapRefusals + intersectionRefusals} refused probes.`,
  )
  return count
}
