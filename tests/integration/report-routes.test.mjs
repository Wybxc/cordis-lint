import assert from 'node:assert/strict'
import { once } from 'node:events'
import { createServer } from 'node:http'
import { createRequire } from 'node:module'
import { test } from 'node:test'
import { pathToFileURL } from 'node:url'
import { createQueuedRuntime, createRuntime, definePlan, TransitionRejected } from 'cordis-safe'

const fromExample = createRequire(
  new URL('../../examples/existing-cordis/package.json', import.meta.url),
)
const { Context } = await import(pathToFileURL(fromExample.resolve('cordis')).href)

const preview = '/api/import/preview'
const panel = '/api/panel'
const detached = '/api/detached'
const serving = (handler) => ({ status: 200, body: { handler } })
const unavailable = { status: 404, body: { error: 'route-unavailable' } }
const conflict = { status: 409, body: { error: 'route-conflict' } }

function reply(response, status, body) {
  response.writeHead(status, { 'Content-Type': 'application/json; charset=utf-8' })
  response.end(JSON.stringify(body))
}

function makeHandler(name) {
  return (_request, response) => reply(response, 200, { handler: name })
}

async function openRouter(context, resolve) {
  const server = createServer((request, response) => {
    const route = resolve(request.url?.split('?')[0] ?? '/')
    if (route.kind === 'value') route.handler(request, response)
    else if (route.kind === 'conflict') reply(response, conflict.status, conflict.body)
    else if (route.kind === 'absent') reply(response, unavailable.status, unavailable.body)
    else reply(response, 500, { error: 'unavailable-handler-capability' })
  })
  const listening = once(server, 'listening')
  server.listen(0, '127.0.0.1')
  await listening
  context.after(async () => {
    const closed = once(server, 'close')
    server.close()
    await closed
  })
  const { port } = server.address()
  return async (path) => {
    const response = await fetch(`http://127.0.0.1:${port}${path}`)
    return { status: response.status, body: await response.json() }
  }
}

class DuplicateRoute extends Error {
  constructor(path) {
    super(`Route ${path} already has a handler.`)
    this.path = path
  }
}

function nativeRouteTable() {
  const entries = new Map()
  return {
    register(path, handler) {
      if (entries.has(path)) throw new DuplicateRoute(path)
      entries.set(path, handler)
      return () => {
        if (entries.get(path) === handler) entries.delete(path)
      }
    },
    resolve(path) {
      const handler = entries.get(path)
      return handler ? { kind: 'value', handler } : { kind: 'absent' }
    },
  }
}

async function expectCollision(fiber, path) {
  await assert.rejects(
    async () => fiber,
    (error) => error instanceof DuplicateRoute && error.path === path,
  )
}

test('native Cordis route-contract fixture retains old handlers after registration failure or normal stop', async (context) => {
  const host = new Context()
  const table = nativeRouteTable()
  const get = await openRouter(context, table.resolve)
  const releaseCompetitor = table.register(panel, makeHandler('competitor'))
  let cleanupInstalled = 0

  const mountBatch = (generation) =>
    host.use((ctx) => {
      const releasePreview = table.register(preview, makeHandler(`${generation}:preview`))
      const releasePanel = table.register(panel, makeHandler(`${generation}:panel`))
      ctx.effect(() => {
        cleanupInstalled++
        return () => {
          releasePanel()
          releasePreview()
        }
      })
    })

  assert.deepEqual(await get(preview), unavailable)
  const first = mountBatch('native-v1')
  await expectCollision(first, panel)
  assert.equal(cleanupInstalled, 0)
  assert.deepEqual(await get(preview), serving('native-v1:preview'))
  assert.deepEqual(await get(panel), serving('competitor'))
  await first.dispose()
  assert.deepEqual(await get(preview), serving('native-v1:preview'))

  releaseCompetitor()
  assert.deepEqual(await get(panel), unavailable)
  const replacement = mountBatch('native-v2')
  await expectCollision(replacement, preview)
  assert.equal(cleanupInstalled, 0)
  assert.deepEqual(await get(preview), serving('native-v1:preview'))
  await replacement.dispose()

  // A normally loaded fiber can leave the same kind of orphan by discarding a disposer.
  const mountDetached = (generation) =>
    host.use(() => {
      table.register(detached, makeHandler(generation))
    })
  const unowned = mountDetached('detached-v1')
  await unowned
  assert.deepEqual(await get(detached), serving('detached-v1'))
  await unowned.dispose()
  assert.deepEqual(await get(detached), serving('detached-v1'))
  const nextDetached = mountDetached('detached-v2')
  await expectCollision(nextDetached, detached)
  assert.deepEqual(await get(detached), serving('detached-v1'))
  await nextDetached.dispose()
})

test('managed Cordis route capabilities make the collision explicit and restart with fresh handlers', async (context) => {
  const routes = 'web.routes'
  const capabilities = new Map()
  function component(entries) {
    return {
      requires: [routes],
      provides: [],
      program: entries.map(([slot, value]) => {
        capabilities.set(value, makeHandler(value))
        return { op: 'put', key: routes, slot, value }
      }),
    }
  }
  const runtime = createRuntime(
    definePlan({
      components: {
        web: { requires: [], provides: [routes], program: [{ op: 'provide', key: routes }] },
        competitor: component([[panel, 'competitor']]),
        first: component([
          [preview, 'managed-v1:preview'],
          [panel, 'managed-v1:panel'],
          [detached, 'managed-v1:detached'],
        ]),
        replacement: component([
          [preview, 'managed-v2:preview'],
          [panel, 'managed-v2:panel'],
          [detached, 'managed-v2:detached'],
        ]),
      },
    }),
  )
  const get = await openRouter(context, (path) => {
    const result = runtime.read(routes, path)
    if (result.kind !== 'value') return result
    const handler = capabilities.get(result.value)
    return handler ? { kind: 'value', handler } : { kind: 'unknown-capability' }
  })
  const web = runtime.install('web')
  const competitor = runtime.install('competitor')
  const first = runtime.install('first')
  runtime.settle()
  assert.deepEqual(await get(preview), serving('managed-v1:preview'))
  assert.deepEqual(await get(panel), conflict)
  assert.deepEqual(await get(detached), serving('managed-v1:detached'))
  assert.equal(runtime.snapshot().fibers.find((fiber) => fiber.id === first)?.status, 'active')

  runtime.dispose(first)
  runtime.settle()
  assert.deepEqual(await get(preview), unavailable)
  assert.deepEqual(await get(panel), serving('competitor'))
  assert.deepEqual(await get(detached), unavailable)

  const replacement = runtime.install('replacement')
  runtime.settle()
  assert.deepEqual(await get(preview), serving('managed-v2:preview'))
  assert.deepEqual(await get(panel), conflict)
  assert.deepEqual(await get(detached), serving('managed-v2:detached'))
  runtime.dispose(competitor)
  runtime.settle()
  assert.deepEqual(await get(panel), serving('managed-v2:panel'))

  runtime.dispose(replacement)
  runtime.settle()
  assert.deepEqual(await Promise.all([preview, panel, detached].map(get)), [
    unavailable,
    unavailable,
    unavailable,
  ])
  assert.equal(runtime.snapshot().fibers.find((fiber) => fiber.id === web)?.status, 'active')
})

test('a contested service has an explicit queued handover instead of leaving a live fallback idle', async (context) => {
  const remote = 'reportRemote'
  const audit = 'reportAudit'
  const endpoint = '/api/remote'
  const consumerEndpoint = '/api/remote-client'
  const handlers = new Map(
    ['primary', 'alternate', 'connected'].map((name) => [name, makeHandler(name)]),
  )
  const host = new Context()
  let alternateAttempts = 0
  const startupWarnings = []

  const nativeGet = await openRouter(context, (path) => {
    const handler = path === endpoint && handlers.get(host.get(remote))
    return handler ? { kind: 'value', handler } : { kind: 'absent' }
  })
  const nativePrimary = host.use((ctx) => {
    ctx.provide(remote, 'primary')
  })
  await nativePrimary
  const nativeAlternate = host.use((ctx) => {
    alternateAttempts++
    try {
      ctx.provide(remote, 'alternate')
    } catch (error) {
      startupWarnings.push(error.message)
    }
    ctx.provide('reportFallbackRunning', true)
  })
  await nativeAlternate
  assert.equal(startupWarnings.length, 1)
  assert.match(startupWarnings[0], /reportRemote.*registered/)
  assert.equal(host.get('reportFallbackRunning'), true)
  assert.deepEqual(await nativeGet(endpoint), serving('primary'))
  await nativePrimary.dispose()
  await nativeAlternate.await()
  assert.deepEqual(await nativeGet(endpoint), unavailable)
  assert.equal(host.get('reportFallbackRunning'), true)
  assert.equal(alternateAttempts, 1)
  await nativeAlternate.restart()
  assert.equal(alternateAttempts, 2)
  assert.deepEqual(await nativeGet(endpoint), serving('alternate'))
  await nativeAlternate.dispose()

  const runtime = createQueuedRuntime(
    definePlan({
      components: {
        audit: {
          requires: [],
          provides: [audit],
          program: [{ op: 'provide', key: audit }],
        },
        primary: {
          requires: [],
          provides: [remote],
          program: [{ op: 'provide', key: remote, initial: { handler: 'primary' } }],
        },
        alternate: {
          requires: [audit],
          provides: [remote],
          program: [
            { op: 'put', key: audit, slot: 'alternate-started', value: true },
            { op: 'provide', key: remote, initial: { handler: 'alternate' } },
          ],
        },
        consumer: {
          requires: [remote],
          provides: [],
          program: [{ op: 'put', key: remote, slot: 'consumer', value: 'connected' }],
        },
      },
    }),
  )
  const managedGet = await openRouter(context, (path) => {
    if (path !== endpoint && path !== consumerEndpoint) return { kind: 'absent' }
    const result = runtime.read(remote, path === endpoint ? 'handler' : 'consumer')
    if (result.kind !== 'value') return result
    const handler = handlers.get(result.value)
    return handler ? { kind: 'value', handler } : { kind: 'unknown-capability' }
  })
  runtime.enqueue('audit')
  const primaryTicket = runtime.enqueue('primary')
  const consumerTicket = runtime.enqueue('consumer')
  const loaded = runtime.settle().flatMap(({ event }) => (event.kind === 'admitted' ? [event] : []))
  const primary = loaded.find((event) => event.ticket === primaryTicket)?.fiber
  const consumer = loaded.find((event) => event.ticket === consumerTicket)?.fiber
  assert.notEqual(primary, undefined)
  assert.notEqual(consumer, undefined)
  const oldProvision = runtime.inspect().fibers.find((fiber) => fiber.id === consumer)
    ?.view[0]?.provision
  assert.notEqual(oldProvision, undefined)
  assert.deepEqual(await managedGet(endpoint), serving('primary'))
  assert.deepEqual(await managedGet(consumerEndpoint), serving('connected'))

  assert.throws(
    () => runtime.enqueue('alternate'),
    (error) => error instanceof TransitionRejected && error.code === 'provision-conflict',
  )
  assert.deepEqual(runtime.read(audit, 'alternate-started'), { kind: 'absent' })
  runtime.dispose(primary)
  const replacement = runtime.enqueue('alternate')
  assert.equal(runtime.admit(), undefined)
  assert.deepEqual(runtime.read(audit, 'alternate-started'), { kind: 'absent' })
  const changes = runtime.settle()
  assert.ok(changes.some(({ event }) => event.kind === 'admitted' && event.ticket === replacement))
  const newProvision = runtime.inspect().fibers.find((fiber) => fiber.id === consumer)
    ?.view[0]?.provision
  assert.notEqual(newProvision, undefined)
  assert.notEqual(newProvision, oldProvision)
  assert.deepEqual(await managedGet(endpoint), serving('alternate'))
  assert.deepEqual(await managedGet(consumerEndpoint), serving('connected'))
  assert.deepEqual(runtime.read(audit, 'alternate-started'), { kind: 'value', value: true })
})

test('a native context guard loses the route on dependency restart while managed startup replays it', async (context) => {
  const key = 'reportWeb'
  const path = '/api/settings'
  const host = new Context()
  const contexts = []
  const seen = new WeakSet()
  const generations = []
  const provider = host.use((ctx) => {
    const table = nativeRouteTable()
    const generation = generations.push(table)
    ctx.provide(key, { ...table, generation })
  })
  const guarded = host.use({
    inject: [key],
    apply(ctx) {
      contexts.push(ctx)
      ctx.provide('reportSettingsRunning', true)
      if (seen.has(ctx)) return
      seen.add(ctx)
      const web = ctx.get(key)
      const release = web.register(path, makeHandler(`native-settings-${web.generation}`))
      ctx.effect(() => release)
    },
  })
  const nativeGet = await openRouter(
    context,
    (slot) => host.get(key)?.resolve(slot) ?? { kind: 'absent' },
  )
  try {
    await provider
    await guarded
    assert.deepEqual(await nativeGet(path), serving('native-settings-1'))
    await provider.restart()
    await guarded.await()
    assert.equal(contexts.length, 2)
    assert.equal(contexts[0], contexts[1])
    assert.equal(generations.length, 2)
    assert.deepEqual(generations[0].resolve(path), { kind: 'absent' })
    assert.deepEqual(generations[1].resolve(path), { kind: 'absent' })
    assert.equal(host.get('reportSettingsRunning'), true)
    assert.deepEqual(await nativeGet(path), unavailable)
  } finally {
    await guarded.dispose()
    await provider.dispose()
  }

  const runtime = createRuntime(
    definePlan({
      components: {
        web: {
          requires: [],
          provides: [key],
          program: [{ op: 'provide', key }],
        },
        settings: {
          requires: [key],
          provides: [],
          program: [{ op: 'put', key, slot: path, value: 'settings' }],
        },
      },
    }),
  )
  const web = runtime.install('web')
  const settings = runtime.install('settings')
  runtime.settle()
  const handlers = new Map()
  const binding = () => runtime.inspect().bindings.find((item) => item.key === key)
  function bindSettingsHandler(name) {
    const current = binding()
    assert.ok(current)
    const contributions = current.entries.filter((entry) => entry.slot === path)
    assert.equal(contributions.length, 1)
    handlers.set(current.provision, makeHandler(name))
    return { provision: current.provision, token: contributions[0].token }
  }
  const managedGet = await openRouter(context, (slot) => {
    const result = runtime.read(key, slot)
    if (result.kind !== 'value') return result
    const handler = result.value === 'settings' ? handlers.get(binding()?.provision) : undefined
    return handler ? { kind: 'value', handler } : { kind: 'unknown-capability' }
  })
  const first = bindSettingsHandler('managed-settings-1')
  assert.deepEqual(await managedGet(path), serving('managed-settings-1'))

  runtime.restart(web)
  runtime.settle()
  const second = bindSettingsHandler('managed-settings-2')
  assert.notEqual(second.provision, first.provision)
  assert.notEqual(second.token, first.token)
  const consumer = runtime.inspect().fibers.find((item) => item.id === settings)
  assert.equal(consumer?.status, 'active')
  assert.deepEqual(consumer?.view, [{ key, provision: second.provision }])
  assert.deepEqual(await managedGet(path), serving('managed-settings-2'))
  runtime.dispose(settings)
  runtime.settle()
  assert.deepEqual(await managedGet(path), unavailable)
})
