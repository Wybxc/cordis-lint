import assert from 'node:assert/strict'
import { once } from 'node:events'
import { createServer } from 'node:http'
import { createRequire } from 'node:module'
import { test } from 'node:test'
import { pathToFileURL } from 'node:url'
import { createRuntime, definePlan } from 'cordis-safe'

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
