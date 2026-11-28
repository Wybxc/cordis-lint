import assert from 'node:assert/strict'
import { once } from 'node:events'
import { createServer } from 'node:http'
import { createRequire } from 'node:module'
import { test } from 'node:test'
import { createLifecycleRuntime, defineComponent, defineRegistryService } from 'cordis-safe'

const requireNative = createRequire(
  new URL('../../examples/existing-cordis/package.json', import.meta.url),
)
const { Context } = requireNative('cordis')

const preview = '/preview'
const panel = '/panel'
const incumbent = { handler: 'incumbent' }
const absent = { status: 404, body: { error: 'route unavailable' } }
const served = (body) => ({ status: 200, body })

class Collision extends Error {
  constructor(path) {
    super(`Route ${path} already occupied.`)
  }
}

function hostTable(generation, blocked) {
  const routes = new Map()
  if (blocked) routes.set(panel, () => incumbent)
  return {
    generation,
    register(path, handler) {
      if (routes.has(path)) throw new Collision(path)
      routes.set(path, handler)
      return () => {
        if (routes.get(path) === handler) routes.delete(path)
      }
    },
    dispatch(path) {
      const handler = routes.get(path)
      return handler ? { kind: 'value', value: handler() } : { kind: 'absent' }
    },
    clear() {
      routes.clear()
    },
  }
}

function registerBatch(generation, register) {
  register(preview, () => ({ handler: 'preview', generation }))
  register(panel, () => ({ handler: 'panel', generation }))
}

async function serve(context, dispatch) {
  const server = createServer(async (request, response) => {
    let result
    try {
      const answer = await dispatch(request.url)
      result = answer.kind === 'value' ? served(answer.value) : absent
    } catch (error) {
      result = { status: 500, body: { error: String(error) } }
    }
    response.writeHead(result.status, { 'Content-Type': 'application/json' })
    response.end(JSON.stringify(result.body))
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

test('P2 native Cordis retains the failed collision after a provider swap while the direct plugin retries', async (context) => {
  const native = new Context()
  const nativeService = 'migrationRoutes'
  const nativeOld = hostTable(1, true)
  let nativeProvider = native.use((ctx) => {
    ctx.provide(nativeService, nativeOld)
  })
  await nativeProvider
  const nativeGet = await serve(
    context,
    (path) => native.get(nativeService)?.dispatch(path) ?? { kind: 'absent' },
  )
  let nativeAttempts = 0
  const nativePlugin = native.use({
    inject: [nativeService],
    apply(ctx) {
      nativeAttempts++
      const table = ctx.get(nativeService)
      const releases = []
      registerBatch(table.generation, (key, handler) => releases.push(table.register(key, handler)))
      ctx.effect(() => () => {
        for (const release of releases.reverse()) release()
      })
    },
  })
  context.after(async () => {
    await nativePlugin.dispose()
    await nativeProvider.dispose()
  })

  await assert.rejects(async () => nativePlugin, Collision)
  assert.deepEqual(await nativeGet(preview), served({ handler: 'preview', generation: 1 }))
  assert.deepEqual(await nativeGet(panel), served(incumbent))
  await nativeProvider.dispose()
  const nativeReplacement = hostTable(2, false)
  nativeProvider = native.use((ctx) => {
    ctx.provide(nativeService, nativeReplacement)
  })
  await nativeProvider
  await assert.rejects(async () => nativePlugin, Collision)
  assert.equal(nativeAttempts, 1)
  assert.deepEqual(await nativeGet(preview), absent)
  assert.deepEqual(await nativeGet(panel), absent)

  await nativePlugin.update()
  await nativePlugin
  assert.equal(nativeAttempts, 2)
  assert.deepEqual(await nativeGet(preview), served({ handler: 'preview', generation: 2 }))
  assert.deepEqual(await nativeGet(panel), served({ handler: 'panel', generation: 2 }))

  const Routes = defineRegistryService('migration routes')
  let selectedTable
  let generation = 0
  const Provider = defineComponent({ name: 'host routes', exports: [Routes] }, (ctx) => {
    const version = ++generation
    selectedTable = ctx.acquire({
      acquire: () => hostTable(version, version === 1),
      release: (table) => table.clear(),
    })
    ctx.provide(Routes)
    if (version === 1) ctx.use(Routes).register(panel, () => incumbent)
  })
  let managedAttempts = 0
  const Plugin = defineComponent({ name: 'managed batch', requires: [Routes] }, (ctx) => {
    managedAttempts++
    const table = selectedTable
    const routes = ctx.use(Routes)
    registerBatch(table.generation, (key, handler) => {
      ctx.acquire({
        acquire: () => table.register(key, handler),
        release: (reverse) => reverse(),
      })
      routes.register(key, handler)
    })
  })

  const runtime = createLifecycleRuntime({ roots: [Provider, Plugin] })
  const provider = runtime.install(Provider, undefined)
  const plugin = runtime.install(Plugin, undefined)
  context.after(async () => {
    await runtime.dispose(plugin)
    await runtime.dispose(provider)
  })
  await runtime.settle()
  const get = await serve(context, (path) => runtime.dispatch(Routes, path, undefined))
  const pluginState = () =>
    runtime.inspect().instances.find(({ component }) => component === 'managed batch')
  const managedOld = selectedTable
  const failed = pluginState()
  assert.equal(failed.phase, 'failed')
  assert.ok(failed.failure instanceof Collision)
  assert.equal(managedAttempts, 1)
  assert.deepEqual(await get(preview), absent)
  assert.deepEqual(managedOld.dispatch(preview), { kind: 'absent' })
  assert.deepEqual(await get(panel), served(incumbent))

  await runtime.restart(provider)
  await runtime.settle()
  const recovered = pluginState()
  assert.equal(recovered.instance, failed.instance)
  assert.equal(recovered.phase, 'active')
  assert.equal(recovered.failure, undefined)
  assert.equal(managedAttempts, 2)
  assert.deepEqual(await get(preview), served({ handler: 'preview', generation: 2 }))
  assert.deepEqual(await get(panel), served({ handler: 'panel', generation: 2 }))

  await runtime.dispose(plugin)
  assert.deepEqual(await get(preview), absent)
  assert.deepEqual(await get(panel), absent)
  assert.deepEqual(selectedTable.dispatch(preview), { kind: 'absent' })
  assert.deepEqual(selectedTable.dispatch(panel), { kind: 'absent' })
})
