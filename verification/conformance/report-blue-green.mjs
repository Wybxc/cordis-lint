import assert from 'node:assert/strict'
import { once } from 'node:events'
import { mkdtempSync, rmSync } from 'node:fs'
import { createServer } from 'node:http'
import { tmpdir } from 'node:os'
import { join } from 'node:path'
import { DatabaseSync } from 'node:sqlite'

export const commands = '/api/mobile/v1/commands'
export const health = '/healthz'
export const healthy = { status: 200, body: { status: 'ok' } }
export const missing = { status: 404, body: { error: 'route-unavailable' } }

export async function openBlueGreenRouter(dispatch) {
  const server = createServer(async (request, response) => {
    try {
      const url = new URL(request.url, 'http://localhost')
      const result = await dispatch(url.pathname, url.searchParams.has('hold'))
      if (result.kind === 'value') {
        response.writeHead(200, { 'Content-Type': 'application/json' })
        response.end(JSON.stringify(result.value))
      } else {
        const code = result.kind === 'conflict' ? 409 : 404
        response.writeHead(code, { 'Content-Type': 'application/json' })
        response.end(JSON.stringify(code === 404 ? missing.body : { error: 'route-conflict' }))
      }
    } catch (error) {
      response.writeHead(500, { 'Content-Type': 'application/json' })
      response.end(JSON.stringify({ error: String(error) }))
    }
  })
  const listening = once(server, 'listening')
  server.listen(0, '127.0.0.1')
  await listening
  const { port } = server.address()
  return {
    async get(path) {
      const response = await fetch(`http://127.0.0.1:${port}${path}`)
      return { status: response.status, body: await response.json() }
    },
    async close() {
      const closed = once(server, 'close')
      server.close()
      await closed
    },
  }
}

export async function runManagedBlueGreen(api) {
  const { callback, createLifecycleRuntime, defineComponent, defineService, operation } = api
  const scratch = mkdtempSync(join(tmpdir(), 'cordis-blue-green-'))
  const filename = join(scratch, 'commands.sqlite')
  const opened = []
  const closed = []
  const blueEntered = Promise.withResolvers()
  const releaseBlueRequest = Promise.withResolvers()
  const greenOpened = Promise.withResolvers()
  const publishGreen = Promise.withResolvers()

  const Routes = defineService('mobile routes', {
    get: callback({ key: (path, priority) => ({ key: path, priority }) }),
  })
  const DeploymentDatabase = defineService('deployment database', { read: operation() })
  const Router = defineComponent({ name: 'mobile HTTP router', exports: [Routes] }, (ctx) => {
    ctx.provide(Routes)
    ctx.use(Routes).get(health, 0, () => healthy.body)
  })
  const Deployment = defineComponent(
    { name: 'mobile deployment', requires: [Routes], provides: [DeploymentDatabase] },
    (ctx, { generation, priority }) => {
      ctx.provideAsync(DeploymentDatabase, {
        async acquire(signal) {
          await Promise.resolve()
          signal.throwIfAborted()
          const db = new DatabaseSync(filename, { readOnly: true })
          opened.push({ generation, db })
          if (generation === 'green') {
            greenOpened.resolve()
            await publishGreen.promise
          }
          return db
        },
        operations(db) {
          const read = db.prepare('SELECT command FROM commands WHERE generation = ?')
          return { read: () => read.get(generation).command }
        },
        release(db) {
          db.close()
          closed.push({ generation, db })
        },
      })
      ctx.use(Routes).get(commands, priority, async (hold, scope) => {
        const database = scope.use(DeploymentDatabase)
        const before = database.read()
        if (hold) {
          blueEntered.resolve(before)
          await releaseBlueRequest.promise
        }
        return { before, after: database.read() }
      })
    },
  )
  const runtime = createLifecycleRuntime({ roots: [Router, Deployment], traceLifecycle: true })
  const bind = runtime.bind(Routes)
  const live = new Set()
  function install(component, config) {
    const handle = runtime.install(component, config)
    live.add(handle)
    return handle
  }
  async function dispose(handle) {
    await runtime.dispose(handle)
    live.delete(handle)
  }
  const serving = (command) => ({ status: 200, body: { before: command, after: command } })
  const blueValue = 'sync blue commands'
  const greenValue = 'sync green commands'
  let http
  let heldRequest
  let retiringBlue

  try {
    const seed = new DatabaseSync(filename)
    try {
      seed.exec('CREATE TABLE commands (generation TEXT PRIMARY KEY, command TEXT NOT NULL)')
      const insert = seed.prepare('INSERT INTO commands VALUES (?, ?)')
      insert.run('blue', blueValue)
      insert.run('green', greenValue)
    } finally {
      seed.close()
    }

    const router = install(Router, undefined)
    const blue = install(Deployment, { generation: 'blue', priority: 1 })
    await runtime.settle()
    http = await openBlueGreenRouter((path, hold) => bind.get(path, 0, hold))
    const routerGeneration = () =>
      runtime.inspect().instances.find(({ component }) => component === 'mobile HTTP router').generation
    const initialRouter = routerGeneration()
    assert.deepEqual(await http.get(health), healthy)
    assert.deepEqual(await http.get(commands), serving(blueValue))

    heldRequest = http.get(`${commands}?hold`)
    assert.equal(await Promise.race([blueEntered.promise, heldRequest]), blueValue)

    const green = install(Deployment, { generation: 'green', priority: 2 })
    const ready = runtime.settle()
    assert.equal(
      await Promise.race([greenOpened.promise.then(() => 'opened'), ready.then(() => 'settled')]),
      'opened',
    )
    assert.deepEqual(
      opened.map(({ generation }) => generation),
      ['blue', 'green'],
    )
    assert.notEqual(opened[0].db, opened[1].db)
    assert.deepEqual(closed, [])
    assert.deepEqual(await http.get(commands), serving(blueValue))

    publishGreen.resolve()
    await ready
    assert.deepEqual(await http.get(commands), serving(greenValue))
    assert.deepEqual(closed, [])

    retiringBlue = dispose(blue)
    assert.deepEqual(await http.get(commands), serving(greenValue))
    assert.deepEqual(await http.get(health), healthy)
    assert.deepEqual(closed, [])
    releaseBlueRequest.resolve()
    assert.deepEqual(await heldRequest, serving(blueValue))
    await retiringBlue
    assert.deepEqual(closed, [opened[0]])
    assert.deepEqual(await http.get(commands), serving(greenValue))

    await dispose(green)
    assert.deepEqual(closed, opened)
    assert.deepEqual(await http.get(commands), missing)
    assert.deepEqual(await http.get(health), healthy)
    assert.equal(routerGeneration(), initialRouter)
    await dispose(router)
    assert.deepEqual(runtime.inspect().instances, [])
    assert.deepEqual(runtime.inspect().cleanupFailures, [])
    return Object.freeze(runtime.takeLifecycleTrace())
  } finally {
    releaseBlueRequest.resolve()
    publishGreen.resolve()
    await Promise.allSettled([heldRequest, retiringBlue])
    try {
      for (const handle of [...live].reverse()) await dispose(handle)
    } finally {
      try {
        await http?.close()
      } finally {
        rmSync(scratch, { force: true, recursive: true })
      }
    }
  }
}
