import assert from 'node:assert/strict'
import { createHash } from 'node:crypto'
import { cp, mkdir, readFile, writeFile } from 'node:fs/promises'
import { createRequire } from 'node:module'
import { join } from 'node:path'
import { pathToFileURL } from 'node:url'

import { callback, createLifecycleRuntime, defineComponent, defineService } from 'cordis-safe'
import { createHost } from '../../dsh-free-search-settings/fixture/published-host.mjs'

const work = process.env.DSH_HOME
assert.ok(work, 'Start this case with the DSH fixture launcher.')
const require = createRequire(import.meta.url)
const pluginPath = require.resolve('dsh-whale-widget')
const sha = (bytes) => createHash('sha256').update(bytes).digest('hex')
assert.equal(
  sha(await readFile(pluginPath)),
  '9f7ec013f56fc4f102ad4f739bd254ad247c66f023ae6f7e00bb0ff425c79485',
)
// Preserve the upstream CommonJS package boundary inside the temporary profile.
const upstream = new URL('../../../formal/cordis-rocq/edsl/', import.meta.url)
const adapter = join(work, 'whale-edsl')
await mkdir(join(adapter, 'dsh'), { recursive: true })
await writeFile(join(adapter, 'package.json'), '{"type":"commonjs"}')
await cp(new URL('runtime/', upstream), join(adapter, 'runtime'), { recursive: true })
await cp(new URL('dsh/whale/', upstream), join(adapter, 'dsh', 'whale'), { recursive: true })
process.env.WHALE_ORIG = pluginPath
const plugin = require(pluginPath)
const native = plugin.default ?? plugin
const engine = require(join(adapter, 'dsh', 'whale', 'engine.cjs'))
const { PATHS, EVENTS, ROOT_EVENTS } = await import(
  pathToFileURL(join(adapter, 'dsh', 'whale', 'index.mjs')).href
)
const widget = '/dsh-whale/widget.js'
async function within(promise) {
  let timeout
  const deadline = new Promise((_, reject) => {
    timeout = setTimeout(() => reject(new Error('Expected DSH work did not complete')), 10_000)
    timeout.unref()
  })
  try {
    return await Promise.race([promise, deadline])
  } finally {
    clearTimeout(timeout)
  }
}

async function client(host) {
  const origin = host.root.webServer.getOrigin()
  const authentication = await fetch(host.root.connection.authenticatedUrl(origin), {
    redirect: 'manual',
  })
  assert.equal(authentication.status, 303)
  const cookie = authentication.headers
    .getSetCookie()
    .map((entry) => entry.split(';')[0])
    .join('; ')
  assert.ok(cookie)
  return async () => {
    const response = await fetch(new URL(widget, origin), {
      headers: { cookie },
      redirect: 'manual',
      signal: AbortSignal.timeout(10_000),
    })
    return { status: response.status, bytes: Buffer.from(await response.arrayBuffer()) }
  }
}

function indexRows(host) {
  const table = []
  host.root.emit('webserver/index-inject', table, { principal: { kind: 'owner' } })
  return table.filter(({ text, src }) => text?.includes(widget) || src === widget)
}

const stock = await createHost(work, 'whale-stock')
let baseline
let stockRow
try {
  await stock.root.plugin(native)
  const request = await client(stock)
  baseline = await within(request())
  assert.equal(baseline.status, 200)
  assert.ok(baseline.bytes.length > 1_000)
  const stockRows = indexRows(stock)
  assert.equal(stockRows.length, 1)
  stockRow = stockRows[0]
} finally {
  await stock.close()
}

const host = await createHost(work, 'whale-managed')
const Routes = defineService('Whale HTTP', { get: callback() })
const OuterAlive = defineService('Whale index and record', {})
const Router = defineComponent({ name: 'Whale ingress', exports: [Routes] }, (ctx) =>
  ctx.provide(Routes),
)
const started = Promise.withResolvers()
const finish = Promise.withResolvers()
const effects = []
let record
const Outer = defineComponent({ name: 'Whale outer resource', exports: [OuterAlive] }, (ctx) => {
  record = ctx.acquire({
    acquire: () => engine.root.acquire(ROOT_EVENTS),
    release: (value) => engine.root.release(value),
  })
  ctx.acquire({
    acquire: () => ({ remove: host.root.on(ROOT_EVENTS[0], record.listeners.get(ROOT_EVENTS[0])[0]) }),
    release: ({ remove }) => remove(),
  })
  ctx.provide(OuterAlive)
})
const Core = defineComponent({ name: 'Whale core', requires: [Routes, OuterAlive] }, (ctx, label) => {
  const resource = ctx.acquire({
    acquire() {
      return engine.core.acquire(
        record,
        {
          credentials: host.root.credentials,
          connection: host.root.connection,
        },
        PATHS,
        EVENTS,
      )
    },
    release(value) {
      engine.core.release(value)
      effects.push('release:' + label)
    },
  })
  ctx.use(Routes).get(widget, async ({ request, response }) => {
    effects.push('enter:' + label)
    if (label === 'old') {
      started.resolve()
      await finish.promise
    }
    assert.ok(!effects.includes('release:' + label))
    await resource.routes.get(widget)(request, response)
    effects.push('leave:' + label)
  })
})
const traceFile = process.env.CORDIS_DSH_CHRONOLOGY
const runtime = createLifecycleRuntime({
  roots: [Router, Outer, Core],
  traceRetirementScheduling: Boolean(traceFile),
})
const binding = runtime.bind(Routes)
const router = runtime.install(Router, undefined)
const outer = runtime.install(Outer, undefined)
const old = runtime.install(Core, 'old')
const oldGeneration = runtime
  .inspect()
  .instances.find(({ component }) => component === 'Whale core')?.generation
assert.ok(Number.isSafeInteger(oldGeneration))
let fresh
let ingress
let held
try {
  ingress = await host.root.plugin((ctx) => {
    ctx.effect(() =>
      host.root.webServer.register({
        kind: 'exact',
        path: widget,
        async handler(request, response) {
          if (!host.root.connection.authorizeIndex(request, response)) return
          const result = await binding.get(widget, { request, response })
          if (result.kind === 'absent') response.writeHead(404).end()
          if (result.kind === 'conflict') response.writeHead(409).end()
        },
      }),
    )
  })
  const request = await client(host)
  assert.deepEqual(indexRows(host), [stockRow])
  held = within(request())
  void held.catch(() => {})
  await within(started.promise)
  const oldRetired = runtime.dispose(old)
  assert.deepEqual(effects, ['enter:old'])
  assert.deepEqual(indexRows(host), [stockRow])
  assert.equal((await within(request())).status, 404)
  fresh = runtime.install(Core, 'fresh')
  assert.deepEqual(await within(request()), baseline)
  assert.deepEqual(effects, ['enter:old', 'enter:fresh', 'leave:fresh'])
  assert.deepEqual(indexRows(host), [stockRow])
  finish.resolve()
  assert.deepEqual(await held, baseline)
  await within(oldRetired)
  assert.deepEqual(effects, ['enter:old', 'enter:fresh', 'leave:fresh', 'leave:old', 'release:old'])
  assert.deepEqual(indexRows(host), [stockRow])
  await runtime.dispose(fresh)
  fresh = undefined
  assert.deepEqual(effects, [
    'enter:old',
    'enter:fresh',
    'leave:fresh',
    'leave:old',
    'release:old',
    'release:fresh',
  ])
  assert.deepEqual(indexRows(host), [stockRow])
  await runtime.dispose(outer)
  assert.equal(indexRows(host).length, 0)
  assert.deepEqual(runtime.inspect().cleanupFailures, [])
  console.log(
    JSON.stringify(
      { widgetBytes: baseline.bytes.length, sha256: sha(baseline.bytes), effects },
      null,
      2,
    ),
  )
} finally {
  finish.resolve()
  await held?.catch(() => {})
  if (fresh) await runtime.dispose(fresh)
  await runtime.dispose(old)
  await runtime.dispose(outer)
  await runtime.dispose(router)
  await ingress?.dispose()
  await host.close()
}

assert.deepEqual(runtime.inspect(), { instances: [], cleanupFailures: [] })
if (traceFile) {
  await writeFile(traceFile, JSON.stringify({ trace: runtime.takeChronologicalTrace(), oldGeneration }))
}
