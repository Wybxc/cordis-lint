import assert from 'node:assert/strict'
import { createHash } from 'node:crypto'
import { getDefaultResultOrder, setDefaultResultOrder } from 'node:dns'
import { mkdir, readFile, writeFile } from 'node:fs/promises'
import { createRequire } from 'node:module'
import { join } from 'node:path'

import {
  callback,
  createLayeredValue,
  createLifecycleRuntime,
  defineComponent,
  defineIdentityKey,
  defineService,
} from 'cordis-safe'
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
// Read the exact pinned upstream recorder sources. The fixture supplies its own
// declaration of the registration shapes that the real plugin must produce.
const recorderRevision = 'c7c69077f40021ad19ded9449a8c3f5f65ca11f7'
const recorderSources = new URL('../../../formal/cordis-rocq/edsl/dsh/whale/', import.meta.url)
const recorderHashes = {
  'engine.cjs': '230dd140fd3f8756be536820d7d568fced199a203eae35b9b581e82ccea17c3a',
  'root.cjs': '4492fca5de2588c2632f3b0840e46439ca17fa55827d3dbd1cf6edf86a529e51',
  'core.cjs': '2bf74dba1791cb69070b49957b1f49e64fac3e61fd7b504cbf853ef33e158f3b',
}
const recorder = join(work, 'whale-recorder')
await mkdir(recorder)
for (const [file, expected] of Object.entries(recorderHashes)) {
  const bytes = await readFile(new URL(file, recorderSources))
  assert.equal(
    sha(bytes),
    expected,
    `Unexpected upstream Whale recorder ${file}; expected ${recorderRevision}.`,
  )
  await writeFile(join(recorder, file), bytes)
}
process.env.WHALE_ORIG = pluginPath
const recordRoot = require(join(recorder, 'root.cjs'))
const recordCore = require(join(recorder, 'core.cjs'))
const indexEvent = 'webserver/index-inject'
const coreEvents = ['subagent/start', 'subagent/end', 'session/event', 'session/disposed']
const corePaths = [
  'image.png',
  'rua.gif',
  'balance.json',
  'last-turn.json',
  'size.json',
  'wait.json',
  'about.json',
  'update-check.json',
  'usage-records.json',
  'balance-adjustments.json',
  'usage-settings.json',
  'api-models.json',
  'roles.json',
  'role-pin.json',
  'role-delete.json',
  'role-image.png',
  'audio.json',
  'audio-fragment',
  'audio-fragment.wav',
  'sound/press.mp3',
  'sound/release.mp3',
  'bubble.json',
  'bubble-imgs.json',
  'bubble-img-upload.json',
  'bubble-img.png',
  'widget.js',
].map((path) => '/dsh-whale/' + path)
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
  host.root.emit(indexEvent, table, { principal: { kind: 'owner' } })
  return table.filter(({ text, src }) => text?.includes(widget) || src === widget)
}

const dnsBase = 'verbatim'
const whaleDnsOrder = 'ipv4first'
const stock = await createHost(work, 'whale-stock')
let baseline
let stockRow
let nativeDnsAfterUnload
try {
  setDefaultResultOrder(dnsBase)
  const plugin = require(pluginPath)
  assert.equal(getDefaultResultOrder(), whaleDnsOrder)
  const native = await stock.root.plugin(plugin.default ?? plugin)
  const request = await client(stock)
  baseline = await within(request())
  assert.equal(baseline.status, 200)
  assert.equal(sha(baseline.bytes), '7b9ac4808896b68f835d2924217193ecf57f840f872fb4ea84ca028ae7172deb')
  const stockRows = indexRows(stock)
  assert.equal(stockRows.length, 1)
  stockRow = stockRows[0]
  await native.dispose()
  nativeDnsAfterUnload = getDefaultResultOrder()
  assert.equal(nativeDnsAfterUnload, whaleDnsOrder)
} finally {
  await stock.close()
  // The recorder reuses the cached plugin below. Reset its one-time load effect
  // before the managed owner captures its own baseline.
  setDefaultResultOrder(dnsBase)
}

const host = await createHost(work, 'whale-managed')
assert.equal(getDefaultResultOrder(), dnsBase)
const dnsOrder = createLayeredValue({
  key: defineIdentityKey('Whale DNS result order'),
  read: getDefaultResultOrder,
  write: setDefaultResultOrder,
})
const Routes = defineService('Whale HTTP', { get: callback() })
const OuterAlive = defineService('Whale index listener', {})
const Router = defineComponent({ name: 'Whale ingress', exports: [Routes] }, (ctx) =>
  ctx.provide(Routes),
)
const started = Promise.withResolvers()
const finish = Promise.withResolvers()
const effects = []
const Outer = defineComponent({ name: 'Whale outer resource', exports: [OuterAlive] }, (ctx) => {
  ctx.acquire(dnsOrder.layer({ value: whaleDnsOrder, priority: 0 }))
  const recording = ctx.acquire({
    acquire: () => recordRoot.acquire([indexEvent]),
    release: (value) => recordRoot.release(value),
  })
  ctx.acquire({
    acquire: () => ({ remove: host.root.on(indexEvent, recording.listeners.get(indexEvent)[0]) }),
    release: ({ remove }) => remove(),
  })
  ctx.provide(OuterAlive)
})
const Core = defineComponent({ name: 'Whale core', requires: [Routes, OuterAlive] }, (ctx, label) => {
  const resource = ctx.acquire({
    acquire() {
      return recordCore.acquire(
        {
          credentials: host.root.credentials,
          connection: host.root.connection,
        },
        corePaths,
        coreEvents,
      )
    },
    release(value) {
      recordCore.release(value)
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
  assert.equal(getDefaultResultOrder(), whaleDnsOrder)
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
  assert.equal(getDefaultResultOrder(), whaleDnsOrder)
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
  assert.deepEqual(effects, [
    'enter:old',
    'enter:fresh',
    'leave:fresh',
    'leave:old',
    'release:old',
    'release:fresh',
  ])
  assert.deepEqual(indexRows(host), [stockRow])
  assert.equal(getDefaultResultOrder(), whaleDnsOrder)
  await runtime.dispose(outer)
  assert.equal(indexRows(host).length, 0)
  const managedDnsAfterUnload = getDefaultResultOrder()
  assert.equal(managedDnsAfterUnload, dnsBase)
  assert.deepEqual(runtime.inspect().cleanupFailures, [])
  console.log(
    JSON.stringify(
      {
        widgetBytes: baseline.bytes.length,
        sha256: sha(baseline.bytes),
        effects,
        dnsOrder: {
          baseline: dnsBase,
          nativeAfterUnload: nativeDnsAfterUnload,
          managedAfterUnload: managedDnsAfterUnload,
        },
      },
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
assert.deepEqual(runtime.inspect(), { instances: [], cleanupFailures: [] })
if (traceFile) {
  await writeFile(traceFile, JSON.stringify({ trace: runtime.takeChronologicalTrace(), oldGeneration }))
}
