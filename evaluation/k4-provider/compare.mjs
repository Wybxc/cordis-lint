import assert from 'node:assert/strict'
import { execFileSync } from 'node:child_process'
import { createHash } from 'node:crypto'
import { readFileSync } from 'node:fs'
import { mkdtemp, realpath, rm, writeFile } from 'node:fs/promises'
import { createRequire } from 'node:module'
import { tmpdir } from 'node:os'
import { dirname, join } from 'node:path'
import { setImmediate } from 'node:timers/promises'
import { fileURLToPath, pathToFileURL } from 'node:url'
import {
  callback,
  createLifecycleRuntime,
  defineComponent,
  defineService,
  operation,
} from 'cordis-safe'
import { nativeToolHostSources } from '../../examples/dsh-free-search-settings/fixture/native-tool-host.mjs'

const root = new URL('../../', import.meta.url)
const fixtureRequire = createRequire(
  new URL('examples/dsh-free-search-settings/fixture/package.json', root),
)
const require = createRequire(import.meta.url)
const providers = { lower: 0, preferred: 2, peer: 2, fresh: 1 }
const lane = 'routing'
const path = '/route'
const request = 'ping'
const response = (provider) => ({ kind: 'value', value: `${provider}:${request}` })
const absent = { kind: 'absent' }
const conflict = { kind: 'conflict' }

function installedCordis() {
  const entry = fixtureRequire.resolve('@deepseek-ai/cordis')
  const manifest = JSON.parse(readFileSync(join(dirname(entry), '..', 'package.json'), 'utf8'))
  assert.equal(manifest.version, '4.1.0')
  const sha256 = createHash('sha256').update(readFileSync(entry)).digest('hex')
  assert.equal(sha256, nativeToolHostSources['@deepseek-ai/cordis'])
  return { url: pathToFileURL(entry).href, version: manifest.version, sha256 }
}

async function archiveUpstream(stage) {
  const lock = JSON.parse(readFileSync(new URL('verification/rocq.lock.json', root), 'utf8'))
  const submodule = fileURLToPath(new URL(lock.submodule + '/', root))
  const git = (args, options) => execFileSync('git', ['-C', submodule, ...args], options)
  assert.equal(git(['rev-parse', 'HEAD'], { encoding: 'utf8' }).trim(), lock.revision)
  const files = git(['archive', lock.revision, 'edsl'], { maxBuffer: 8 * 1024 * 1024 })
  execFileSync('tar', ['-xf', '-', '-C', stage], { input: files })
  await writeFile(join(stage, 'package.json'), '{"type":"commonjs"}\n')
  return lock.revision
}

function runKeysSuite(stage, cordis) {
  const suite = join(stage, 'edsl/test/keys.mjs')
  const generated = join(stage, 'edsl/out/racket/examples.js')
  // Use the original test. Redirect only its public Cordis import to the authenticated release.
  const source = `import { registerHooks } from 'node:module'
registerHooks({
  resolve(specifier, context, next) {
    if (specifier === '@deepseek-ai/cordis' && context.parentURL === ${JSON.stringify(pathToFileURL(suite).href)}) {
      return next(${JSON.stringify(cordis.url)}, context)
    }
    return next(specifier, context)
  },
})`
  const hook = 'data:text/javascript;base64,' + Buffer.from(source).toString('base64')
  const result = execFileSync(process.execPath, ['--no-warnings', '--import', hook, suite, generated], {
    encoding: 'utf8',
    timeout: 15_000,
  })
  const checks = Number(result.match(/^(\d+) checks passed$/m)?.[1])
  assert.ok(Number.isSafeInteger(checks) && checks > 0, result)
  return checks
}

function directRuntime() {
  const Routes = defineService(lane, { provider: operation(), get: callback() })
  const definitions = new Map(
    Object.entries(providers).map(([label, priority]) => [
      label,
      defineComponent({ name: label, exports: [{ service: Routes, priority }] }, (ctx) => {
        ctx.provide(Routes, { provider: () => label })
      }),
    ]),
  )
  const consumer = defineComponent({ name: 'route consumer', requires: [Routes] }, (ctx) => {
    ctx.use(Routes).get(path, (input, scope) => `${scope.use(Routes).provider()}:${input}`)
  })
  const runtime = createLifecycleRuntime({ roots: [...definitions.values(), consumer] })
  const host = runtime.bind(Routes)
  const owned = new Map()
  const subscriber = runtime.install(consumer, undefined)
  const view = () => runtime.inspect().instances
  return {
    install(label) {
      owned.set(label, runtime.install(definitions.get(label), undefined))
    },
    async retire(label) {
      await runtime.dispose(owned.get(label))
      owned.delete(label)
    },
    async observe() {
      await runtime.settle()
      return host.get(path, request)
    },
    contenders() {
      const phase = (name) => view().find(({ component }) => component === name)?.phase
      return {
        providersAvailable: phase('preferred') === 'active' && phase('peer') === 'active',
        consumerWaiting: phase('route consumer') === 'waiting',
      }
    },
    capture() {
      const selected = runtime.captureCallback(Routes, 'get', [path])
      assert.equal(selected.kind, 'value')
      return async () => {
        assert.deepEqual(await selected.value.invoke(request), absent)
        await selected.value.close()
        return 'absent'
      }
    },
    async close() {
      await runtime.dispose(subscriber)
      for (const handle of owned.values()) await runtime.dispose(handle)
      assert.deepEqual(runtime.inspect().instances, [])
      assert.deepEqual(runtime.inspect().cleanupFailures, [])
    },
  }
}

async function upstreamRuntime(stage, cordis) {
  const { Context } = await import(cordis.url)
  const { I, contributions, conflicts, toCordis } = require(join(stage, 'edsl/runtime/cordis.js'))
  const context = new Context()
  const owned = new Map()
  function plugin({ name, inject = [], provide = [], exports = {}, body }) {
    return toCordis({ name, inject, local: [], optional: [], provide, exports, body })
  }
  const subscriber = context.plugin(
    plugin({
      name: 'route consumer',
      inject: [lane],
      *body() {
        const { label } = yield I.read(lane)
        yield I.put(lane, { path, execute: (input) => `${label}:${input}` })
      },
    }),
  )
  const get = () => contributions(context, lane)?.find((entry) => entry.path === path)?.execute
  const observe = () => {
    if (conflicts(context).includes(lane)) return conflict
    const current = get()
    return current ? { kind: 'value', value: current(request) } : absent
  }
  return {
    async install(label) {
      const handle = context.plugin(
        plugin({
          name: label,
          provide: [lane],
          exports: { [lane]: providers[label] },
          *body() {
            yield I.provide(lane, { label })
          },
        }),
      )
      owned.set(label, handle)
      await handle
    },
    async retire(label) {
      await owned.get(label).dispose()
      owned.delete(label)
    },
    async observe(expected) {
      // The upstream selector and alias jobs have their own queues.
      const limit = Date.now() + 5_000
      let current
      do {
        await setImmediate()
        current = observe()
        if (current.kind === expected.kind && current.value === expected.value) {
          await subscriber.await()
          return observe()
        }
      } while (Date.now() < limit)
      return current
    },
    contenders() {
      return {
        providersAvailable: ['preferred', 'peer'].every(
          (label) => contributions(context, lane, label) !== null,
        ),
        consumerWaiting: subscriber.state === 0,
      }
    },
    capture() {
      const cached = get()
      assert.equal(typeof cached, 'function')
      return () => {
        assert.throws(() => cached(request), /revoked/)
        return 'revoked'
      }
    },
    async close() {
      await subscriber.dispose()
      for (const handle of owned.values()) await handle.dispose()
      await context.fiber.dispose()
    },
  }
}

async function scenario(runtime) {
  const observations = []
  async function observe(label, expected) {
    const actual = await runtime.observe(expected)
    assert.deepEqual(actual, expected, label)
    observations.push({ label, ...actual })
  }
  try {
    await runtime.install('lower')
    await observe('lower-selected', response('lower'))
    await runtime.install('preferred')
    await observe('preferred-selected', response('preferred'))
    const beforeTie = runtime.capture()

    await runtime.install('peer')
    await observe('equal-top-conflict', conflict)
    const competing = runtime.contenders()
    assert.deepEqual(competing, { providersAvailable: true, consumerWaiting: true })
    await runtime.retire('peer')
    await observe('preferred-restored', response('preferred'))
    const afterTie = await beforeTie()
    const beforeRetirement = runtime.capture()

    await runtime.retire('preferred')
    await observe('fallback-selected', response('lower'))
    await runtime.retire('lower')
    await observe('no-provider', absent)
    await runtime.install('fresh')
    await observe('fresh-route', response('fresh'))
    const afterRetirement = await beforeRetirement()
    return { observations, competing, cached: { afterTie, afterRetirement } }
  } finally {
    await runtime.close()
  }
}

export async function compareK4Providers() {
  const cordis = installedCordis()
  const stage = await realpath(await mkdtemp(join(tmpdir(), 'cordis-k4-')))
  try {
    const revision = await archiveUpstream(stage)
    const upstreamChecks = runKeysSuite(stage, cordis)
    const upstream = await scenario(await upstreamRuntime(stage, cordis))
    const direct = await scenario(directRuntime())
    assert.deepEqual(direct.observations, upstream.observations)
    assert.deepEqual(direct.competing, upstream.competing)
    return {
      revision,
      nativeCordis: { version: cordis.version, sha256: cordis.sha256 },
      upstreamChecks,
      endpoints: direct.observations,
      competing: direct.competing,
      cachedRoutes: { direct: direct.cached, upstream: upstream.cached },
    }
  } finally {
    await rm(stage, { force: true, recursive: true })
  }
}

if (
  process.argv[1] &&
  (await realpath(process.argv[1]).catch(() => undefined)) === fileURLToPath(import.meta.url)
) {
  console.log(JSON.stringify(await compareK4Providers(), null, 2))
}
