import assert from 'node:assert/strict'
import { readFileSync } from 'node:fs'
import { createRequire } from 'node:module'
import { cpus, release } from 'node:os'
import { performance } from 'node:perf_hooks'
import { callback, createLifecycleRuntime, defineComponent, defineProtocol } from 'cordis-safe'

const nativeManifest = new URL('../examples/existing-cordis/package.json', import.meta.url)
const requireNative = createRequire(nativeManifest)
const { Context } = requireNative('cordis')
const nativeVersion = requireNative('cordis/package.json').version
const pinnedVersion = JSON.parse(readFileSync(nativeManifest, 'utf8')).dependencies.cordis
assert.equal(nativeVersion, pinnedVersion, 'The benchmark requires the pinned native Cordis version.')

const paths = ['/ready', '/notes', '/notes/count', '/notes/export']
const absent = { kind: 'absent' }
const handler = async (input) => input + 7

function positiveInteger(input, fallback, name, min = 1) {
  const count = input === undefined ? fallback : Number(input)
  if (!Number.isSafeInteger(count) || count < min) {
    throw new RangeError(`${name} must be an integer of at least ${min}.`)
  }
  return count
}

async function createDirect() {
  const Routes = defineProtocol('benchmark routes', { get: callback() })
  const Provider = defineComponent({ name: 'routes', exports: [Routes] }, (ctx) => {
    ctx.provide(Routes)
  })
  const Plugin = defineComponent({ name: 'route plugin', requires: [Routes] }, (ctx) => {
    const routes = ctx.use(Routes)
    for (const path of paths) routes.get(path, handler)
  })
  const runtime = createLifecycleRuntime({ roots: [Provider, Plugin] })
  const provider = runtime.install(Provider, undefined)
  await runtime.settle()
  const routes = runtime.bind(Routes)
  return {
    name: 'cordis-safe',
    async install() {
      const plugin = runtime.install(Plugin, undefined)
      await runtime.settle()
      return () => runtime.dispose(plugin)
    },
    dispatch: routes.get,
    shutdown: () => runtime.dispose(provider),
  }
}

async function createNative() {
  const service = 'benchmarkRoutes'
  const entries = new Map()
  const routes = {
    register(path, callback) {
      if (entries.has(path)) throw new Error(`Duplicate route ${path}.`)
      const entry = { callback }
      entries.set(path, entry)
      return () => {
        if (entries.get(path) === entry) entries.delete(path)
      }
    },
  }
  const host = new Context()
  const provider = host.use((ctx) => {
    ctx.provide(service, routes)
  })
  await provider
  const Plugin = {
    inject: [service],
    apply(ctx) {
      const routes = ctx.get(service)
      for (const path of paths) {
        ctx.effect(() => routes.register(path, handler))
      }
    },
  }
  return {
    name: 'native-cordis',
    async install() {
      const plugin = host.use(Plugin)
      await plugin
      return () => plugin.dispose()
    },
    async dispatch(path, input) {
      const entry = entries.get(path)
      if (!entry) return absent
      return { kind: 'value', value: await entry.callback(input) }
    },
    shutdown: () => provider.dispose(),
  }
}

async function assertAbsent(engine) {
  for (const path of paths) {
    assert.deepEqual(await engine.dispatch(path, 5), absent, engine.name)
  }
}

async function verifyCycle(engine) {
  await assertAbsent(engine)
  const dispose = await engine.install()
  try {
    for (const path of paths) {
      assert.deepEqual(await engine.dispatch(path, 5), { kind: 'value', value: 12 }, engine.name)
    }
  } finally {
    await dispose()
  }
  await assertAbsent(engine)
}

async function lifecycleBatch(engine, iterations) {
  const start = performance.now()
  for (let index = 0; index < iterations; index++) {
    const dispose = await engine.install()
    await dispose()
  }
  const elapsed = performance.now() - start
  await verifyCycle(engine)
  return (elapsed * 1e6) / iterations
}

async function dispatchBatch(engine, iterations) {
  let checksum = 0
  const start = performance.now()
  for (let index = 0; index < iterations; index++) {
    const result = await engine.dispatch(paths[index % paths.length], index & 255)
    if (result.kind !== 'value') throw new Error(`${engine.name} lost a route during dispatch.`)
    checksum += result.value
  }
  const elapsed = performance.now() - start
  const fullGroups = Math.floor(iterations / 256)
  const remainder = iterations % 256
  const expected =
    fullGroups * ((255 * 256) / 2 + 7 * 256) + (remainder * (remainder - 1)) / 2 + 7 * remainder
  assert.equal(checksum, expected, engine.name)
  return (elapsed * 1e6) / iterations
}

async function compare(engines, batch, { warmup, iterations, samples }) {
  const durations = new Map(engines.map(({ name }) => [name, []]))
  for (const engine of engines) await batch(engine, warmup)
  for (let sample = 0; sample < samples; sample++) {
    const order = sample % 2 === 0 ? engines : engines.toReversed()
    for (const engine of order) {
      durations.get(engine.name).push(await batch(engine, iterations))
    }
  }
  return Object.fromEntries(
    [...durations].map(([name, values]) => {
      const sorted = values.toSorted((a, b) => a - b)
      const middle = Math.floor(sorted.length / 2)
      const median = sorted.length % 2 ? sorted[middle] : (sorted[middle - 1] + sorted[middle]) / 2
      return [
        name,
        {
          medianNsPerOperation: Math.round(median),
          p95SampleMeanNsPerOperation: Math.round(sorted[Math.ceil(sorted.length * 0.95) - 1]),
          sampleMeansNsPerOperation: values.map(Math.round),
        },
      ]
    }),
  )
}

async function main() {
  const [cycles, calls, sampleCount, ...extra] = process.argv.slice(2)
  if (extra.length) {
    throw new TypeError('Usage: node benchmarks/effects.mjs [cycles] [dispatch calls] [samples]')
  }
  const samples = positiveInteger(sampleCount, 7, 'samples', 2)
  const lifecycle = { iterations: positiveInteger(cycles, 250, 'cycles'), samples }
  const dispatch = { iterations: positiveInteger(calls, 5000, 'dispatch calls'), samples }
  const lifecycleWork = { ...lifecycle, warmup: Math.min(lifecycle.iterations, 150) }
  const dispatchWork = { ...dispatch, warmup: Math.min(dispatch.iterations, 1000) }

  const engines = [await createDirect(), await createNative()]
  try {
    for (const engine of engines) await verifyCycle(engine)
    const lifecycleResults = await compare(engines, lifecycleBatch, lifecycleWork)
    const disposers = []
    let dispatchResults
    try {
      for (const engine of engines) disposers.push(await engine.install())
      dispatchResults = await compare(engines, dispatchBatch, dispatchWork)
    } finally {
      for (const dispose of disposers.reverse()) await dispose()
    }
    for (const engine of engines) await assertAbsent(engine)
    console.log(
      JSON.stringify(
        {
          nativeCordis: nativeVersion,
          environment: {
            node: process.version,
            platform: process.platform,
            release: release(),
            arch: process.arch,
            cpu: cpus()[0]?.model,
          },
          registrationsPerCycle: paths.length,
          lifecycle: { ...lifecycleWork, results: lifecycleResults },
          dispatch: { ...dispatchWork, results: dispatchResults },
        },
        null,
        2,
      ),
    )
  } finally {
    for (const engine of engines.toReversed()) await engine.shutdown()
  }
}

await main()
