import assert from 'node:assert/strict'
import { performance } from 'node:perf_hooks'
import { setImmediate as tick } from 'node:timers/promises'
import { createManagedPath, createNativePath, requests, seedCache, toolName, value } from './hosts.mjs'

function positiveInteger(name, fallback, minimum) {
  const value = Number(process.env[name] ?? fallback)
  assert.ok(Number.isSafeInteger(value) && value >= minimum, 'Invalid ' + name)
  return value
}

const rounds = positiveInteger('CORDIS_BENCH_ROUNDS', 8, 4)
const operations = positiveInteger('CORDIS_BENCH_OPERATIONS', 1500, 30)
const warmup = positiveInteger('CORDIS_BENCH_WARMUP', 600, 30)
const workloads = ['invoke', 'discover+invoke']
const measuredRequests = requests.slice(0, 3)
const nativeFirst = ['native', 'managed']
const managedFirst = ['managed', 'native']

async function runBlock(api, workload, count) {
  let hits = 0
  let schemas = 0
  const started = performance.now()
  for (let i = 0; i < count; i += 1) {
    if (workload === 'discover+invoke') {
      const catalog = await api.schemas()
      if (catalog.length !== 1 || catalog[0].name !== toolName) throw new Error('Unexpected catalog')
      schemas += catalog.length
    }
    const output = await api.invoke('case-' + i, measuredRequests[i % measuredRequests.length])
    if (output.isError) throw new Error('Unexpected tool result: ' + JSON.stringify(output.error))
    hits += output.value.hits.length
  }
  return {
    microsecondsPerOperation: ((performance.now() - started) * 1000) / count,
    hits,
    schemas,
  }
}

function quantile(samples, q) {
  const sorted = samples.toSorted((a, b) => a - b)
  const position = q * (sorted.length - 1)
  const lower = Math.floor(position)
  const upper = Math.ceil(position)
  return sorted[lower] + (sorted[upper] - sorted[lower]) * (position - lower)
}

function stats(samples) {
  return Object.fromEntries(
    [
      ['min', 0],
      ['p25', 0.25],
      ['median', 0.5],
      ['p75', 0.75],
      ['max', 1],
    ].map(([name, q]) => [name, quantile(samples, q)]),
  )
}

seedCache()
const configuration = { promptLanguage: 'en', disabledTools: [] }
const native = await createNativePath(configuration)
const managed = await createManagedPath(configuration)
const paths = {
  native: {
    schemas: () => native.dsh.tools().schemas(),
    invoke: native.invoke,
  },
  managed: {
    schemas: async () => value(await managed.facade.schemas()).map(({ value }) => value),
    invoke: async (id, args) => value(await managed.invoke(id, args)),
  },
}
try {
  const nativeCatalog = paths.native.schemas()
  assert.deepEqual(JSON.parse(JSON.stringify(await paths.managed.schemas())), nativeCatalog)
  for (const [i, args] of requests.entries()) {
    const id = 'preflight-' + i
    assert.deepEqual(await paths.managed.invoke(id, args), await paths.native.invoke(id, args))
  }
  for (const [index, workload] of workloads.entries()) {
    const warmOrder = index === 0 ? nativeFirst : managedFirst
    for (const path of warmOrder) await runBlock(paths[path], workload, warmup)
    for (const path of warmOrder.toReversed()) await runBlock(paths[path], workload, warmup)
  }

  const samples = []
  for (let round = 0; round < rounds; round += 1) {
    const modeOrder = Math.floor(round / 2) % 2 === 0 ? workloads : workloads.toReversed()
    for (const workload of modeOrder) {
      const order = (round + workloads.indexOf(workload)) % 2 === 0 ? nativeFirst : managedFirst
      const outcomes = {}
      for (const path of order) {
        await tick()
        outcomes[path] = await runBlock(paths[path], workload, operations)
      }
      assert.equal(outcomes.native.hits, outcomes.managed.hits)
      assert.equal(outcomes.native.schemas, outcomes.managed.schemas)
      assert.equal(
        outcomes.native.hits,
        2 * Math.ceil(operations / 3) + Math.floor((operations + 1) / 3),
      )
      assert.equal(outcomes.native.schemas, workload === 'invoke' ? 0 : operations)
      samples.push({ round: round + 1, workload, order, ...outcomes })
    }
  }

  const summary = Object.fromEntries(
    workloads.map((workload) => {
      const pairs = samples.filter((sample) => sample.workload === workload)
      return [
        workload,
        {
          native: stats(pairs.map(({ native }) => native.microsecondsPerOperation)),
          managed: stats(pairs.map(({ managed }) => managed.microsecondsPerOperation)),
          managedOverNative: stats(
            pairs.map(
              ({ managed, native }) =>
                managed.microsecondsPerOperation / native.microsecondsPerOperation,
            ),
          ),
        },
      ]
    }),
  )
  console.log(
    JSON.stringify(
      {
        node: process.version,
        sqlite: process.versions.sqlite,
        platform: process.platform,
        arch: process.arch,
        cordisLintRevision: process.env.CORDIS_BENCH_REVISION ?? 'unspecified',
        settings: {
          rounds,
          operationsPerBlock: operations,
          warmupOperationsPerPathPerWorkload: 2 * warmup,
          concurrency: 1,
          cachePages: 2,
          trace: false,
          requests: measuredRequests,
        },
        summary,
        samples,
      },
      null,
      2,
    ),
  )
} finally {
  await managed.runtime.dispose(managed.registration)
  await managed.runtime.dispose(managed.tools)
  await managed.runtime.dispose(managed.prompt)
  assert.deepEqual(managed.runtime.inspect(), {
    instances: [],
    cleanupFailures: [],
  })
  await managed.dsh.close()
  await native.registration.dispose()
  await native.dsh.close()
}
