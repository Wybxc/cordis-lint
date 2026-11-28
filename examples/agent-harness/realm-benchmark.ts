import assert from 'node:assert/strict'
import { mkdir, mkdtemp, realpath, rm, writeFile } from 'node:fs/promises'
import { arch, cpus, platform, release, tmpdir } from 'node:os'
import { join } from 'node:path'
import { performance } from 'node:perf_hooks'
import { Context } from 'cordis'
import { createRequire } from 'node:module'
import { callback, defineComponent, defineRealm, defineService } from 'cordis-safe'
import { createManagedTenantHarnesses } from './app.ts'
import { choose, reader, type Agent, type AgentConfig, type Tool } from './domain.ts'
import { createNativeHarness } from './native.ts'

type Tenant = 'alpha' | 'beta'
type Stop = () => Promise<void>
type Engines = {
  alpha: Agent
  beta: Agent
  ping(): Promise<number>
  mountLate(tool: Tool): Promise<Stop>
  stopBackground(): Promise<void>
  close(): Promise<void>
}
type Configs = Record<Tenant, AgentConfig>
type Adapter = (configs: Configs, unrelated: number) => Promise<Engines>
const betaText = 'beta checkout\n'
const alphaText = 'alpha checkout\n'
const builtin = { ...reader, module: 'default', description: 'baseline tool' }
const newer = {
  ...reader,
  module: 'extension',
  priority: 2,
  description: 'late tool',
}
const defaultReply = {
  kind: 'done',
  module: builtin.module,
  output: alphaText,
}
const extensionReply = {
  kind: 'done',
  module: newer.module,
  output: alphaText,
}
const Ping = defineService('unrelated status', {
  probe: callback<[], void, number>(),
})
const Health = defineComponent({ name: 'isolated status', exports: [Ping] }, (ctx) => {
  ctx.provide(Ping)
  ctx.use(Ping).probe(() => 17)
})

async function managed(configs: Configs, unrelated: number): Promise<Engines> {
  const pair = await createManagedTenantHarnesses(configs, choose, {
    traceLifecycle: false,
  })
  const { runtime, realms } = pair
  const places = [
    realms.alpha,
    ...Array.from({ length: unrelated }, (_, i) => defineRealm('idle ' + i)),
  ]
  for (const realm of places) runtime.admit({ realm, roots: [Health] })
  const [main, ...idle] = places.map((realm) => runtime.install(Health, undefined, { realm }))
  await runtime.settle()
  assert.equal(
    runtime
      .inspect()
      .instances.filter((item) => item.component === 'isolated status' && item.phase === 'active')
      .length,
    unrelated + 1,
  )
  const host = runtime.bind(Ping, { realm: realms.alpha })
  pair.admitAlpha()
  const stopBackground = async () => {
    while (idle.length) await runtime.dispose(idle.pop()!)
  }
  return {
    alpha: pair.alpha,
    beta: pair.beta,
    async ping() {
      const result = await host.probe(undefined)
      assert.equal(result.kind, 'value')
      return result.value
    },
    mountLate: (tool) => pair.mountLate('alpha', tool),
    stopBackground,
    async close() {
      await stopBackground()
      await runtime.dispose(main)
      await pair.close()
    },
  }
}
async function installNativeHealth(scope: Context) {
  let current: (() => number) | undefined
  const accepted = new Set<Promise<number>>()
  const fiber = scope.use((ctx) => {
    ctx.provide('realmStatus', 'active')
    ctx.effect(() => {
      const entry = () => 17
      current = entry
      return () => {
        if (current === entry) current = undefined
      }
    })
  })
  await fiber
  return {
    async ping() {
      assert.ok(current)
      const work = Promise.resolve(current())
      accepted.add(work)
      try {
        return await work
      } finally {
        accepted.delete(work)
      }
    },
    async stop() {
      current = undefined
      await fiber.dispose()
      await Promise.allSettled(accepted)
    },
  }
}
async function native(configs: Configs, unrelated: number): Promise<Engines> {
  const runtime = new Context()
  const model = runtime.use((ctx) => ctx.provide('harnessModel', { infer: choose }))
  await model
  const tenant = (name: string) =>
    runtime.isolate('harnessToolbox', Symbol(name)).isolate('harnessJournal', Symbol(name))
  const a = tenant('alpha')
  const alpha = await createNativeHarness(configs.alpha, a)
  const beta = await createNativeHarness(configs.beta, tenant('beta'))
  const primary = await installNativeHealth(a.isolate('realmStatus', Symbol('alpha')))
  const idle: Awaited<ReturnType<typeof installNativeHealth>>[] = []
  for (let n = 0; n < unrelated; n++) {
    idle.push(await installNativeHealth(runtime.isolate('realmStatus', Symbol('idle ' + n))))
  }
  for (const root of idle) assert.equal(await root.ping(), 17)
  const stopBackground = async () => {
    while (idle.length) await idle.pop()!.stop()
  }
  return {
    alpha,
    beta,
    ping: primary.ping,
    mountLate: (tool) => alpha.mount(tool),
    stopBackground,
    async close() {
      await stopBackground()
      await primary.stop()
      await alpha.close()
      await beta.close()
      await model.dispose()
    },
  }
}

type Sizes = { rounds: number; pings: number; turns: number; reloads: number }
async function exercise(open: Adapter, unrelated: number, sizes: Sizes) {
  const temp = await realpath(await mkdtemp(join(tmpdir(), 'cordis-realm-perf-')))
  async function cfg(name: Tenant, value: string): Promise<AgentConfig> {
    const filesystem = join(temp, name)
    await mkdir(filesystem)
    await writeFile(join(filesystem, 'artifact.txt'), value)
    return { filesystem, database: join(temp, name + '.sqlite'), actions: [] }
  }
  const resources: Stop[] = []
  const input = 'read artifact.txt'
  let opened: Engines | undefined
  try {
    const configs = {
      alpha: await cfg('alpha', alphaText),
      beta: await cfg('beta', betaText),
    }
    const engine = await open(configs, unrelated)
    opened = engine
    for (const agent of [engine.alpha, engine.beta]) {
      resources.push(await agent.mount(builtin))
      resources.push(await agent.rule('read', { allow: true, byteLimit: 4096 }, 1))
    }
    assert.deepEqual(await engine.beta.run('sample', input), {
      ...defaultReply,
      output: betaText,
    })
    for (let i = 0; i < Math.min(500, sizes.pings); i++) await engine.ping()
    for (let i = 0; i < Math.min(10, sizes.turns); i++) {
      assert.deepEqual(await engine.alpha.run('warm', input), defaultReply)
    }

    let checksum = 0
    let timer = performance.now()
    for (let i = 0; i < sizes.pings; i++) checksum += await engine.ping()
    const ping = ((performance.now() - timer) * 1000) / sizes.pings
    assert.equal(checksum, 17 * sizes.pings)

    timer = performance.now()
    let bytes = 0
    for (let i = 0; i < sizes.turns; i++) {
      const result = await engine.alpha.run('sample', input)
      if (result.kind === 'done' && result.module === builtin.module && result.output === alphaText)
        bytes += result.output.length
    }
    const turn = ((performance.now() - timer) * 1000) / sizes.turns
    assert.equal(bytes, sizes.turns * alphaText.length)
    assert.equal((await engine.alpha.history('sample')).length, sizes.turns)

    const reload = {
      installToReady: 0,
      idleStop: 0,
      retireToDirectory: 0,
      retireToFreshTurn: 0,
      releaseToToolStop: 0,
      releaseToOldTurn: 0,
    }
    for (let i = 0; i < sizes.reloads; i++) {
      timer = performance.now()
      const dormant = await engine.mountLate(newer)
      reload.installToReady += performance.now() - timer
      timer = performance.now()
      await dormant()
      reload.idleStop += performance.now() - timer

      const drop = await engine.mountLate(newer)
      const gate = Promise.withResolvers<void>()
      const entered = Promise.withResolvers<string>()
      const label = 'held-' + i
      const old = engine.alpha.run(label, input, {
        entered,
        resume: gate.promise,
      })
      let stopping: Promise<void> | undefined
      try {
        assert.equal(await Promise.race([entered.promise, old]), newer.module)
        let stopped = false
        const startCutover = performance.now()
        stopping = drop().then(() => {
          stopped = true
        })
        const directory = await engine.alpha.catalog()
        reload.retireToDirectory += performance.now() - startCutover
        const fresh = await engine.alpha.run('fresh', input)
        reload.retireToFreshTurn += performance.now() - startCutover
        assert.equal(directory.length, 1)
        assert.equal(directory[0].count, 1)
        assert.deepEqual(fresh, defaultReply)
        assert.equal(stopped, false)
        assert.equal(configs.alpha.actions.includes('close:' + label + ':extension'), false)

        // The parked interval is outside each drain measurement.
        let releaseAt: number
        const oldFinish = old.then((value) => [performance.now() - releaseAt, value] as const)
        const toolFinish = stopping.then(() => performance.now() - releaseAt)
        releaseAt = performance.now()
        gate.resolve()
        const [[oldDuration, outcome], drainDuration] = await Promise.all([oldFinish, toolFinish])
        reload.releaseToOldTurn += oldDuration
        reload.releaseToToolStop += drainDuration
        assert.deepEqual(outcome, extensionReply)
        assert.equal(
          configs.alpha.actions.filter((action) => action === 'close:' + label + ':extension').length,
          1,
        )
      } finally {
        gate.resolve()
        await Promise.allSettled([old, stopping])
        if (!stopping) await drop()
      }
    }
    assert.deepEqual(await engine.beta.run('sample', input), {
      ...defaultReply,
      output: betaText,
    })
    timer = performance.now()
    await engine.stopBackground()
    const backgroundStop = (performance.now() - timer) * 1000
    return {
      ping,
      turn,
      backgroundStop,
      ...Object.fromEntries(
        Object.entries(reload).map(([key, sum]) => [key, (sum * 1000) / sizes.reloads]),
      ),
    }
  } finally {
    try {
      for (const dispose of resources.reverse()) await dispose()
      await opened?.close()
    } finally {
      await rm(temp, { recursive: true, force: true })
    }
  }
}

type Sample = Awaited<ReturnType<typeof exercise>>

function summarize(samples: readonly Sample[]) {
  return Object.fromEntries(
    Object.keys(samples[0]).map((operation) => {
      const values = samples
        .map((sample) => (sample as Record<string, number>)[operation])
        .sort((a, b) => a - b)
      const middle = Math.floor(values.length / 2)
      return [
        operation,
        {
          median: values.length % 2 ? values[middle] : (values[middle - 1] + values[middle]) / 2,
          min: values[0],
          max: values.at(-1),
          samples: values,
        },
      ]
    }),
  )
}

const rounds = Number(process.argv[2] ?? 5)
const counts = (process.argv[3] ?? '0,8,32').split(',').map(Number)
assert.ok(Number.isSafeInteger(rounds) && rounds > 0, 'Sample count must be a positive integer.')
assert.ok(
  counts.every((item) => Number.isSafeInteger(item) && item >= 0),
  'Realm counts must be nonnegative integers.',
)
const sizes = { rounds, pings: 1500, turns: 28, reloads: 5 }
const measurements = []
const adapters = { managed, native }
const names = ['managed', 'native'] as const
for (const unrelated of counts) {
  const samples: Record<keyof typeof adapters, Sample[]> = { managed: [], native: [] }
  for (let sample = 0; sample < rounds; sample++) {
    for (const name of sample % 2 === 0 ? names : names.toReversed()) {
      samples[name].push(await exercise(adapters[name], unrelated, sizes))
    }
  }
  measurements.push({
    unrelated,
    managed: summarize(samples.managed),
    native: summarize(samples.native),
  })
}
console.log(
  JSON.stringify(
    {
      unit: 'microseconds',
      versions: {
        node: process.version,
        native: createRequire(import.meta.url)('cordis/package.json').version,
      },
      host: {
        architecture: arch(),
        os: platform(),
        release: release(),
        cpu: cpus()[0].model,
      },
      sizes,
      measurements,
    },
    null,
    2,
  ),
)
