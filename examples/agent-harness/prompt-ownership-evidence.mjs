import assert from 'node:assert/strict'
import { Context } from 'cordis'
import { createLifecycleRuntime, defineComponent, defineService, multicast } from 'cordis-safe'

const base = 'mode-ptc'
const modes = ['main', 'detail']
const stableName = (mode) => (mode === 'main' ? base : base + ':2')

class Collision extends Error {}

function sectionHost() {
  const sections = new Map()
  return {
    register(name, body) {
      if (sections.has(name)) throw new Collision('Prompt section already exists: ' + name)
      const entry = { body }
      sections.set(name, entry)
      return () => {
        if (sections.get(name) === entry) sections.delete(name)
      }
    },
    read: () => [...sections].map(([name, { body }]) => [name, body]).sort(),
  }
}

function native(host, notified, enrollFirst) {
  const root = new Context()
  let family

  async function install(mode, id) {
    let collision = false
    const handle = root.use((ctx) => {
      family ??= { next: 0, rows: new Set() }
      const current = family
      const sequence = ++current.next
      const row = { changed: () => notified.push([id, mode]) }
      current.rows.add(row)
      const release = () => {
        if (current.rows.delete(row) && !current.rows.size && family === current) family = undefined
      }
      if (enrollFirst) ctx.effect(() => release)
      const key = enrollFirst ? stableName(mode) : sequence === 1 ? base : base + ':' + sequence
      ctx.effect(() => host.register(key, mode))
      if (!enrollFirst) ctx.effect(() => release)
    })
    await Promise.resolve(handle).catch((error) => {
      assert.ok(error instanceof Collision)
      collision = true
    })
    return { collision, dispose: () => handle.dispose() }
  }

  return {
    install,
    async notify() {
      for (const row of family?.rows ?? []) row.changed()
    },
    async finish() {},
  }
}

function managed(host, notified) {
  const Prompt = defineService('prompt notifications', { changed: multicast() })
  const Provider = defineComponent({ name: 'prompt sink', exports: [Prompt] }, (ctx) => {
    ctx.provide(Prompt)
  })
  const Mode = defineComponent({ name: 'prompt mode', requires: [Prompt] }, (ctx, { mode, id }) => {
    ctx.use(Prompt).changed(() => {
      notified.push([id, mode])
    })
    ctx.acquire({
      acquire: () => host.register(stableName(mode), mode),
      release: (dispose) => dispose(),
    })
  })
  const runtime = createLifecycleRuntime({ roots: [Provider, Mode], traceLifecycle: true })
  const sink = runtime.install(Provider, undefined)
  const facade = runtime.bind(Prompt)
  let nextRoot = 1
  return {
    async install(mode, id) {
      const slot = nextRoot++
      const handle = runtime.install(Mode, { mode, id }, { instance: slot })
      await runtime.settle()
      const status = runtime.inspect().instances.find(({ scope }) => scope[0][1] === slot)
      assert.ok(status)
      const collision = status.phase === 'failed'
      if (collision) assert.ok(status.failure instanceof Collision)
      else assert.equal(status.phase, 'active')
      return { collision, dispose: () => runtime.dispose(handle) }
    },
    async notify() {
      const emission = await facade.changed(undefined)
      assert.equal(emission.kind, 'delivered')
      assert.deepEqual(emission.rejected, [])
      assert.equal(emission.fulfilled, notified.length)
    },
    async finish() {
      await runtime.dispose(sink)
      assert.deepEqual(runtime.inspect().instances, [])
      assert.deepEqual(runtime.inspect().cleanupFailures, [])
      return runtime.takeLifecycleTrace()
    },
  }
}

async function drive(adapter) {
  const host = sectionHost()
  const notified = []
  const { install, notify, finish } = adapter(host, notified)
  const snapshots = []
  const builtIn = host.register('builtin', 'built-in catalog')
  let installed = []
  let trace
  function capture() {
    snapshots.push(host.read())
  }
  async function mount(name, collision = false) {
    for (const [index, mode] of modes.entries()) {
      const handle = await install(mode, name)
      installed.push(handle)
      assert.equal(handle.collision, collision && index === 0)
    }
  }
  async function stop() {
    for (const handle of installed.reverse()) await handle.dispose()
    installed = []
  }

  try {
    await mount('initial')
    capture()
    await stop()

    const occupy = host.register(base, 'other plugin')
    try {
      await mount('failed', true)
      capture()
      await stop()
    } finally {
      occupy()
    }
    capture()

    await mount('after-collision')
    capture()
    await notify()
    await stop()
    await mount('after-restart')
    capture()
    await stop()
    capture()
  } finally {
    try {
      await stop()
    } finally {
      builtIn()
      trace = await finish()
    }
  }
  return { snapshots, notified, trace }
}

/** The report's failure mechanism, adapted to the pinned Cordis Context and the direct runtime. */
export async function runPromptOwnershipEvidence() {
  const original = await drive((host, notifications) => native(host, notifications, false))
  const repaired = await drive((host, notifications) => native(host, notifications, true))
  const direct = await drive(managed)
  const [baseline, collision, empty, recovered, reloaded, disposed] = direct.snapshots
  assert.deepEqual(baseline, [
    ['builtin', 'built-in catalog'],
    [base, 'main'],
    [base + ':2', 'detail'],
  ])
  assert.deepEqual(collision, [
    ['builtin', 'built-in catalog'],
    [base, 'other plugin'],
    [base + ':2', 'detail'],
  ])
  assert.deepEqual(empty, [['builtin', 'built-in catalog']])
  assert.deepEqual(disposed, empty)
  assert.deepEqual(recovered, baseline)
  assert.deepEqual(reloaded, baseline)
  assert.deepEqual(repaired.snapshots, direct.snapshots)
  assert.deepEqual(repaired.notified, direct.notified)
  assert.deepEqual(direct.notified, [
    ['after-collision', 'main'],
    ['after-collision', 'detail'],
  ])
  assert.deepEqual(original.snapshots[3], [
    ['builtin', 'built-in catalog'],
    [base + ':3', 'main'],
    [base + ':4', 'detail'],
  ])
  assert.deepEqual(original.snapshots[4], [
    ['builtin', 'built-in catalog'],
    [base + ':5', 'main'],
    [base + ':6', 'detail'],
  ])
  assert.deepEqual(original.notified, [['failed', 'main'], ...repaired.notified])
  const failed = direct.trace.find(({ kind }) => kind === 'fault')
  const retired = direct.trace.find(
    ({ kind, generation, resource }) =>
      kind === 'own' && generation === failed?.generation && resource === 'registry',
  )
  const index = direct.trace.findIndex(({ kind }) => kind === 'select')
  const delivery = direct.trace[index]
  assert.ok(failed && retired && delivery && !delivery.registrations.includes(retired.token))
  return {
    ...direct,
    probes: [
      {
        index,
        event: { ...delivery, registrations: [retired.token, ...delivery.registrations] },
        reason: 'deliver a prompt change to the rolled-back mode',
      },
    ],
  }
}
