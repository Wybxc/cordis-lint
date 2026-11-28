import assert from 'node:assert/strict'
import { test } from 'node:test'
import {
  callback,
  createLifecycleRuntime,
  createRuntime,
  defineComponent,
  definePlan,
  defineProtocol,
  multiset,
} from 'cordis-safe'

const registry = 'app.tools'
const groups = {
  discovery: ['browse', 'find', 'lookup', 'scan', 'search'],
  indexing: ['build-index', 'prune-index', 'rebuild-index', 'show-index'],
  maintenance: ['export-data', 'import-data', 'repair-data', 'verify-data'],
}
const byName = (a, b) => (a.name < b.name ? -1 : a.name > b.name ? 1 : 0)
const optionalTools = Object.entries(groups)
  .flatMap(([group, names]) => names.map((name) => ({ name, group })))
  .sort(byName)

function start(configuration) {
  // Each configuration selects a fresh, fixed declaration before lifecycle execution.
  const enabled = optionalTools.filter(({ group }) => configuration[group] === true)
  const runtime = createRuntime(
    definePlan({
      components: {
        catalog: {
          requires: [],
          provides: [registry],
          program: [{ op: 'provide', key: registry, initial: { status: { group: 'builtin' } } }],
        },
        extension: {
          requires: [registry],
          provides: [],
          world: Object.fromEntries(
            enabled.map(({ name, group }) => [name, { kind: 'value', value: { group } }]),
          ),
          program: enabled.flatMap(({ name }) => [
            { op: 'read', request: name, as: name },
            { op: 'put-read', key: registry, slot: name, from: name },
          ]),
        },
      },
    }),
  )
  const catalog = runtime.install('catalog')
  const extension = runtime.install('extension')
  runtime.settle()

  return {
    runtime,
    catalog,
    extension,
    tools: () =>
      (runtime.snapshot().services.find(({ key }) => key === registry)?.slots ?? []).map(
        ({ slot, resolution }) => {
          assert.equal(resolution.kind, 'value')
          return { name: slot, group: resolution.value.group }
        },
      ),
    tokens: () =>
      runtime
        .inspect()
        .bindings.find(({ key }) => key === registry)
        ?.entries.map(({ token }) => token) ?? [],
  }
}

test('P5 positive control adds thirteen opt-in tools and removes every generation exactly', () => {
  const builtin = { name: 'status', group: 'builtin' }
  assert.equal(optionalTools.length, 13)
  const defaultConfig = start({})
  assert.deepEqual(defaultConfig.tools(), [builtin])
  assert.deepEqual(defaultConfig.tokens(), [])
  for (const { name } of optionalTools) {
    assert.deepEqual(defaultConfig.runtime.read(registry, name), { kind: 'absent' })
  }
  defaultConfig.runtime.dispose(defaultConfig.extension)
  defaultConfig.runtime.settle()
  assert.deepEqual(defaultConfig.tools(), [builtin])
  defaultConfig.runtime.dispose(defaultConfig.catalog)
  defaultConfig.runtime.settle()
  assert.deepEqual(defaultConfig.tools(), [])

  const optedIn = start({ discovery: true, indexing: true, maintenance: true })
  const expected = [...optionalTools, builtin].sort(byName)
  assert.deepEqual(optedIn.tools(), expected)
  const seen = new Set(optedIn.tokens())
  assert.equal(seen.size, 13)

  for (let reload = 0; reload < 3; reload++) {
    optedIn.runtime.restart(optedIn.extension)
    optedIn.runtime.settle()
    assert.deepEqual(optedIn.tools(), expected)
    const current = optedIn.tokens()
    assert.equal(current.length, 13)
    for (const token of current) {
      assert.ok(!seen.has(token))
      seen.add(token)
    }
  }

  optedIn.runtime.dispose(optedIn.extension)
  optedIn.runtime.settle()
  assert.deepEqual(optedIn.tools(), [builtin])
  assert.deepEqual(optedIn.tokens(), [])
  for (const { name } of optionalTools) {
    assert.deepEqual(optedIn.runtime.read(registry, name), { kind: 'absent' })
  }
  optedIn.runtime.dispose(optedIn.catalog)
  optedIn.runtime.settle()
  assert.deepEqual(optedIn.tools(), [])
})

/** @typedef {{ name: string, group: string }} Tool */
/** @typedef {Tool & { selected: readonly string[] }} ToolExecution */

test('P5 direct opt-in tools keep one inventory entry and live callback through reloads', async () => {
  /** @type {import('cordis-safe').DataMemberDescriptor<[], Tool, 'multiset'>} */
  const inventory = multiset()
  /** @type {import('cordis-safe').CallbackDescriptor<[name: string], readonly string[], ToolExecution>} */
  const execute = callback()
  const Tools = defineProtocol('desktop tools', { inventory, execute })
  const builtin = { name: 'status', group: 'builtin' }

  /** @param {Tool} tool @param {readonly string[]} resources */
  function executeTool(tool, resources) {
    return { ...tool, selected: resources.filter((item) => item.startsWith(tool.name + '/')) }
  }

  const Catalog = defineComponent({ name: 'tool catalog', exports: [Tools] }, (ctx) => {
    ctx.provide(Tools)
    const tools = ctx.use(Tools)
    tools.inventory(builtin)
    tools.execute(builtin.name, (resources) => executeTool(builtin, resources))
  })
  const Extension = defineComponent(
    { name: 'tool extension', requires: [Tools] },
    (ctx, /** @type {Readonly<Record<string, boolean | undefined>>} */ configuration) => {
      const tools = ctx.use(Tools)
      for (const [group, names] of Object.entries(groups)) {
        if (configuration[group] !== true) continue
        for (const name of names) {
          const tool = { name, group }
          tools.inventory(tool)
          tools.execute(name, (resources) => executeTool(tool, resources))
        }
      }
    },
  )
  const runtime = createLifecycleRuntime({ roots: [Catalog, Extension] })
  const catalog = runtime.install(Catalog, undefined)
  const defaultConfig = runtime.install(Extension, {})
  await runtime.settle()
  const host = runtime.bind(Tools)
  const generation = () =>
    runtime.inspect().instances.find(({ component }) => component === 'tool catalog')?.generation
  const initialGeneration = generation()
  assert.ok(initialGeneration !== undefined)

  /** @param {readonly Tool[]} expected */
  async function checkTools(expected) {
    const listing = await host.inventory()
    assert.equal(listing.kind, 'value')
    assert.deepEqual(
      listing.value
        .map(({ value, count }) => ({ value: { ...value }, count }))
        .sort((left, right) => byName(left.value, right.value)),
      expected.map((value) => ({ value, count: 1 })),
    )
    for (const { name, group } of expected) {
      const resource = name + '/work-item'
      assert.deepEqual(await host.execute(name, ['unrelated/work-item', resource]), {
        kind: 'value',
        value: { name, group, selected: [resource] },
      })
    }
  }

  async function checkOptInsAbsent() {
    for (const { name } of optionalTools) {
      assert.deepEqual(await host.execute(name, []), { kind: 'absent' })
    }
  }

  await checkTools([builtin])
  await checkOptInsAbsent()
  await runtime.dispose(defaultConfig)

  assert.equal(optionalTools.length, 13)
  const extension = runtime.install(Extension, { discovery: true, indexing: true, maintenance: true })
  const enabled = [...optionalTools, builtin].sort(byName)
  await runtime.settle()
  await checkTools(enabled)
  for (let reload = 0; reload < 3; reload++) {
    await runtime.restart(extension)
    await runtime.settle()
    assert.equal(generation(), initialGeneration)
    await checkTools(enabled)
  }

  await runtime.restart(catalog)
  await runtime.settle()
  assert.notEqual(generation(), initialGeneration)
  await checkTools(enabled)

  await runtime.dispose(extension)
  await checkTools([builtin])
  await checkOptInsAbsent()
  await runtime.dispose(catalog)
  assert.deepEqual(await host.inventory(), { kind: 'absent' })
})
