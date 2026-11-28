import assert from 'node:assert/strict'
import { test } from 'node:test'
import { createRuntime, definePlan } from 'cordis-safe'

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
