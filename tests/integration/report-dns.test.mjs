import assert from 'node:assert/strict'
import { spawnSync } from 'node:child_process'
import { getDefaultResultOrder, setDefaultResultOrder } from 'node:dns'
import { createRequire } from 'node:module'
import { test } from 'node:test'
import { fileURLToPath, pathToFileURL } from 'node:url'
import { createLifecycleRuntime, defineComponent } from 'cordis-safe'

const policy = 'ipv4first'
const original = 'verbatim'

async function nativeWitness() {
  const requireNative = createRequire(
    new URL('../../examples/existing-cordis/package.json', import.meta.url),
  )
  const { Context } = await import(pathToFileURL(requireNative.resolve('cordis')).href)
  const host = new Context()
  const before = getDefaultResultOrder()
  const source = `
    import { setDefaultResultOrder } from 'node:dns'
    setDefaultResultOrder(${JSON.stringify(policy)})
    export default function plugin() {}
  `
  const { default: plugin } = await import('data:text/javascript,' + encodeURIComponent(source))
  const evaluated = getDefaultResultOrder()
  const installed = host.use(plugin)
  await installed
  const active = getDefaultResultOrder()
  await installed.dispose()
  return { before, evaluated, active, disposed: getDefaultResultOrder() }
}

async function directWitness() {
  let held
  let releases = 0
  const driver = {
    acquire() {
      if (held) throw new Error('DNS order lease already held.')
      const lease = { previous: getDefaultResultOrder() }
      setDefaultResultOrder(policy)
      held = lease
      return lease
    },
    release(lease) {
      assert.equal(lease, held)
      assert.equal(getDefaultResultOrder(), policy)
      setDefaultResultOrder(lease.previous)
      held = undefined
      releases++
    },
  }
  const Policy = defineComponent({ name: 'process DNS order' }, (ctx) => {
    ctx.acquire(driver)
  })
  const runtime = createLifecycleRuntime({ roots: [Policy] })
  const before = getDefaultResultOrder()
  const owner = runtime.install(Policy, undefined)
  await runtime.settle()
  const active = getDefaultResultOrder()

  const duplicate = runtime.install(Policy, undefined)
  await runtime.settle()
  const denied = runtime.inspect().instances.find(({ phase }) => phase === 'failed')
  await runtime.dispose(duplicate)
  const afterDenied = getDefaultResultOrder()

  await runtime.dispose(owner)
  const { instances, cleanupFailures } = runtime.inspect()
  assert.deepEqual(instances, [])
  return {
    before,
    active,
    denied: denied?.failure?.message,
    afterDenied,
    disposed: getDefaultResultOrder(),
    releases,
    cleanupFailures,
  }
}

function observed(mode) {
  const result = spawnSync(process.execPath, [fileURLToPath(import.meta.url), mode], {
    encoding: 'utf8',
    timeout: 10_000,
  })
  if (result.error) throw result.error
  assert.equal(result.status, 0, result.stderr)
  return JSON.parse(result.stdout)
}

const mode = process.argv[2]
if (mode === 'native-witness' || mode === 'direct-witness') {
  setDefaultResultOrder(original)
  const observe = mode === 'native-witness' ? nativeWitness : directWitness
  process.stdout.write(JSON.stringify(await observe()) + '\n')
} else {
  test('B/R4 DNS override survives native disposal and restores after direct lease release', () => {
    assert.deepEqual(observed('native-witness'), {
      before: original,
      evaluated: policy,
      active: policy,
      disposed: policy,
    })
    assert.deepEqual(observed('direct-witness'), {
      before: original,
      active: policy,
      denied: 'DNS order lease already held.',
      afterDenied: policy,
      disposed: original,
      releases: 1,
      cleanupFailures: [],
    })
  })
}
