import assert from 'node:assert/strict'
import { spawnSync } from 'node:child_process'
import { getDefaultResultOrder, setDefaultResultOrder } from 'node:dns'
import { createRequire } from 'node:module'
import { test } from 'node:test'
import { fileURLToPath, pathToFileURL } from 'node:url'
import {
  createLayeredValue,
  createLifecycleRuntime,
  defineComponent,
  defineIdentityKey,
} from 'cordis-safe'

const policy = 'ipv4first'
const original = 'verbatim'
const alternate = 'ipv6first'
const dnsOrder = defineIdentityKey('process DNS result order')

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

async function saveRestoreWitness() {
  const Override = defineComponent({ name: 'saved DNS order' }, (ctx, order) => {
    ctx.acquire({
      acquire() {
        const previous = getDefaultResultOrder()
        setDefaultResultOrder(order)
        return previous
      },
      release(previous) {
        setDefaultResultOrder(previous)
      },
    })
  })
  const runtime = createLifecycleRuntime({ roots: [Override] })
  const before = getDefaultResultOrder()
  const first = runtime.install(Override, policy)
  await runtime.settle()
  const second = runtime.install(Override, alternate)
  await runtime.settle()
  const both = getDefaultResultOrder()
  await runtime.dispose(first)
  const secondOnly = getDefaultResultOrder()
  await runtime.dispose(second)
  return { before, both, secondOnly, disposed: getDefaultResultOrder() }
}

function layeredDnsRuntime(write = setDefaultResultOrder) {
  const dns = createLayeredValue({ key: dnsOrder, read: getDefaultResultOrder, write })
  const Override = defineComponent({ name: 'layered DNS order' }, (ctx, layer) => {
    ctx.acquire(dns.layer(layer))
  })
  const runtime = createLifecycleRuntime({ roots: [Override] })
  return {
    dns,
    runtime,
    async install(layer) {
      const installed = runtime.install(Override, layer)
      await runtime.settle()
      return installed
    },
  }
}

const ipv4 = { value: policy, priority: 10 }
const anotherIpv4 = { value: policy, priority: 10 }
const ipv6 = { value: alternate, priority: 10 }
const dominant = { value: alternate, priority: 20 }

function assertLayeredDns(dns, expected) {
  assert.deepEqual(dns.inspect(), expected)
  assert.equal(getDefaultResultOrder(), expected.kind === 'value' ? expected.value : original)
}

async function layeredWitness() {
  const { dns, runtime, install } = layeredDnsRuntime()
  const layers = [ipv4, anotherIpv4, ipv6]
  const orders = [
    [0, 1, 2],
    [0, 2, 1],
    [1, 0, 2],
    [1, 2, 0],
    [2, 0, 1],
    [2, 1, 0],
  ]
  const idle = { kind: 'idle' }
  const value = { kind: 'value', base: original, value: policy }
  const otherValue = { kind: 'value', base: original, value: alternate }
  const conflict = { kind: 'conflict', base: original, values: [policy, alternate] }

  let schedules = 0
  for (const adding of orders) {
    for (const removing of orders) {
      const installed = []
      const live = new Set()
      const check = () => {
        let expected = idle
        if (live.has(0) || live.has(1)) expected = live.has(2) ? conflict : value
        else if (live.has(2)) expected = otherValue
        assertLayeredDns(dns, expected)
        const state = runtime.inspect()
        assert.deepEqual(
          state.instances.map(({ phase }) => phase),
          [...live].map(() => 'active'),
        )
        assert.deepEqual(state.cleanupFailures, [])
      }

      check()
      for (const index of adding) {
        installed[index] = await install(layers[index])
        live.add(index)
        check()
      }
      for (const index of removing) {
        await runtime.dispose(installed[index])
        live.delete(index)
        check()
      }
      schedules++
    }
  }

  // A higher priority restores selection while both lower owners stay installed.
  const first = await install(ipv4)
  const second = await install(ipv6)
  assertLayeredDns(dns, conflict)
  const high = await install(dominant)
  assertLayeredDns(dns, otherValue)
  await runtime.dispose(high)
  assertLayeredDns(dns, conflict)
  await runtime.dispose(second)
  assertLayeredDns(dns, value)
  await runtime.dispose(first)
  assertLayeredDns(dns, idle)
  assert.deepEqual(runtime.inspect().instances, [])
  assert.deepEqual(runtime.inspect().cleanupFailures, [])
  return { schedules, restored: getDefaultResultOrder() }
}

async function driftWitness() {
  const writes = []
  const { dns, runtime, install } = layeredDnsRuntime((value) => {
    writes.push(value)
    setDefaultResultOrder(value)
  })
  const first = await install(ipv4)
  const shadowed = await install({ value: alternate, priority: 0 })
  assert.deepEqual(writes, [policy])

  setDefaultResultOrder(alternate)
  const denied = await install({ value: original, priority: 20 })
  assert.deepEqual(dns.inspect(), {
    kind: 'drifted',
    expected: policy,
    actual: alternate,
  })
  assert.equal(getDefaultResultOrder(), alternate)
  assert.equal(runtime.inspect().instances.filter(({ phase }) => phase === 'failed').length, 1)
  await runtime.dispose(denied)

  // Returning to the expected host value must not clear an already detected drift.
  setDefaultResultOrder(policy)
  await runtime.dispose(first)
  assert.equal(dns.inspect().kind, 'drifted')
  assert.equal(getDefaultResultOrder(), policy)
  await runtime.dispose(shadowed)
  assert.equal(getDefaultResultOrder(), policy)
  assert.deepEqual(writes, [policy])
  assert.deepEqual(runtime.inspect().instances, [])
  assert.equal(runtime.inspect().cleanupFailures.length, 2)

  const next = layeredDnsRuntime()
  const replacement = await next.install(ipv6)
  assert.deepEqual(next.dns.inspect(), { kind: 'value', base: policy, value: alternate })
  assert.equal(getDefaultResultOrder(), alternate)
  await next.runtime.dispose(replacement)
  assert.equal(getDefaultResultOrder(), policy)
  assert.deepEqual(next.runtime.inspect().cleanupFailures, [])
  return { managedWrites: writes, restoredFreshBaseline: getDefaultResultOrder() }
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

const witnesses = {
  'native-witness': nativeWitness,
  'direct-witness': directWitness,
  'save-restore-witness': saveRestoreWitness,
  'layered-witness': layeredWitness,
  'drift-witness': driftWitness,
}
const mode = process.argv[2]
if (Object.hasOwn(witnesses, mode)) {
  setDefaultResultOrder(original)
  process.stdout.write(JSON.stringify(await witnesses[mode]()) + '\n')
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
  test('independent DNS save-and-restore leases corrupt the surviving value and original baseline', () => {
    assert.deepEqual(observed('save-restore-witness'), {
      before: original,
      both: alternate,
      secondOnly: original,
      disposed: policy,
    })
  })
  test('layered DNS agrees with the live owners across installation and disposal orders', () => {
    assert.deepEqual(observed('layered-witness'), {
      schedules: 36,
      restored: original,
    })
  })
  test('DNS drift is sticky until every owner retires, then a new controller adopts the host', () => {
    assert.deepEqual(observed('drift-witness'), {
      managedWrites: [policy],
      restoredFreshBaseline: policy,
    })
  })
}
