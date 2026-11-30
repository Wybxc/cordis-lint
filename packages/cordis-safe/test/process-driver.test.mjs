import assert from 'node:assert/strict'
import { Buffer } from 'node:buffer'
import { test } from 'node:test'
import { setImmediate } from 'node:timers/promises'
import { processDriver } from 'cordis-safe/process'

test('process configuration is captured and only its owning driver can release it', async () => {
  const variable = 'CORDIS_PROCESS_TEST_TAG'
  const before = process.env[variable]
  const args = [
    '-e',
    `const chunks = []
    process.stdin.on('data', chunk => chunks.push(chunk))
    process.stdin.on('end', () => {
      console.log(process.env.CORDIS_PROCESS_TEST_TAG, Buffer.concat(chunks).toString())
    })`,
  ]
  const env = { [variable]: 'captured' }
  const driver = processDriver(process.execPath, args, { env })
  args[1] = 'process.exit(33)'
  env[variable] = 'changed'
  const signal = new AbortController().signal
  const child = await driver.acquire(signal)
  try {
    assert.ok(Number.isSafeInteger(child.pid()))
    assert.deepEqual(Object.keys(child).sort(), ['end', 'pid', 'read', 'wait', 'write'])
    const other = processDriver(process.execPath)
    assert.throws(() => other.release(child), /process lease from this driver/)
    await child.write(Buffer.from('payload'), signal)
    await child.end(signal)
    assert.deepEqual(await child.wait(signal), { code: 0, signal: null })
    await setImmediate()
    const output = []
    for (;;) {
      const chunk = await child.read('stdout', signal)
      if (chunk === null) break
      output.push(chunk)
    }
    assert.equal(Buffer.concat(output).toString().trim(), 'captured payload')
    assert.equal(process.env[variable], before)
  } finally {
    const released = driver.release(child)
    assert.equal(driver.release(child), released)
    await released
  }
  assert.throws(() => child.read('stdout', signal), /lease is closed/)
  assert.throws(() => child.pid(), /lease is closed/)
})

test('process driver checks arguments and host data before launching', async () => {
  assert.throws(() => processDriver(''), /executable command/)
  assert.throws(() => processDriver(process.execPath, [false]), /argument strings/)
  assert.throws(
    () => processDriver(process.execPath, [], { shell: true }),
    /Unsupported process option/,
  )
  assert.throws(() => processDriver(process.execPath, [], { env: { VALUE: 1 } }), /string/)
  let accessed = false
  const options = {
    get cwd() {
      accessed = true
      return '/tmp'
    },
  }
  assert.throws(() => processDriver(process.execPath, [], options), /data properties/)
  assert.equal(accessed, false)
  const controller = new AbortController()
  const reason = new Error('withdraw before starting')
  controller.abort(reason)
  const never = processDriver('cordis-nonexistent-binary')
  await assert.rejects(never.acquire(controller.signal), (error) => error === reason)
})
