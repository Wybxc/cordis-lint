import assert from 'node:assert/strict'
import { setImmediate as tick } from 'node:timers/promises'
import { createManagedPath, createNativePath, requests, seedCache, toolName, value } from './hosts.mjs'

async function nativeCase(initial) {
  const {
    dsh,
    plugin,
    invoke,
    skippedReapplications,
    configure,
    registration: installed,
  } = await createNativePath(initial)
  let registration = installed
  const hold = dsh.hold('native-held', 'post-execute', () => invoke('native-held', requests[0]))
  const beforeDispatch = dsh.hold('native-dispatch', 'dispatch', () =>
    invoke('native-dispatch', requests[0]),
  )
  try {
    const schemas = await dsh.schemas()
    assert.deepEqual(dsh.tools().schemas(), schemas)
    assert.deepEqual(
      schemas.map(({ name }) => name),
      [toolName],
    )
    const replies = await Promise.all(requests.map((args, id) => invoke('native-' + id, args)))
    assert.deepEqual(await hold.entered, replies[0])
    await beforeDispatch.entered
    const old = dsh.tools()
    await dsh.restartPrompt()
    assert.notEqual(dsh.tools(), old)
    assert.equal(skippedReapplications(), 1)
    assert.deepEqual(await dsh.schemas(), [])
    assert.equal((await invoke('native-missing', requests[0])).error.info.code, 'UNKNOWN_TOOL')
    beforeDispatch.release()
    assert.equal((await beforeDispatch.pending).error.info.code, 'UNKNOWN_TOOL')
    hold.release()
    assert.deepEqual(await hold.pending, replies[0])

    await registration.dispose()
    registration = await dsh.root.plugin(plugin)
    assert.deepEqual(await dsh.schemas(), schemas)
    assert.deepEqual(await invoke('native-reinstalled', requests[0]), replies[0])

    configure({ ...initial, promptLanguage: 'zh' })
    const localizedCatalog = await dsh.schemas()
    assert.notDeepEqual(localizedCatalog, schemas)
    configure({ ...initial, promptLanguage: 'zh', disabledTools: [toolName] })
    assert.deepEqual(await dsh.schemas(), [])
    return { schemas, replies, localizedCatalog }
  } finally {
    hold.release()
    beforeDispatch.release()
    await Promise.allSettled([hold.pending, beforeDispatch.pending])
    await registration.dispose()
    await dsh.close()
  }
}

async function managedCase(initial, reference) {
  const {
    dsh,
    runtime,
    prompt,
    tools,
    mount,
    registration: installed,
    facade,
    invoke,
  } = await createManagedPath(initial)
  let registration = installed
  const visible = async () =>
    value(await facade.schemas()).map(({ value, count }) => {
      assert.equal(count, 1)
      // Model schemas cross a JSON boundary; runtime snapshots use null prototypes.
      return JSON.parse(JSON.stringify(value))
    })
  const old = runtime.inspect().instances
  const hold = dsh.hold('managed-held', 'post-execute', () => invoke('managed-held', requests[0]))
  const beforeDispatch = dsh.hold('managed-dispatch', 'dispatch', () =>
    invoke('managed-dispatch', requests[0]),
  )
  try {
    assert.deepEqual(await visible(), reference.schemas)
    assert.deepEqual(dsh.tools().schemas(), [])
    const replies = await Promise.all(requests.map((args, id) => invoke('managed-' + id, args)))
    assert.deepEqual(replies.map(value), reference.replies)
    assert.deepEqual(await hold.entered, reference.replies[0])
    await beforeDispatch.entered

    let restarted = false
    const restart = runtime.restart(prompt).then(() => {
      restarted = true
    })
    await tick()
    assert.equal(restarted, false)
    const draining = runtime.inspect().instances
    assert.deepEqual(
      draining.map(({ generation, phase }) => ({ generation, phase })),
      old.map(({ generation }) => ({ generation, phase: 'draining' })),
    )
    assert.equal((await facade.schemas()).kind, 'absent')
    assert.equal((await invoke('managed-rejected', requests[0])).kind, 'absent')

    beforeDispatch.release()
    assert.deepEqual(value(await beforeDispatch.pending), reference.replies[0])
    assert.equal(restarted, false)
    hold.release()
    assert.deepEqual(value(await hold.pending), reference.replies[0])
    await restart
    const fresh = runtime.inspect().instances
    assert.equal(fresh.length, old.length)
    for (const [index, { generation, instance, phase }] of fresh.entries()) {
      assert.equal(instance, old[index].instance)
      assert.notEqual(generation, old[index].generation)
      assert.equal(phase, 'active')
    }
    assert.deepEqual(await visible(), reference.schemas)
    assert.deepEqual(value(await invoke('managed-fresh', requests[0])), reference.replies[0])

    await runtime.dispose(registration)
    assert.deepEqual(await visible(), [])
    assert.equal((await invoke('managed-removed', requests[0])).kind, 'absent')
    registration = mount({ ...initial, promptLanguage: 'zh' })
    await runtime.settle()
    assert.deepEqual(await visible(), reference.localizedCatalog)
    await runtime.dispose(registration)
    registration = mount({ ...initial, disabledTools: [toolName] })
    await runtime.settle()
    assert.deepEqual(await visible(), [])
  } finally {
    hold.release()
    beforeDispatch.release()
    await Promise.allSettled([hold.pending, beforeDispatch.pending])
    await runtime.dispose(registration)
    await runtime.dispose(tools)
    await runtime.dispose(prompt)
    assert.deepEqual(runtime.inspect(), { instances: [], cleanupFailures: [] })
    await dsh.close()
  }
}

seedCache()
const initial = { promptLanguage: 'en', disabledTools: [] }
const reference = await nativeCase(initial)
assert.equal(reference.replies[0].value.hits.length, 2)
assert.equal(reference.replies[1].value.hits.length, 1)
assert.equal(reference.replies[2].value.hits.length, 0)
assert.equal(reference.replies[3].isError, true)
await managedCase(initial, reference)
console.log('cache_search parity and provider-restart comparison passed')
