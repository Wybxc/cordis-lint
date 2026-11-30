import assert from 'node:assert/strict'
import { test } from 'node:test'
import { setImmediate } from 'node:timers/promises'
import { openNativeToolHost } from './native-tool-host.mjs'

test('published Tools dispatches the registered handler only in its DSH scope', async () => {
  const controller = new AbortController()
  const calls = []
  const host = await openNativeToolHost({
    async execute(args, exec) {
      calls.push({ id: exec.callId, signal: exec.signal, key: exec.agent })
      return { value: args.value }
    },
  })
  try {
    await assert.rejects(
      host.root.tools.execute({
        agent: Object.freeze(Object.create(null)),
        signal: controller.signal,
        calls: [{ type: 'tool_call', id: 'foreign', name: 'fixture_tool', arguments: '{}' }],
      }),
      { name: 'ToolExecutorUnavailableError' },
    )
    const result = await host.invoke({ value: 'ok' }, controller.signal, 'exact-call')
    assert.equal(result.isError, false)
    assert.deepEqual(result.value, { value: 'ok' })
    assert.equal(calls.length, 1)
    assert.equal(calls[0].id, 'exact-call')
    assert.equal(calls[0].signal, controller.signal)
    assert.equal(calls[0].key, host.key)

    host.withdraw()
    const missing = await host.invoke({}, controller.signal)
    assert.equal(missing.isError, true)
    assert.equal(host.root.tools.get('fixture_tool', host.key), undefined)
    assert.equal(calls.length, 1)
  } finally {
    await host.close()
  }
})

test('an admitted native tool set cannot retarget a same-name registration', async () => {
  const signal = new AbortController().signal
  const reached = []
  const host = await openNativeToolHost({
    async execute() {
      reached.push('old')
      return 'old'
    },
  })
  let original, replacement
  try {
    original = await host.resolve(signal)
    assert.equal((await host.invoke({}, signal, 'same-id', original)).value, 'old')
    host.withdraw()
    const withdrawReplacement = host.register(async () => {
      reached.push('new')
      return 'new'
    })
    host.withdraw() // The old disposer must leave the replacement installed.
    assert.equal(original.view(host.key).has('fixture_tool'), false)
    const stale = await host.invoke({}, signal, 'same-id', original)
    assert.equal(stale.isError, true)
    assert.equal(stale.error.info.code, 'UNKNOWN_TOOL')
    assert.deepEqual(reached, ['old'])

    replacement = await host.resolve(signal)
    assert.equal((await host.invoke({}, signal, 'same-id', replacement)).value, 'new')
    assert.deepEqual(reached, ['old', 'new'])
    withdrawReplacement()
    assert.equal(replacement.view(host.key).has('fixture_tool'), false)
  } finally {
    original?.dispose()
    replacement?.dispose()
    await host.close()
  }
})

test('a stale native view rejects re-registration of the exact same tool definition', async () => {
  const signal = new AbortController().signal
  const name = 'fixture_tool'
  const id = 'same-wire-id'
  const entries = []
  const execute = function (_, execution) {
    entries.push({ definition: this, token: execution.token, toolSet: execution.toolSet })
    return 'same definition'
  }
  const host = await openNativeToolHost({ name, execute })
  let original
  let replacement
  let withdrawReplacement
  try {
    const registration = () => host.root.tools.view(host.key).registrations.get(name)
    const definition = host.root.tools.get(name, host.key)
    const first = registration()
    assert.equal(first.definition, definition)
    assert.equal(definition.execute, execute)
    original = await host.resolve(signal)
    assert.equal((await host.invoke({}, signal, id, original)).value, 'same definition')

    host.withdraw()
    withdrawReplacement = host.scope.ctx.tools.register(definition)
    assert.equal(host.root.tools.get(name, host.key), definition)
    assert.notEqual(registration(), first)
    assert.equal(registration().definition, definition)
    const stale = await host.invoke({}, signal, id, original)
    assert.equal(stale.isError, true)
    assert.equal(stale.error.info.code, 'UNKNOWN_TOOL')
    assert.equal(entries.length, 1)

    replacement = await host.resolve(signal)
    assert.equal((await host.invoke({}, signal, id, replacement)).value, 'same definition')
    assert.equal(entries.length, 2)
    assert.equal(entries[0].definition, definition)
    assert.equal(entries[1].definition, definition)
    assert.equal(entries[0].toolSet, original)
    assert.equal(entries[1].toolSet, replacement)
    assert.notEqual(entries[0].token, entries[1].token)
  } finally {
    original?.dispose()
    replacement?.dispose()
    withdrawReplacement?.()
    await host.close()
  }
})

test('published Native executor rejects a call cancelled before dispatch', async () => {
  let entries = 0
  const host = await openNativeToolHost({
    async execute() {
      entries++
      return null
    },
  })
  try {
    const result = await host.invoke({}, AbortSignal.abort(new Error('fixture cancelled')))
    assert.equal(result.isError, true)
    assert.equal(result.error.info.code, 'ABORTED_BEFORE_DISPATCH')
    assert.equal(entries, 0)
  } finally {
    await host.close()
  }
})

test(
  'published executor preserves caller cancellation and waits for a started tool',
  { timeout: 5000 },
  async () => {
    const started = Promise.withResolvers()
    const allowFinish = Promise.withResolvers()
    const controller = new AbortController()
    const wrapper = new AbortController()
    const reason = new Error('fixture cooperatively cancelled')
    let bodyFinished = false
    let batchSettled = false
    const host = await openNativeToolHost({
      async execute(_, exec) {
        const signal = exec.signal
        started.resolve({ signal, key: exec.agent })
        await allowFinish.promise
        bodyFinished = true
        signal.throwIfAborted()
        return null
      },
    })
    let pending
    try {
      host.scope.ctx.on('tools/execute', async (exec, next) => {
        const original = exec.signal
        exec.signal = wrapper.signal
        try {
          return await next()
        } finally {
          exec.signal = original
        }
      })
      pending = host.invoke({}, controller.signal).finally(() => {
        batchSettled = true
      })
      const { signal, key } = await started.promise
      assert.equal(key, host.key)
      assert.notEqual(signal, wrapper.signal)
      assert.equal(signal.aborted, false)
      controller.abort(reason)
      assert.equal(wrapper.signal.aborted, false)
      assert.equal(signal.reason, reason)
      await setImmediate()
      assert.equal(batchSettled, false)
      assert.equal(bodyFinished, false)
      allowFinish.resolve()
      const result = await pending
      assert.equal(bodyFinished, true)
      assert.equal(result.isError, true)
      assert.equal(result.error.info.code, 'ABORTED')
      assert.equal(result.error.message, reason.message)
    } finally {
      controller.abort(reason)
      allowFinish.resolve()
      await pending?.catch(() => {})
      await host.close()
    }
  },
)
