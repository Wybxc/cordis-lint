import assert from 'node:assert/strict'
import { setImmediate, setTimeout } from 'node:timers/promises'
import { fileURLToPath } from 'node:url'
import { createLifecycleRuntime } from 'cordis-safe'
import { processDriver } from 'cordis-safe/process'
import { openNativeToolHost } from './native-tool-host.mjs'
import { captureTool, forwardManagedTool, ToolProvider, ToolWorker } from './managed-tool-ingress.ts'

const workerPath = fileURLToPath(new URL('../../dsh-windows-mcp/fixture/worker.mjs', import.meta.url))
function alive(pid) {
  try {
    process.kill(pid, 0)
    return true
  } catch (error) {
    if (error?.code === 'ESRCH') return false
    throw error
  }
}

function bounded(promise, stage) {
  return Promise.race([
    promise,
    setTimeout(8000, undefined, { ref: false }).then(() => {
      throw new Error('Timed out waiting for ' + stage + '.')
    }),
  ])
}

export async function runNativeToolIngressEvidence() {
  const runtime = createLifecycleRuntime({ roots: [ToolProvider, ToolWorker], traceIngress: true })
  const trace = []
  const checkpoints = {}
  function checkpoint(name) {
    trace.push(...runtime.takeLifecycleTrace())
    checkpoints[name] = trace.length
  }
  const native = {}
  const caller = new AbortController()
  const wrapper = new AbortController()
  const cancelled = new Error('The native caller cancelled the tool.')
  const ready = Promise.withResolvers()
  const releasing = Promise.withResolvers()
  const allowClose = Promise.withResolvers()
  const driver = processDriver(process.execPath, [workerPath, 'native egress'])
  const provider = runtime.install(ToolProvider, undefined)
  const old = runtime.install(ToolWorker, {
    label: 'old',
    driver: {
      acquire: driver.acquire,
      async release(lease) {
        const pid = lease.pid()
        releasing.resolve(pid)
        checkpoint('claimed')
        await allowClose.promise
        await driver.release(lease)
        assert.equal(alive(pid), false)
        checkpoint('physicalClose')
      },
    },
    started: (pid, signal) => ready.resolve({ pid, signal }),
  })
  const ingress = captureTool(runtime)
  const cached = captureTool(runtime)
  const forward = forwardManagedTool(ingress)
  const wrap = (side, execute) => (args, execution) => {
    assert.equal(native[side], undefined, side + ' executes once')
    const { token, callId, agent: scope, signal } = execution
    native[side] = { token, callId, scope, signal }
    return execute(args, execution)
  }

  let host
  let fresh
  let freshIngress
  let oldPending
  let closing
  let retiring
  try {
    host = await openNativeToolHost({ execute: wrap('old', forward) })
    host.scope.ctx.on('tools/execute', async (execution, next) => {
      const callerSignal = execution.signal
      execution.signal = wrapper.signal
      try {
        return await next()
      } finally {
        execution.signal = callerSignal
      }
    })
    const oldSet = await host.resolve()
    const requestId = 'shared-wire-call'
    const preAborted = await host.invoke(
      { hold: true },
      AbortSignal.abort(cancelled),
      requestId,
      oldSet,
    )
    assert.equal(preAborted.error?.info.code, 'ABORTED_BEFORE_DISPATCH')
    assert.equal(native.old, undefined)

    oldPending = host.invoke({ hold: true }, caller.signal, requestId, oldSet).then((answer) => {
      checkpoint('oldSettled')
      return answer
    })
    const { pid, signal } = await bounded(ready.promise, 'the admitted child to start')
    checkpoint('entered')
    assert.ok(alive(pid))
    assert.equal(native.old.scope, host.key)
    assert.notEqual(native.old.signal, caller.signal)
    assert.notEqual(native.old.signal, wrapper.signal)
    assert.equal(signal.aborted, false)
    caller.abort(cancelled)
    assert.equal(await bounded(releasing.promise, 'claim on the old process'), pid)
    assert.equal(signal.reason, cancelled)
    assert.equal(native.old.signal.reason, cancelled)
    assert.equal(wrapper.signal.aborted, false)

    closing = ingress.close().then(() => checkpoint('drained'))
    retiring = runtime.dispose(old)
    host.withdraw()
    fresh = runtime.install(ToolWorker, {
      label: 'fresh',
      driver,
      started() {
        throw new Error('Fresh request did not ask for a process.')
      },
    })
    const replacement = captureTool(runtime)
    freshIngress = replacement
    const forwardFresh = forwardManagedTool(replacement)
    host.register(wrap('fresh', forwardFresh))
    const stale = await host.invoke({}, new AbortController().signal, requestId, oldSet)
    assert.equal(stale.error?.info.code, 'UNKNOWN_TOOL')
    assert.equal(native.fresh, undefined)
    for (const staleIngress of [ingress, cached])
      assert.deepEqual(await staleIngress.invoke({}), { kind: 'absent' })

    const freshSet = await host.resolve()
    const answer = await bounded(
      host.invoke({}, new AbortController().signal, requestId, freshSet),
      'fresh same-name request',
    )
    assert.equal(answer.isError, false)
    assert.deepEqual(answer.value, { kind: 'value', value: 'fresh' })
    checkpoint('freshSettled')
    assert.equal(native.fresh.scope, host.key)
    assert.equal(native.fresh.callId, native.old.callId)
    assert.notEqual(native.fresh.token, native.old.token)
    await setImmediate()
    assert.ok(alive(pid))
    assert.equal(checkpoints.oldSettled, undefined)
    assert.equal(checkpoints.drained, undefined)

    allowClose.resolve()
    const stopped = await bounded(oldPending, 'native cancellation result')
    assert.equal(stopped.error?.info.code, 'ABORTED')
    assert.equal(alive(pid), false)
    await bounded(Promise.all([closing, retiring]), 'managed drain')
  } finally {
    caller.abort(cancelled)
    allowClose.resolve()
    await oldPending?.catch(() => {})
    await Promise.all([cached.close(), ingress.close(), freshIngress?.close(), closing])
    if (fresh) await runtime.dispose(fresh)
    await runtime.dispose(old)
    await runtime.dispose(provider)
    await host?.close()
    trace.push(...runtime.takeLifecycleTrace())
  }
  assert.deepEqual(runtime.inspect().cleanupFailures, [])
  return { trace, ingressTrace: runtime.takeIngressTrace(), checkpoints, native }
}
