import assert from 'node:assert/strict'
import { setImmediate, setTimeout } from 'node:timers/promises'
import { fileURLToPath } from 'node:url'
import { createLifecycleRuntime } from 'cordis-safe'
import { processDriver } from 'cordis-safe/process'
import { openNativeToolHost } from './native-tool-host.mjs'
import {
  captureTool,
  forwardManagedTool,
  observeManagedTool,
  ToolProvider,
  ToolWorker,
} from './managed-tool-ingress.ts'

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
  const ingressTrace = []
  const checkpoints = {}
  function checkpoint(name) {
    trace.push(...runtime.takeLifecycleTrace())
    checkpoints[name] = trace.length
  }
  function oneIngress(kind) {
    const receipts = runtime.takeIngressTrace()
    ingressTrace.push(...receipts)
    const matching = receipts.filter((receipt) => receipt.kind === kind)
    assert.equal(matching.length, 1, kind + ' receipt at the observed boundary')
    return matching[0]
  }
  const native = {}
  const registrations = {}
  const managedEntries = {}
  function entered(label, input) {
    assert.equal(managedEntries[label], undefined, label + ' handler enters once')
    managedEntries[label] = { label, input }
  }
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
    entered,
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
  const oldCapture = oneIngress('capture')
  const cached = captureTool(runtime)
  oneIngress('capture')
  const forward = forwardManagedTool(ingress)
  const toolName = 'fixture_tool'
  let host
  function wrap(side, adapter) {
    return observeManagedTool(adapter, (definition, forwarded, args, execution) => {
      assert.equal(native[side], undefined, side + ' executes once')
      const { token, callId, agent: scope, signal, toolSet, name } = execution
      assert.equal(name, toolName)
      assert.equal(scope, host.key)
      assert.equal(args, execution.arguments)
      assert.equal(host.root.tools.executable(name, scope, toolSet), definition)
      const registration = host.root.tools.view(scope).registrations.get(name)
      assert.equal(registration.definition, definition)
      native[side] = {
        token,
        callId,
        scope,
        signal,
        toolSet,
        definition,
        registration,
        execute: definition.execute,
        adapter: forwarded,
        args,
        dispatch: oneIngress('dispatch'),
      }
    })
  }
  function identifyRegistration(side, execute, adapter, toolSet, capture) {
    const definition = toolSet.view(host.key).get(toolName)
    const registration = host.root.tools.view(host.key).registrations.get(toolName)
    assert.equal(registration.definition, definition)
    assert.equal(definition.execute, execute)
    registrations[side] = { definition, registration, execute, adapter, toolSet, capture }
  }
  const executeOld = wrap('old', forward)

  let oldSet
  let freshSet
  let fresh
  let freshIngress
  let oldPending
  let closing
  let retiring
  try {
    host = await openNativeToolHost({ name: toolName, execute: executeOld })
    host.scope.ctx.on('tools/execute', async (execution, next) => {
      const callerSignal = execution.signal
      execution.signal = wrapper.signal
      try {
        return await next()
      } finally {
        execution.signal = callerSignal
      }
    })
    oldSet = await host.resolve()
    identifyRegistration('old', executeOld, forward, oldSet, oldCapture)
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
      entered,
      driver,
      started() {
        throw new Error('Fresh request did not ask for a process.')
      },
    })
    const replacement = captureTool(runtime)
    const freshCapture = oneIngress('capture')
    freshIngress = replacement
    const forwardFresh = forwardManagedTool(replacement)
    const executeFresh = wrap('fresh', forwardFresh)
    host.register(executeFresh)
    const stale = await host.invoke({}, new AbortController().signal, requestId, oldSet)
    assert.equal(stale.error?.info.code, 'UNKNOWN_TOOL')
    assert.equal(native.fresh, undefined)
    for (const staleIngress of [ingress, cached])
      assert.deepEqual(await staleIngress.invoke({}), { kind: 'absent' })

    freshSet = await host.resolve()
    identifyRegistration('fresh', executeFresh, forwardFresh, freshSet, freshCapture)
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
    oldSet?.dispose()
    freshSet?.dispose()
    await host?.close()
    trace.push(...runtime.takeLifecycleTrace())
    ingressTrace.push(...runtime.takeIngressTrace())
  }
  assert.deepEqual(runtime.inspect().cleanupFailures, [])
  return { trace, ingressTrace, checkpoints, native, registrations, managedEntries }
}
