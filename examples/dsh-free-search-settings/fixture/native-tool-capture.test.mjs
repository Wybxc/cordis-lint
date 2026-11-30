import assert from 'node:assert/strict'
import { test } from 'node:test'
import { createLifecycleRuntime } from 'cordis-safe'
import { openNativeToolHost } from './native-tool-host.mjs'
import {
  captureTool,
  forwardManagedTool,
  ToolProvider,
  ToolRoute,
  ToolWorker,
} from './managed-tool-ingress.ts'

const toolName = 'fixture_tool'
const initialId = 'initial-call'
const pausedId = 'paused-call'
const value = { kind: 'value', value: 'worker' }
const absent = { kind: 'absent' }
const managedCalls = (runtime) => runtime.takeLifecycleTrace().filter(({ kind }) => kind === 'call')

async function invokeAcrossProviderRestart(makeHandler) {
  const runtime = createLifecycleRuntime({ roots: [ToolProvider, ToolWorker], traceLifecycle: true })
  const provider = runtime.install(ToolProvider)
  const unexpectedWork = () => assert.fail('The callback should not start a process.')
  const worker = runtime.install(ToolWorker, {
    label: 'worker',
    driver: { acquire: unexpectedWork, release: unexpectedWork },
    started: unexpectedWork,
  })
  const ingress = captureTool(runtime)
  const execute = makeHandler(runtime, ingress)
  const executed = []
  const entered = Promise.withResolvers()
  const resume = Promise.withResolvers()
  const signal = new AbortController().signal
  let host
  let toolSet
  let pending
  let fresh
  try {
    host = await openNativeToolHost({
      name: toolName,
      execute(args, execution) {
        executed.push(execution.callId)
        return execute(args, execution)
      },
    })
    const registration = host.root.tools.get(toolName, host.key)
    toolSet = await host.resolve(signal)
    host.scope.ctx.on('tools/execute', async (execution, next) => {
      if (execution.callId === pausedId) {
        entered.resolve()
        await resume.promise
      }
      return next()
    })

    const first = await host.invoke({}, signal, initialId, toolSet)
    assert.equal(first.isError, false)
    assert.deepEqual(first.value, value)
    const initial = managedCalls(runtime)
    assert.equal(initial.length, 1)

    pending = host.invoke({}, signal, pausedId, toolSet)
    await entered.promise
    assert.deepEqual(executed, [initialId])
    // The native registry entry and its resolved view stay live across the managed restart.
    await runtime.restart(provider)
    assert.equal(toolSet.view(host.key).has(toolName), true)
    assert.equal(host.root.tools.get(toolName, host.key), registration)
    assert.deepEqual(managedCalls(runtime), [])

    resume.resolve()
    const resumed = await pending
    assert.equal(resumed.isError, false)
    assert.deepEqual(executed, [initialId, pausedId])
    const resumedCalls = managedCalls(runtime)

    fresh = captureTool(runtime)
    assert.deepEqual(await fresh.invoke({}), value)
    const replacement = managedCalls(runtime)
    assert.equal(replacement.length, 1)
    assert.notEqual(replacement[0].registry, initial[0].registry)
    assert.notEqual(replacement[0].registration, initial[0].registration)
    return { resumed: resumed.value, resumedCalls, replacement: replacement[0] }
  } finally {
    resume.resolve()
    await pending?.catch(() => {})
    await Promise.all([ingress.close(), fresh?.close()])
    await runtime.dispose(worker)
    await runtime.dispose(provider)
    toolSet?.dispose()
    await host?.close()
  }
}

test(
  'a still-live native tool cannot retarget its captured callback after a provider restart',
  { timeout: 10000 },
  async () => {
    const captured = await invokeAcrossProviderRestart((_, ingress) => forwardManagedTool(ingress))
    assert.deepEqual(captured.resumed, absent)
    assert.deepEqual(captured.resumedCalls, [])

    // The control changes only the adapter, replacing exact capture with late dispatch.
    const lateDispatch = await invokeAcrossProviderRestart(
      (runtime) =>
        (args, { signal }) =>
          runtime.bind(ToolRoute, { signal }).run(args),
    )
    assert.deepEqual(lateDispatch.resumed, value)
    assert.equal(lateDispatch.resumedCalls.length, 1)
    assert.equal(lateDispatch.resumedCalls[0].registry, lateDispatch.replacement.registry)
    assert.equal(lateDispatch.resumedCalls[0].registration, lateDispatch.replacement.registration)
  },
)
