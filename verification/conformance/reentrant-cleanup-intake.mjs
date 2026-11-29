import assert from 'node:assert/strict'
import { createHook } from 'node:async_hooks'
import { setImmediate as nextTurn } from 'node:timers/promises'

export async function runReentrantCleanupIntakeEvidence(api) {
  const slow = Promise.withResolvers()
  const entered = Promise.withResolvers()
  const releases = []
  const worker = (name, release) =>
    api.defineComponent({ name }, (ctx) => {
      ctx.acquire({ acquire: () => name, release })
    })
  const Early = worker('earlier-scanned cleanup', () => {
    releases.push('early')
  })
  const Late = worker('later-scanned cleanup', async () => {
    releases.push('late starts')
    entered.resolve()
    await slow.promise
    releases.push('late finishes')
  })
  const runtime = api.createLifecycleRuntime({
    roots: [Early, Late],
    traceRetirementScheduling: true,
  })
  const early = runtime.install(Early, undefined)
  const late = runtime.install(Late, undefined)
  const rows = runtime.inspect().instances
  const generation = (name) => rows.find(({ component }) => component === name)?.generation
  const earlyGeneration = generation('earlier-scanned cleanup')
  const lateGeneration = generation('later-scanned cleanup')
  assert.ok(Number.isSafeInteger(earlyGeneration) && Number.isSafeInteger(lateGeneration))
  await runtime.settle()

  let armed = false
  let reentered = false
  let hookFailure
  const hook = createHook({
    init(_asyncId, type) {
      if (!armed || type !== 'PROMISE') return
      armed = false
      reentered = true
      try {
        runtime.requestDispose(early)
      } catch (error) {
        hookFailure = { error }
      }
    },
  })
  const trace = []
  try {
    hook.enable()
    try {
      armed = true
      runtime.requestDispose(late)
    } finally {
      armed = false
      hook.disable()
    }
    if (hookFailure) throw hookFailure.error
    assert.equal(reentered, true)

    trace.push(...runtime.takeChronologicalTrace())
    const queued = (generation) =>
      trace.findIndex((row) => row.kind === 'cleanup-queued' && row.generation === generation)
    const earlyClose = trace.findIndex(
      (row) =>
        row.kind === 'lifecycle' &&
        row.event.kind === 'close' &&
        row.event.generation === earlyGeneration,
    )
    const boundary = trace.findIndex(
      ({ kind }, index) => index > earlyClose && kind === 'retirement-pump-end',
    )
    assert.ok(queued(lateGeneration) >= 0 && queued(lateGeneration) < earlyClose)
    assert.ok(earlyClose < queued(earlyGeneration) && queued(earlyGeneration) < boundary)

    await entered.promise
    await nextTurn()
    assert.deepEqual(releases, ['late starts', 'early'])
    assert.deepEqual(
      runtime.inspect().instances.map(({ component }) => component),
      ['later-scanned cleanup'],
    )
  } finally {
    slow.resolve()
    await Promise.all([runtime.dispose(early), runtime.dispose(late)])
  }
  assert.deepEqual(releases, ['late starts', 'early', 'late finishes'])
  assert.deepEqual(runtime.inspect(), { instances: [], cleanupFailures: [] })
  trace.push(...runtime.takeChronologicalTrace())
  return { trace }
}
