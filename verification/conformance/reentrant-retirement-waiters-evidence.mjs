import assert from 'node:assert/strict'
import { createHook } from 'node:async_hooks'
import { setImmediate as nextTurn } from 'node:timers/promises'

export async function runReentrantRetirementWaitersEvidence(api, wait) {
  assert.ok(wait === 'settle' || wait === 'drainRetired')
  const gate = () => ({ entered: Promise.withResolvers(), resume: Promise.withResolvers() })
  const firstRelease = gate()
  const nextRelease = gate()
  const worker = (name, release) =>
    api.defineComponent({ name }, (ctx) => {
      ctx.acquire({
        acquire: () => name,
        async release() {
          release.entered.resolve()
          await release.resume.promise
        },
      })
    })
  const First = worker('initial retiring worker', firstRelease)
  const Next = worker('reentrant retiring worker', nextRelease)
  const runtime = api.createLifecycleRuntime({
    roots: [First, Next],
    traceRetirementScheduling: true,
  })
  const first = runtime.install(First, undefined)
  const next = runtime.install(Next, undefined)
  let creationArmed = false
  let resolutionArmed = false
  let firstWaitId
  let newerWait
  let hookFailure
  const hook = createHook({
    init(id, kind) {
      if (!creationArmed || kind !== 'PROMISE') return
      creationArmed = false
      firstWaitId = id
    },
    promiseResolve(id) {
      if (!resolutionArmed || id !== firstWaitId) return
      resolutionArmed = false
      hook.disable()
      try {
        runtime.requestDispose(next)
        newerWait = runtime[wait]()
      } catch (error) {
        hookFailure = { error }
      }
    },
  })

  try {
    runtime.requestDispose(first)
    await firstRelease.entered.promise
    let initialWait
    hook.enable()
    try {
      creationArmed = true
      initialWait = runtime[wait]()
    } finally {
      creationArmed = false
      hook.disable()
    }
    assert.ok(firstWaitId !== undefined)

    hook.enable()
    try {
      resolutionArmed = true
      firstRelease.resume.resolve()
      await initialWait
    } finally {
      resolutionArmed = false
      hook.disable()
    }
    if (hookFailure) throw hookFailure.error
    assert.ok(newerWait, 'Resolving the first waiter must reenter the host and register another.')
    await nextRelease.entered.promise
    let resolved = false
    void newerWait.then(() => {
      resolved = true
    })
    await nextTurn()
    assert.deepEqual(
      runtime.inspect().instances.map(({ phase }) => phase),
      ['draining'],
    )
    assert.equal(resolved, false, `Reentrant ${wait} must await the newly requested work.`)

    nextRelease.resume.resolve()
    await newerWait
    assert.equal(resolved, true)
    assert.deepEqual(runtime.inspect(), { instances: [], cleanupFailures: [] })
  } finally {
    hook.disable()
    firstRelease.resume.resolve()
    nextRelease.resume.resolve()
    await Promise.all([runtime.dispose(first), runtime.dispose(next)])
  }
  return runtime.takeChronologicalTrace()
}
