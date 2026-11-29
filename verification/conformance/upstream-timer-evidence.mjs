import assert from 'node:assert/strict'
import { createRequire } from 'node:module'
import { DatabaseSync } from 'node:sqlite'
import { clearInterval, clearTimeout, setInterval, setTimeout } from 'node:timers'
import { setTimeout as delay } from 'node:timers/promises'

async function waitForNativeTimer(pending) {
  const deadline = new AbortController()
  try {
    return await Promise.race([
      pending,
      delay(5_000, undefined, { signal: deadline.signal }).then(() => {
        throw new Error('The upstream Node timer did not deliver.')
      }),
    ])
  } finally {
    deadline.abort()
  }
}

/** Run the pinned upstream EDSL reducer with real Node notifications and SQLite. */
export async function verifyUpstreamTimerRuntime(runtimeModule) {
  const require = createRequire(import.meta.url)
  const { I, Manager, prim, useClock, unwrap } = require(runtimeModule)
  const timeout = prim('timeout')
  const selected = Promise.withResolvers()
  const restore = useClock({
    setTimeout(deliver, ms) {
      // Retain a real notification after the native timer selected it. Release
      // still goes through the actual EDSL primitive before delivery resumes.
      return setTimeout(() => selected.resolve(deliver), ms)
    },
    clearTimeout,
    setInterval,
    clearInterval,
  })
  const pending = new Manager()
  let calls = 0
  const pendingOwner = pending.install({
    name: 'upstream pending timer',
    inject: [],
    optional: [],
    provide: [],
    *body() {
      yield I.resource(timeout, [1, () => calls++])
    },
  })
  try {
    pending.settle()
    const deliver = await waitForNativeTimer(selected.promise)
    pending.dispose(pendingOwner)
    pending.settle()
    deliver()
    assert.equal(calls, 0)
    assert.equal(pending.resources().released.length, 1)
    assert.deepEqual(pending.resources().held, [])
  } finally {
    pending.dispose(pendingOwner)
    pending.settle()
    restore()
  }

  const entered = Promise.withResolvers()
  const resume = Promise.withResolvers()
  const bodyFinished = Promise.withResolvers()
  void bodyFinished.promise.catch(() => {})
  const audit = []
  const lease = {
    acquire() {
      const db = new DatabaseSync(':memory:')
      db.exec('CREATE TABLE notes (id INTEGER); INSERT INTO notes VALUES (1)')
      return db
    },
    release(db) {
      db.close()
      audit.push('SQLite released')
    },
  }
  const running = new Manager()
  const runningOwner = running.install({
    name: 'upstream asynchronous timer',
    inject: [],
    optional: [],
    provide: [],
    *body() {
      const captured = yield I.resource(lease, [])
      yield I.resource(timeout, [
        1,
        async () => {
          try {
            const db = unwrap(captured)
            assert.equal(db.prepare('SELECT id FROM notes').get().id, 1)
            audit.push('batch entered')
            entered.resolve()
            await resume.promise
            assert.throws(() => db.prepare('SELECT id FROM notes').get(), {
              code: 'ERR_INVALID_STATE',
            })
            audit.push('batch ended')
            bodyFinished.resolve()
          } catch (error) {
            entered.reject(error)
            bodyFinished.reject(error)
          }
        },
      ])
    },
  })
  try {
    running.settle()
    await waitForNativeTimer(entered.promise)
    running.dispose(runningOwner)
    running.settle()
    assert.deepEqual(audit, ['batch entered', 'SQLite released'])
    assert.equal(running.resources().released.length, 2)
    assert.deepEqual(running.resources().leaked, [])
    resume.resolve()
    await bodyFinished.promise
    assert.deepEqual(audit, ['batch entered', 'SQLite released', 'batch ended'])
  } finally {
    resume.resolve()
    running.dispose(runningOwner)
    running.settle()
  }
}
