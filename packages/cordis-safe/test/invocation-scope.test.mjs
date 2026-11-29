import assert from 'node:assert/strict'
import { test } from 'node:test'
import { InvocationScope } from '../lib/effects/invocation.js'

const turn = () => new Promise((resolve) => setImmediate(resolve))
const operations = (entries) => new Map(Object.entries(entries))

function deferred() {
  return Promise.withResolvers()
}

function completionOf(promise) {
  let complete = false
  void promise.then(
    () => {
      complete = true
    },
    () => {
      complete = true
    },
  )
  return () => complete
}

test('a synchronous handler revokes escaped methods before detached operations have drained', async () => {
  const service = {}
  const host = deferred()
  const scope = new InvocationScope((requested) =>
    requested === service ? operations({ wait: () => host.promise }) : undefined,
  )
  let escaped
  let detached
  const result = scope.run((invocation) => {
    escaped = invocation.use(service).wait
    detached = escaped()
    return 'done'
  })
  const completed = completionOf(result)

  assert.throws(escaped, /scope is closed/)
  await turn()
  assert.equal(completed(), false)
  host.resolve('private late result')
  await assert.rejects(detached, /scope is closed/)
  assert.equal(await result, 'done')
})

test('cancel revokes operations immediately and waits for the handler, detached work, and release', async () => {
  const service = {}
  const signal = new AbortController()
  const inside = deferred()
  const body = deferred()
  const host = deferred()
  const released = []
  const scope = new InvocationScope(() => undefined, {
    signal: signal.signal,
    resourceOf: (requested) =>
      requested === service ? () => operations({ wait: () => host.promise }) : undefined,
  })

  let escaped
  let abortSeen = false
  const result = scope.run(async (invocation) => {
    const resource = await invocation.acquire(service, {
      acquire: () => 'raw-resource',
      release: (value) => {
        released.push(value)
      },
    })
    escaped = resource.wait
    void escaped()
    inside.resolve()
    await body.promise
  })
  const completed = completionOf(result)
  await inside.promise
  const reason = new Error('cancelled')
  scope.signal.addEventListener('abort', () => {
    abortSeen = true
    assert.throws(escaped, reason)
  })
  signal.abort(reason)
  assert.equal(abortSeen, true)
  await turn()
  assert.equal(completed(), false)
  assert.deepEqual(released, [])

  body.resolve()
  await turn()
  assert.equal(completed(), false)
  assert.deepEqual(released, [])

  host.resolve('late')
  await assert.rejects(result, reason)
  assert.deepEqual(released, ['raw-resource'])
})

test('a pending acquisition compensates exactly once without exposing its late result', async () => {
  const service = {}
  const started = deferred()
  const body = deferred()
  const acquired = deferred()
  const raw = { private: true }
  const released = []
  let projected = false
  const scope = new InvocationScope(() => undefined, {
    resourceOf: (requested) =>
      requested === service
        ? () => {
            projected = true
            return operations({})
          }
        : undefined,
  })

  let pending
  const result = scope.run(async (invocation) => {
    pending = invocation.acquire(service, {
      acquire: () => {
        started.resolve()
        return acquired.promise
      },
      release: (value) => {
        released.push(value)
      },
    })
    await body.promise
  })
  const completed = completionOf(result)
  await started.promise
  const reason = new Error('stopped before acquire')
  scope.cancel(reason)
  acquired.resolve(raw)
  await assert.rejects(pending, reason)
  assert.equal(projected, false)
  assert.equal(completed(), false)
  assert.deepEqual(released, [raw])

  body.resolve()
  await assert.rejects(result, reason)
  assert.deepEqual(released, [raw])
})

test('resource cleanup is newest first, continues after errors, and reports them', async () => {
  const service = {}
  const released = []
  const failure = new Error('handler failed')
  const leak = new Error('release failed')
  const scope = new InvocationScope(() => undefined, {
    resourceOf: () => (raw) => operations({ id: () => raw }),
  })
  const result = scope.run(async (invocation) => {
    const first = await invocation.acquire(service, {
      acquire: () => 'first',
      release: (value) => {
        released.push(value)
      },
    })
    const second = await invocation.acquire(service, {
      acquire: () => 'second',
      release: (value) => {
        released.push(value)
        throw leak
      },
    })
    assert.equal(first.id(), 'first')
    assert.equal(second.id(), 'second')
    throw failure
  })
  await assert.rejects(result, (error) => {
    assert.ok(error instanceof AggregateError)
    assert.deepEqual(error.errors, [failure, leak])
    return true
  })
  assert.deepEqual(released, ['second', 'first'])
})

test('pre-aborted invocations skip the handler, and unauthorized resources cannot start', async () => {
  const reason = new Error('already stopped')
  const preAborted = new InvocationScope(() => undefined, { signal: AbortSignal.abort(reason) })
  await assert.rejects(
    preAborted.run(() => assert.fail('pre-aborted handler ran')),
    reason,
  )

  const scope = new InvocationScope(() => undefined)
  await scope.run(async (invocation) => {
    let acquired = false
    await assert.rejects(
      invocation.acquire(
        {},
        {
          acquire() {
            acquired = true
          },
          release() {},
        },
      ),
      /outside this invocation/,
    )
    assert.equal(acquired, false)
  })
})

test('resource driver validation does not invoke accessors or proxy traps', async () => {
  const service = {}
  const assertNoEffects = () => assert.fail('invalid driver performed an effect')
  const scope = new InvocationScope(() => undefined, {
    resourceOf: () => assertNoEffects,
  })
  const methods = { acquire: assertNoEffects, release: assertNoEffects }
  const inheritedAccessor = Object.create(methods, {
    acquire: { get: assertNoEffects },
  })
  const releaseAccessor = {
    acquire: assertNoEffects,
    get release() {
      return assertNoEffects()
    },
  }
  const proxy = new Proxy(methods, {
    get: assertNoEffects,
    getOwnPropertyDescriptor: assertNoEffects,
    getPrototypeOf: assertNoEffects,
  })
  const inheritedProxy = Object.create(proxy, {
    acquire: { value: assertNoEffects },
  })

  await scope.run(async (invocation) => {
    for (const driver of [inheritedAccessor, releaseAccessor, proxy, inheritedProxy]) {
      await assert.rejects(invocation.acquire(service, driver), {
        message: 'A resource driver requires acquire and release.',
      })
    }
  })
})

test('resource drivers use inherited data methods with their original receiver', async () => {
  const service = {}
  const raw = { id: () => 'kept' }
  class Driver {
    #value = raw
    acquire(signal) {
      assert.equal(signal.aborted, false)
      return this.#value
    }
    release(value) {
      assert.equal(value, this.#value)
      this.#value = undefined
    }
    get released() {
      return this.#value === undefined
    }
  }
  const driver = new Driver()
  const scope = new InvocationScope(() => undefined, {
    resourceOf: () => (value) => operations(value),
  })
  assert.equal(
    await scope.run(async (invocation) => {
      const resource = await invocation.acquire(service, driver)
      assert.equal(driver.released, false)
      return resource.id()
    }),
    'kept',
  )
  assert.equal(driver.released, true)
})
