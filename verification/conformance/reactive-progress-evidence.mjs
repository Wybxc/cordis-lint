import assert from 'node:assert/strict'
import { DatabaseSync } from 'node:sqlite'

async function runFeedback(api, limit) {
  const {
    callback,
    createLifecycleRuntime,
    defineComponent,
    defineRealm,
    defineService,
    operation,
    priorityRegister,
  } = api
  const Store = defineService('feedback store', { epoch: operation() })
  const Routes = defineService('feedback route', { epoch: callback() })
  const Bucket = defineService('feedback bucket', { epoch: priorityRegister() })
  const Observed = defineService('feedback observation', { read: operation() })
  const realm = defineRealm('ranked feedback')
  const stop = Promise.withResolvers()
  const followups = []
  const published = []
  const released = []
  const databases = []
  const watched = []
  let handle
  let launched = 0
  let activation = 0
  let notifications = 0
  let armed = true

  const Source = defineComponent({ name: 'stable source', exports: [Bucket] }, (ctx) => {
    ctx.provide(Bucket)
  })
  const Watcher = defineComponent(
    { name: 'stable observer', requires: [Bucket], provides: [Observed] },
    (ctx) => {
      ctx.derive(
        { service: Bucket, member: 'epoch', keys: [] },
        Observed,
        ({ revision, observation }) => {
          const value = observation.kind === 'value' ? observation.value : null
          watched.push({ revision, value })
          return {
            async read() {
              return value
            },
          }
        },
      )
    },
  )
  const Owner = defineComponent(
    { name: 'notification feedback', requires: [Bucket], exports: [Store, Routes] },
    (ctx) => {
      const epoch = ++activation
      ctx.use(Bucket).epoch({ value: epoch })
      ctx.start(async (startup) => {
        launched++
        const database = await startup.acquire({
          acquire() {
            const database = new DatabaseSync(':memory:')
            try {
              database.exec('CREATE TABLE generation (epoch INTEGER NOT NULL)')
              database.prepare('INSERT INTO generation (epoch) VALUES (?)').run(epoch)
              databases.push(database)
              return database
            } catch (error) {
              database.close()
              throw error
            }
          },
          release(owned) {
            assert.equal(owned.prepare('SELECT epoch FROM generation').get().epoch, epoch)
            owned.close()
            released.push(epoch)
          },
        })
        startup.provide(Store, {
          epoch: () => database.prepare('SELECT epoch FROM generation').get().epoch,
        })
      })
      ctx.provide(Routes)
      ctx.use(Routes).epoch((_payload, scope) => scope.use(Store).epoch())
      const { signal } = ctx
      ctx.acquire({
        acquire() {
          function notify() {
            if (!armed) return
            const replacement = ++notifications + 1
            if (notifications === limit) {
              armed = false
              stop.resolve()
              return
            }
            // The notification is unawaited by the retiring generation. Its own
            // management request is accepted only after the next generation serves.
            const followup = Promise.resolve().then(async () => {
              await runtime.settle()
              await observe(replacement)
              await runtime.restart(handle)
            })
            followups.push(followup)
            void followup.catch(stop.reject)
          }
          signal.addEventListener('abort', notify, { once: true })
          return notify
        },
        release(notify) {
          signal.removeEventListener('abort', notify)
        },
      })
    },
  )
  const runtime = createLifecycleRuntime({
    roots: [Source, Watcher, Owner].map((component) => ({ component, realm })),
    traceChronological: true,
  })
  const host = runtime.bind(Routes, { realm })
  async function observe(epoch) {
    assert.deepEqual(await host.epoch(undefined), { kind: 'value', value: epoch })
    published.push(epoch)
  }

  const source = runtime.install(Source, undefined, { realm })
  const watcher = runtime.install(Watcher, undefined, { realm })
  await runtime.drainRetired()
  handle = runtime.install(Owner, undefined, { realm })
  const instance = runtime
    .inspect()
    .instances.find(({ component }) => component === 'notification feedback').instance
  try {
    await runtime.drainRetired()
    await observe(1)
    const outsideRestart = runtime.restart(handle)
    await stop.promise
    await Promise.all([outsideRestart, ...followups])
    await runtime.drainRetired()
    await observe(limit + 1)
    assert.equal(launched, limit + 1)
    assert.deepEqual(released, published.slice(0, -1))
  } finally {
    armed = false
    await runtime.dispose(handle)
    await runtime.drainRetired()
    await runtime.dispose(watcher)
    await runtime.dispose(source)
  }

  const chronologicalTrace = runtime.takeChronologicalTrace()
  const lifecycle = chronologicalTrace.flatMap(({ kind, event }) =>
    kind === 'lifecycle' ? [event] : [],
  )
  const requests = lifecycle.filter((event) => event.kind === 'request' && event.instance === instance)
  const generations = lifecycle
    .filter((event) => event.kind === 'begin' && event.instance === instance)
    .map(({ generation }) => generation)
  const cuts = chronologicalTrace.filter(
    (event) =>
      event.kind === 'visibility-cut' &&
      event.generations.some((generation) => generations.includes(generation)),
  )
  const acceptedRestarts = requests.filter(({ action }) => action === 'restart').length
  const closed = cuts.filter(({ action }) => action === 'close').length
  const managed = chronologicalTrace.flatMap(({ kind, event }) => (kind === 'reactive' ? [event] : []))
  const enrolled = managed.filter(({ kind }) => kind === 'watch')
  const reactiveRevisions = managed.filter(({ kind }) => kind === 'revision').length
  const reactiveAttempts = managed.filter(({ kind }) => kind === 'attempt').length
  const expected = Array.from({ length: limit + 1 }, (_, index) => index + 1)
  assert.equal(followups.length, limit - 1)
  assert.equal(acceptedRestarts, limit)
  assert.equal(requests.length, limit + 1)
  assert.equal(requests.at(-1).action, 'dispose')
  assert.equal(lifecycle.filter(({ kind }) => kind === 'realm-admit').length, 1)
  assert.equal(
    lifecycle.filter((event) => event.kind === 'root' && event.instance === instance).length,
    1,
  )
  assert.equal(generations.length, limit + 1)
  assert.equal(cuts.filter(({ action }) => action === 'publish').length, limit + 1)
  assert.equal(closed, limit + 1)
  assert.deepEqual(published, expected)
  assert.deepEqual(released, expected)
  for (const database of databases) assert.throws(() => database.prepare('SELECT 1'))
  assert.equal(enrolled.length, 1)
  assert.ok(managed.every(({ watch }) => watch === enrolled[0].watch))
  assert.equal(reactiveRevisions, 2 * expected.length)
  assert.equal(reactiveAttempts, reactiveRevisions + 1)
  assert.deepEqual(
    watched,
    [null, ...expected.flatMap((epoch) => [epoch, null])].map((value, revision) => ({
      revision,
      value,
    })),
  )
  assert.deepEqual(runtime.inspect(), { instances: [], cleanupFailures: [] })
  return {
    limit,
    outsideRestarts: 1,
    acceptedRestarts,
    published,
    closed,
    released,
    reactiveRevisions,
    reactiveAttempts,
    chronologicalTrace,
  }
}

export async function runReactiveProgressEvidence(api) {
  const { createLifecycleRuntime, defineComponent, defineRealm, defineService } = api
  const realm = defineRealm('rejected feedback cycle')
  const Left = defineService('cycle left', {})
  const Right = defineService('cycle right', {})
  const A = defineComponent({ name: 'optional left', optional: [Right], exports: [Left] }, (ctx) =>
    ctx.provide(Left),
  )
  const B = defineComponent({ name: 'required right', requires: [Left], exports: [Right] }, (ctx) =>
    ctx.provide(Right),
  )
  assert.throws(
    () => createLifecycleRuntime({ roots: [A, B].map((component) => ({ component, realm })) }),
    /Realm lifecycle dependency cycle prevents ranking/,
  )
  const runs = [await runFeedback(api, 3), await runFeedback(api, 9)]
  assert.ok(runs[1].chronologicalTrace.length > runs[0].chronologicalTrace.length)
  return { runs, optionalCycleRejected: true }
}
