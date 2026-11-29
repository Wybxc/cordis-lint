import assert from 'node:assert/strict'
import { readFile } from 'node:fs/promises'
import { setImmediate as tick } from 'node:timers/promises'
import { withFileLock } from '@deepseek-ai/dsh-atomic-write'
import { managedBridge, namespace, routes } from './managed-routes.ts'
import { createHost, publishedBridge } from './published-host.mjs'

// Cordis 4.1.0 inlines its FiberState const enum in the JavaScript release.
const activeFiber = 2
const work = process.env.DSH_HOME
assert.ok(work && process.env.RESEARCH_CACHE_DIR, 'Start the test with the fixture launcher.')

async function post(host, route, payload, status = 200) {
  const response = await host.request(route, { body: JSON.stringify(payload ?? {}) })
  assert.equal(response.status, status)
  const reply = await response.json()
  if (!reply.ok) return reply
  if (route === 'mutate') return { ...reply, value: canonicalDescriptor(reply.value) }
  return {
    ...reply,
    value: { ...reply.value, namespaces: reply.value.namespaces.map(canonicalDescriptor) },
  }
}

// Schemastery assigns fresh process-local node IDs to otherwise identical
// schema graphs. Compare their fields and references after renumbering.
function canonicalDescriptor({ schema, ...descriptor }) {
  const ids = new Map(Object.keys(schema.refs).map((id, index) => [Number(id), index]))
  const ref = (id) => {
    assert.ok(ids.has(id), 'Expected a known Schemastery schema ID')
    return ids.get(id)
  }
  const refs = Object.values(schema.refs).map(({ sKey, inner, list, dict, ...node }) => ({
    ...node,
    ...(sKey !== undefined && { sKey: ref(sKey) }),
    ...(inner !== undefined && { inner: ref(inner) }),
    ...(list && { list: list.map(ref) }),
    ...(dict && { dict: Object.fromEntries(Object.entries(dict).map(([key, id]) => [key, ref(id)])) }),
  }))
  return { ...descriptor, schema: { uid: ref(schema.uid), refs } }
}

async function describe(host) {
  const declaration = await post(host, 'describe')
  assert.equal(declaration.ok, true)
  assert.equal(declaration.value.namespaces.length, 1)
  assert.equal(declaration.value.namespaces[0].ns, namespace)
  return declaration
}

const descriptor = (reply) => reply.value.namespaces[0]

function change(revision, language, name = namespace) {
  return {
    ns: name,
    expectedRevision: revision,
    ops: [{ op: 'set', path: ['promptLanguage'], value: language }],
  }
}

async function wireParity(host) {
  const unauthorized = await host.request('mutate', { signedIn: false })
  assert.equal(unauthorized.status, 401)
  const wrongMethod = await host.request('describe', { method: 'GET' })
  assert.equal(wrongMethod.status, 405)
  const invalid = await host.request('mutate', { body: '{' })
  assert.equal(invalid.status, 400)

  const initial = await describe(host)
  const { revision, value } = descriptor(initial)
  assert.equal(value.promptLanguage, 'en')
  const hidden = await post(host, 'mutate', change(revision, 'zh', 'web'))
  assert.equal(hidden.code, 'settings-not-exposed')
  const edit = change(revision, 'zh')
  const success = await post(host, 'mutate', edit)
  assert.equal(success.ok, true, JSON.stringify(success))
  assert.equal(success.value.value.promptLanguage, 'zh')
  assert.ok(success.value.revision > revision)
  const stale = await post(host, 'mutate', edit)
  assert.equal(stale.code, 'settings-conflict')
  const fresh = await describe(host)
  assert.deepEqual(descriptor(fresh), success.value)
  assert.match(await readFile(host.patch, 'utf8'), /promptLanguage: zh/)
  return {
    initial,
    success,
    fresh,
    hidden,
    stale,
    unauthorized: await unauthorized.json(),
    wrongMethod: await wrongMethod.json(),
    invalid: await invalid.json(),
  }
}

async function nativeCase() {
  const host = await createHost(work, 'native')
  try {
    const reference = await wireParity(host)
    const plugin = host.entry(namespace)
    await plugin.update({ disabled: true })
    const release = host.root.webServer.register({
      kind: 'exact',
      path: routes.mutate,
      handler(_request, response) {
        response.writeHead(418).end('competing handler')
      },
    })
    try {
      await plugin.update({ disabled: null })
      await host.root.loader.await()
      assert.equal(plugin.fiber.state, activeFiber)
      const response = await host.request('mutate')
      assert.equal(response.status, 418)
      assert.equal(await response.text(), 'competing handler')
      await describe(host)
    } finally {
      release()
    }

    // Explicit reload gives the native editor a functioning registration again.
    await plugin.update({ disabled: true })
    await plugin.update({ disabled: null })
    await host.root.loader.await()
    await describe(host)
    const prompt = host.entry('system-prompt')
    await prompt.update({ disabled: true })
    await prompt.update({ disabled: null })
    await host.root.loader.await()
    assert.equal(plugin.fiber.state, activeFiber)
    const missing = await host.request('describe')
    assert.equal(missing.status, 404)
    return reference
  } finally {
    await host.close()
  }
}

async function managedCase(reference) {
  const { makeRoutes, authRejection, source } = await publishedBridge(work)
  const host = await createHost(work, 'managed', source)
  let mutationEntered
  const managed = await managedBridge(
    {
      settings: host.root.settings,
      connection: host.root.connection,
      onMutation: () => mutationEntered?.resolve(),
    },
    makeRoutes,
  )
  let unmount
  let withdraw
  let competingCalls = 0
  const onCompetingCall = () => {
    competingCalls += 1
  }
  try {
    const listener = host.root.webServer
    await host.root.plugin((ctx) => {
      for (const path of Object.values(routes)) {
        ctx.effect(() =>
          listener.register({
            kind: 'exact',
            path,
            handler(request, response) {
              const status = authRejection(request, host.root.connection)
              if (status === undefined) return managed.dispatch(path, request, response)
              const error =
                status === 401 || status === 403
                  ? 'host authentication required'
                  : 'bridge admission unavailable'
              response
                .writeHead(status, {
                  'content-type': 'application/json; charset=utf-8',
                  'referrer-policy': 'no-referrer',
                })
                .end(JSON.stringify({ error }))
            },
          }),
        )
      }
    })
    unmount = await managed.mount()
    const reply = await wireParity(host)
    assert.deepEqual(reply, reference)
    const before = await describe(host)
    const restore = change(descriptor(before).revision, 'en')

    withdraw = await managed.compete(onCompetingCall)
    assert.equal((await host.request('mutate', { body: JSON.stringify(restore) })).status, 409)
    assert.equal((await host.request('mutate', { signedIn: false })).status, 401)
    await unmount()
    unmount = await managed.mount()
    assert.equal((await host.request('mutate', { body: JSON.stringify(restore) })).status, 409)
    assert.deepEqual(await describe(host), before)
    assert.equal(competingCalls, 0)
    await withdraw()
    withdraw = undefined

    const old = managed.inspect().instances.find(({ component }) => component === 'profile ports')
    assert.ok(old)
    mutationEntered = Promise.withResolvers()
    const fileLocked = Promise.withResolvers()
    const releaseLock = Promise.withResolvers()
    const lock = withFileLock(host.manifest, async () => {
      fileLocked.resolve()
      await releaseLock.promise
    })
    let mutation
    let restarted
    try {
      await Promise.race([
        fileLocked.promise,
        lock.then(() => {
          throw new Error('Expected file lock')
        }),
      ])
      mutation = post(host, 'mutate', restore)
      await Promise.race([
        mutationEntered.promise,
        mutation.then(() => {
          throw new Error('Expected the actual profile mutation to start')
        }),
      ])
      restarted = managed.restart()
      await tick()
      assert.equal(
        managed.inspect().instances.find(({ generation }) => generation === old.generation)?.phase,
        'draining',
      )
      assert.equal((await host.request('describe')).status, 404)
    } finally {
      releaseLock.resolve()
      await lock
      await Promise.allSettled([mutation, restarted])
    }
    const committed = await mutation
    assert.equal(committed.ok, true, JSON.stringify(committed))
    assert.equal(committed.value.value.promptLanguage, 'en')
    await restarted
    const fresh = managed.inspect().instances.find(({ component }) => component === 'profile ports')
    assert.ok(fresh)
    assert.equal(fresh.phase, 'active')
    assert.notEqual(fresh.generation, old.generation)
    assert.deepEqual(descriptor(await describe(host)), committed.value)
    const patch = await readFile(host.patch, 'utf8')
    assert.doesNotMatch(patch, /promptLanguage: zh/)
    await unmount()
    unmount = undefined
    assert.equal((await host.request('describe')).status, 404)
    assert.equal((await host.request('mutate')).status, 404)
  } finally {
    await withdraw?.()
    await unmount?.()
    try {
      await managed.close()
      assert.deepEqual(managed.inspect(), { instances: [], cleanupFailures: [] })
    } finally {
      await host.close()
    }
  }
}

const reference = await nativeCase()
await managedCase(reference)
console.log('DSH settings parity, route conflict and held-write restart comparison passed')
