import assert from 'node:assert/strict'
import { once } from 'node:events'
import { test } from 'node:test'
import { createScopedRuntime, defineScopedPlan, PlanRejected } from 'cordis-safe'
import { createRouteServer } from '../../examples/http-server/http-host.mjs'

const remote = 'dshRemote'
const endpoint = '/api/remote'
const clientRoute = '/api/remote-client'
const missing = { status: 404, body: { error: 'route-unavailable' } }
const contested = { status: 409, body: { error: 'route-conflict' } }
const connected = { status: 200, body: { state: 'connected' } }
const serving = (provider) => ({ status: 200, body: { provider } })

function bindingOf(runtime, owner, name) {
  const binding = runtime.inspect().bindings.find((item) => item.owner === owner && item.name === name)
  assert.ok(binding, `Expected ${name} binding owned by ${owner}.`)
  return binding
}

function tokenAt(binding, slot) {
  const entries = binding.entries.filter((entry) => entry.slot === slot)
  assert.equal(entries.length, 1)
  return entries[0].token
}

function undoIndex(transitions, fiber, token) {
  const index = transitions.findIndex(
    ({ label, event }) =>
      label.fiber === fiber &&
      event.kind === 'undo' &&
      event.action.kind === 'put' &&
      event.action.token === token,
  )
  assert.notEqual(index, -1, `Expected ${fiber} to undo token ${token}.`)
  return index
}

async function http(context, runtime) {
  const server = createRouteServer((path) => runtime.read(remote, path))
  const listening = once(server, 'listening')
  server.listen(0, '127.0.0.1')
  await listening
  context.after(async () => {
    const closed = once(server, 'close')
    server.close()
    await closed
  })
  const { port } = server.address()
  return async (path) => {
    const response = await fetch(`http://127.0.0.1:${port}${path}`)
    return { status: response.status, body: await response.json() }
  }
}

function exportProvider(provider, priority) {
  return {
    requires: [],
    private: [],
    exports: { [remote]: priority },
    program: [{ op: 'provide', key: remote, initial: { [endpoint]: { provider } } }],
  }
}

test('scoped providers make an equal-priority P1 conflict explicit and rebind the existing client after handover', async (context) => {
  const runtime = createScopedRuntime(
    defineScopedPlan({
      roots: ['primary', 'fallback', 'override', 'client'],
      components: {
        primary: exportProvider('primary', 5),
        fallback: exportProvider('fallback', 5),
        override: exportProvider('override', 10),
        client: {
          requires: [{ kind: 'global', key: remote }],
          private: [],
          exports: {},
          program: [{ op: 'put', key: remote, slot: clientRoute, value: { state: 'connected' } }],
        },
      },
    }),
  )
  const get = await http(context, runtime)
  const selected = (fiber, priority) => {
    const result = runtime.selectExport(remote)
    assert.equal(result.kind, 'selected')
    assert.equal(result.fiber, fiber)
    assert.equal(result.priority, priority)
  }
  const clientState = (id) => runtime.inspect().fibers.find((fiber) => fiber.id === id)
  const primary = runtime.install('primary')
  const client = runtime.install('client')
  runtime.settle()
  selected(primary, 5)
  assert.deepEqual(await get(endpoint), serving('primary'))
  assert.deepEqual(await get(clientRoute), connected)
  const primaryBinding = bindingOf(runtime, primary, remote)
  const oldToken = tokenAt(primaryBinding, clientRoute)
  assert.equal(clientState(client)?.view[0]?.provision, primaryBinding.provision)

  const fallback = runtime.install('fallback')
  const tieTransitions = runtime.settle()
  const tie = runtime.selectExport(remote)
  assert.equal(tie.kind, 'conflict')
  assert.equal(tie.priority, 5)
  assert.deepEqual(new Set(tie.fibers), new Set([primary, fallback]))
  assert.equal(clientState(primary)?.status, 'active')
  assert.equal(clientState(fallback)?.status, 'active')
  assert.equal(
    runtime.snapshot().services.some(({ key }) => key === remote),
    false,
  )
  assert.deepEqual(await get(endpoint), contested)
  assert.deepEqual(await get(clientRoute), contested)
  assert.equal(clientState(client)?.status, 'inactive')
  undoIndex(tieTransitions, client, oldToken)
  assert.equal(
    bindingOf(runtime, primary, remote).entries.some(({ token }) => token === oldToken),
    false,
  )

  runtime.dispose(primary)
  runtime.settle()
  selected(fallback, 5)
  assert.deepEqual(await get(endpoint), serving('fallback'))
  assert.deepEqual(await get(clientRoute), connected)
  const lower = bindingOf(runtime, fallback, remote)
  const lowerToken = tokenAt(lower, clientRoute)
  assert.equal(clientState(client)?.view[0]?.provision, lower.provision)

  const override = runtime.install('override')
  const upgraded = runtime.settle()
  undoIndex(upgraded, client, lowerToken)
  assert.equal(
    bindingOf(runtime, fallback, remote).entries.some(({ token }) => token === lowerToken),
    false,
  )
  selected(override, 10)
  assert.deepEqual(await get(endpoint), serving('override'))
  assert.deepEqual(await get(clientRoute), connected)
  const higher = bindingOf(runtime, override, remote)
  const higherToken = tokenAt(higher, clientRoute)
  assert.equal(clientState(client)?.view[0]?.provision, higher.provision)

  runtime.dispose(override)
  const downgraded = runtime.settle()
  undoIndex(downgraded, client, higherToken)
  selected(fallback, 5)
  assert.deepEqual(await get(endpoint), serving('fallback'))
  assert.deepEqual(await get(clientRoute), connected)
  assert.equal(clientState(client)?.view[0]?.provision, lower.provision)
  assert.notEqual(tokenAt(bindingOf(runtime, fallback, remote), clientRoute), lowerToken)

  runtime.dispose(client)
  runtime.settle()
  assert.deepEqual(await get(clientRoute), missing)
  assert.deepEqual(await get(endpoint), serving('fallback'))
})

const cache = 'cache'

function cacheRoot(name, child) {
  return {
    requires: [],
    private: [cache],
    exports: {},
    program: [
      { op: 'provide', key: cache, initial: { owner: name } },
      { op: 'put', key: cache, slot: 'before', value: name },
      { op: 'spawn', component: child },
      { op: 'put', key: cache, slot: 'after', value: name },
    ],
  }
}

function cacheChild(name) {
  return {
    requires: [{ kind: 'local', key: cache }],
    private: [],
    exports: {},
    program: [{ op: 'put', key: cache, slot: 'child', value: name }],
  }
}

test('local children select their own parent provision and teardown preserves the unrelated private scope', () => {
  const runtime = createScopedRuntime(
    defineScopedPlan({
      roots: ['left', 'right'],
      components: {
        left: cacheRoot('left', 'left-child'),
        'left-child': cacheChild('left'),
        right: cacheRoot('right', 'right-child'),
        'right-child': cacheChild('right'),
      },
    }),
  )
  const left = runtime.install('left')
  const right = runtime.install('right')
  runtime.settle()
  const leftCache = bindingOf(runtime, left, cache)
  const rightCache = bindingOf(runtime, right, cache)
  const fibers = runtime.inspect().fibers
  const leftChild = fibers.find((fiber) => fiber.parent === left)
  const rightChild = fibers.find((fiber) => fiber.parent === right)
  assert.ok(leftChild && rightChild)
  assert.notEqual(leftCache.key, rightCache.key)
  assert.notDeepEqual(leftCache.scope, rightCache.scope)
  assert.deepEqual(leftChild.view, [{ key: leftCache.key, provision: leftCache.provision }])
  assert.deepEqual(rightChild.view, [{ key: rightCache.key, provision: rightCache.provision }])
  assert.deepEqual(
    leftCache.entries.filter(({ slot }) => slot === 'child').map(({ value }) => value),
    ['left'],
  )
  assert.deepEqual(
    rightCache.entries.filter(({ slot }) => slot === 'child').map(({ value }) => value),
    ['right'],
  )
  assert.deepEqual(runtime.selectExport(cache), { kind: 'absent' })
  assert.deepEqual(runtime.read(cache, 'child'), { kind: 'absent' })

  runtime.dispose(left)
  const drained = runtime.settle()
  const childUndo = undoIndex(drained, leftChild.id, tokenAt(leftCache, 'child'))
  const afterUndo = undoIndex(drained, left, tokenAt(leftCache, 'after'))
  const beforeUndo = undoIndex(drained, left, tokenAt(leftCache, 'before'))
  const removeChild = drained.findIndex(
    ({ label }) => label.fiber === leftChild.id && label.kind === 'remove',
  )
  const withdraw = drained.findIndex(
    ({ label, event }) =>
      label.fiber === left &&
      event.kind === 'undo' &&
      event.action.kind === 'provide' &&
      event.action.provision === leftCache.provision,
  )
  // The dependent releases its local view before provider teardown can start.
  assert.ok(childUndo < afterUndo)
  assert.ok(afterUndo < removeChild && removeChild < beforeUndo && beforeUndo < withdraw)
  assert.equal(
    runtime.inspect().bindings.some(({ owner }) => owner === left),
    false,
  )
  assert.deepEqual(bindingOf(runtime, right, cache), rightCache)
  assert.equal(runtime.inspect().fibers.find(({ id }) => id === rightChild.id)?.status, 'active')
})

test('concurrent firings of the same handler own independent private providers and descendants', () => {
  const runtime = createScopedRuntime(
    defineScopedPlan({
      roots: ['widget'],
      components: {
        widget: {
          requires: [],
          private: [],
          exports: {},
          program: [],
          reactions: { open: 'worker' },
        },
        worker: cacheRoot('worker', 'descendant'),
        descendant: cacheChild('descendant'),
      },
    }),
  )
  const widget = runtime.install('widget')
  runtime.settle()
  const first = runtime.react(widget, 'open')
  const independent = runtime.react(widget, 'open')
  runtime.settle()

  const firstBinding = bindingOf(runtime, first, cache)
  const independentBinding = bindingOf(runtime, independent, cache)
  const fibers = runtime.inspect().fibers
  const firstWorker = fibers.find(({ id }) => id === first)
  const independentWorker = fibers.find(({ id }) => id === independent)
  const firstDescendant = fibers.find(({ parent }) => parent === first)
  const independentDescendant = fibers.find(({ parent }) => parent === independent)
  assert.ok(firstWorker && independentWorker && firstDescendant && independentDescendant)
  const [kind, handler] = firstWorker.scope[0]
  assert.equal(kind, 'reaction')
  assert.deepEqual(firstWorker.scope[0], ['reaction', handler, first])
  assert.deepEqual(independentWorker.scope[0], ['reaction', handler, independent])
  assert.notEqual(firstBinding.key, independentBinding.key)
  assert.deepEqual(firstDescendant.scope.slice(1), firstWorker.scope)
  assert.deepEqual(independentDescendant.scope.slice(1), independentWorker.scope)
  assert.deepEqual(firstDescendant.view, [{ key: firstBinding.key, provision: firstBinding.provision }])
  assert.deepEqual(independentDescendant.view, [
    { key: independentBinding.key, provision: independentBinding.provision },
  ])
  const firstContribution = tokenAt(firstBinding, 'child')
  const independentContribution = tokenAt(independentBinding, 'child')
  assert.notEqual(firstContribution, independentContribution)

  runtime.dispose(first)
  const drained = runtime.settle()
  undoIndex(drained, firstDescendant.id, firstContribution)
  assert.ok(
    drained.every(
      ({ label }) => label.fiber !== independent && label.fiber !== independentDescendant.id,
    ),
  )
  const remaining = runtime.inspect()
  assert.ok(remaining.fibers.every(({ id }) => id !== first && id !== firstDescendant.id))
  assert.ok(remaining.bindings.every(({ owner }) => owner !== first))
  assert.deepEqual(bindingOf(runtime, independent, cache), independentBinding)
  assert.equal(remaining.fibers.find(({ id }) => id === independentDescendant.id)?.status, 'active')
  assert.equal(remaining.fibers.find(({ id }) => id === widget)?.status, 'active')

  runtime.dispose(widget)
  const teardown = runtime.settle()
  undoIndex(teardown, independentDescendant.id, independentContribution)
  assert.deepEqual(runtime.inspect().bindings, [])
})

const policy = 'remotePolicy'
const startupRoute = '/api/inherited-startup'
const reactionRoute = '/api/inherited-reaction'

function inheritedApplicationPlan() {
  const global = (key) => ({ kind: 'global', key })
  const fallback = exportProvider('fallback', 1)
  const worker = (slot) => ({
    requires: [global(remote)],
    private: [],
    exports: {},
    program: [{ op: 'put', key: remote, slot, value: { state: 'connected' } }],
  })
  return {
    roots: ['fallback', 'override', 'application'],
    components: {
      fallback: {
        ...fallback,
        exports: { ...fallback.exports, [policy]: 1 },
        program: [...fallback.program, { op: 'provide', key: policy, initial: { mode: 'open' } }],
      },
      override: exportProvider('override', 2),
      application: {
        requires: [global(remote), global(policy)],
        private: [],
        exports: {},
        program: [
          { op: 'spawn', component: 'startup' },
          { op: 'spawn', component: 'startup' },
        ],
        reactions: { opened: 'handler' },
      },
      startup: worker(startupRoute),
      handler: worker(reactionRoute),
    },
  }
}

test('startup and reaction children inherit the parent selection through an HTTP provider handover', async (context) => {
  const runtime = createScopedRuntime(defineScopedPlan(inheritedApplicationPlan()))
  const get = await http(context, runtime)
  const fiber = (id) => runtime.inspect().fibers.find((entry) => entry.id === id)
  const startupChildren = (parent) =>
    runtime.inspect().fibers.filter((entry) => entry.parent === parent && entry.component === 'startup')
  const view = ({ key, provision }) => ({ key, provision })
  const advanceToActive = (id) => {
    while (fiber(id)?.status !== 'active') {
      const label = runtime.enabled().find((item) => item.fiber === id)
      assert.ok(label, `Expected an enabled step for fiber ${id}.`)
      assert.ok(runtime.advance(label))
    }
  }

  const fallback = runtime.install('fallback')
  advanceToActive(fallback)
  const application = runtime.install('application')
  advanceToActive(application)
  assert.deepEqual(fiber(application).view, [
    view(bindingOf(runtime, fallback, remote)),
    view(bindingOf(runtime, fallback, policy)),
  ])
  const [earlyStartup, pendingStartup] = startupChildren(application)
  advanceToActive(earlyStartup.id)
  const earlyReaction = runtime.react(application, 'opened')
  advanceToActive(earlyReaction)
  const pendingReaction = runtime.react(application, 'opened')
  const former = bindingOf(runtime, fallback, remote)
  assert.deepEqual(fiber(earlyStartup.id).view, [view(former)])
  assert.deepEqual(fiber(earlyReaction).view, [view(former)])
  assert.deepEqual(await get(endpoint), serving('fallback'))
  assert.deepEqual(await get(startupRoute), connected)
  assert.deepEqual(await get(reactionRoute), connected)

  const override = runtime.install('override')
  advanceToActive(override)
  assert.equal(fiber(application).status, 'active')
  assert.deepEqual(fiber(application).view[0], view(former))
  const staleReaction = runtime.react(application, 'opened')
  for (const id of [pendingStartup.id, pendingReaction, staleReaction]) {
    assert.equal(fiber(id)?.status, 'inactive')
    assert.equal(runtime.advance({ kind: 'begin', fiber: id }), undefined)
  }
  assert.deepEqual(await get(endpoint), serving('override'))
  assert.deepEqual(await get(startupRoute), missing)
  assert.deepEqual(await get(reactionRoute), missing)

  const handover = runtime.settle()
  const oldTokens = [tokenAt(former, startupRoute), tokenAt(former, reactionRoute)]
  const startupUndo = undoIndex(handover, earlyStartup.id, oldTokens[0])
  const reactionUndo = undoIndex(handover, earlyReaction, oldTokens[1])
  const rebegin = handover.findIndex(
    ({ label }) => label.fiber === application && label.kind === 'begin',
  )
  assert.ok(startupUndo < rebegin && reactionUndo < rebegin)
  for (const id of [
    earlyStartup.id,
    pendingStartup.id,
    earlyReaction,
    pendingReaction,
    staleReaction,
  ]) {
    assert.equal(fiber(id), undefined)
  }
  const inherited = bindingOf(runtime, override, remote)
  assert.deepEqual(fiber(application).view, [
    view(inherited),
    view(bindingOf(runtime, fallback, policy)),
  ])
  const reloaded = startupChildren(application)
  assert.deepEqual(
    reloaded.map(({ scope }) => scope),
    [earlyStartup.scope, pendingStartup.scope],
  )
  for (const child of reloaded) assert.deepEqual(child.view, [view(inherited)])
  assert.equal(inherited.entries.filter(({ slot }) => slot === startupRoute).length, 2)
  assert.ok(
    bindingOf(runtime, fallback, remote).entries.every(({ token }) => !oldTokens.includes(token)),
  )
  assert.deepEqual(await get(startupRoute), connected)
  assert.deepEqual(await get(reactionRoute), missing)

  const replacementReaction = runtime.react(application, 'opened')
  advanceToActive(replacementReaction)
  assert.deepEqual(fiber(replacementReaction).view, [view(inherited)])
  assert.deepEqual(await get(reactionRoute), connected)
  assert.deepEqual(runtime.enabled(), [])
})

test('scoped application admission rejects child global needs missing from the parent selection', () => {
  const declaration = inheritedApplicationPlan()
  declaration.components.application.requires = [{ kind: 'global', key: policy }]

  assert.throws(
    () => defineScopedPlan(declaration),
    (error) => {
      assert.ok(error instanceof PlanRejected)
      assert.deepEqual(
        error.diagnostics
          .filter(({ code }) => code === 'scoped-global-inheritance')
          .map(({ path }) => path),
        [
          ['components', 'application', 'program', 0, 'component'],
          ['components', 'application', 'program', 1, 'component'],
          ['components', 'application', 'reactions', 'opened'],
        ],
      )
      return true
    },
  )
})
