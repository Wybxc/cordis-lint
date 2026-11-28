import assert from 'node:assert/strict'
import { once } from 'node:events'
import { mkdtempSync, readFileSync, rmSync, writeFileSync } from 'node:fs'
import { tmpdir } from 'node:os'
import { join } from 'node:path'
import { test } from 'node:test'
import { spawnSync } from 'node:child_process'
import { fileURLToPath } from 'node:url'
import { createQueuedRuntime, createRuntime, definePlan, TransitionRejected } from 'cordis-safe'
import { createRouteServer } from '../../examples/http-server/http-host.mjs'

const routePlanFile = new URL('../../examples/http-server/routes.json', import.meta.url)
const readPlanInput = () => JSON.parse(readFileSync(routePlanFile, 'utf8'))
const routePlan = definePlan(readPlanInput())
const routesKey = 'web.routes'
const availablePanel = { status: 200, body: { owner: 'marketplace' } }
const contestedPanel = { status: 409, body: { error: 'route-conflict' } }
const missingRoute = { status: 404, body: { error: 'route-unavailable' } }

async function withHttp(runtime, check) {
  const server = createRouteServer((path) => runtime.read(routesKey, path))
  const listening = once(server, 'listening')
  server.listen(0, '127.0.0.1')
  await listening
  const { port } = server.address()
  const get = async (path) => {
    const response = await fetch(`http://127.0.0.1:${port}${path}`)
    return { status: response.status, body: await response.json() }
  }
  try {
    await check(get)
  } finally {
    const closed = once(server, 'close')
    server.close()
    await closed
  }
}

function launch(runtime, components) {
  const ids = new Map(components.map((component) => [component, runtime.install(component)]))
  runtime.settle()
  return ids
}

test('public HTTP routes reach the same resolution in opposite installation orders', async () => {
  const observations = []
  for (const order of [
    ['web', 'marketplace', 'support'],
    ['support', 'marketplace', 'web'],
  ]) {
    const runtime = createRuntime(routePlan)
    launch(runtime, order)
    await withHttp(runtime, async (get) => {
      observations.push(
        await Promise.all([
          get('/health'),
          get('/api/panel'),
          get('/api/help'),
          get('/api/marketplace/events'),
          get('/api/marketplace/settings'),
        ]),
      )
    })
  }
  assert.deepEqual(observations[0], observations[1])
  assert.deepEqual(observations[0], [
    { status: 200, body: { status: 'ready' } },
    contestedPanel,
    { status: 200, body: { owner: 'support' } },
    { status: 200, body: { events: [] } },
    { status: 200, body: { enabled: true } },
  ])
})

test('an explicit priority can route a collision, and retiring it restores the conflict', async () => {
  const input = readPlanInput()
  input.components.maintenance = {
    requires: [routesKey],
    provides: [],
    program: [
      { op: 'put', key: routesKey, slot: '/api/panel', value: { status: 'maintenance' }, priority: 10 },
    ],
  }
  const runtime = createRuntime(definePlan(input))
  launch(runtime, ['web', 'marketplace', 'support'])
  await withHttp(runtime, async (get) => {
    assert.deepEqual(await get('/api/panel'), contestedPanel)
    const maintenance = runtime.install('maintenance')
    runtime.settle()
    assert.deepEqual(await get('/api/panel'), { status: 200, body: { status: 'maintenance' } })
    runtime.dispose(maintenance)
    runtime.settle()
    assert.deepEqual(await get('/api/panel'), contestedPanel)
  })
})

test('provider restart restores dependent routes, and disabling one contender resolves its conflict', async () => {
  const runtime = createRuntime(routePlan)
  const ids = launch(runtime, ['web', 'marketplace', 'support'])
  await withHttp(runtime, async (get) => {
    assert.deepEqual(await get('/api/panel'), contestedPanel)
    runtime.restart(ids.get('web'))
    runtime.settle()
    assert.deepEqual(await get('/api/panel'), contestedPanel)
    assert.deepEqual(await get('/api/marketplace/settings'), { status: 200, body: { enabled: true } })
    assert.deepEqual(await get('/api/marketplace/events'), { status: 200, body: { events: [] } })

    runtime.dispose(ids.get('support'))
    runtime.settle()
    assert.deepEqual(await get('/api/panel'), availablePanel)
    assert.deepEqual(await get('/api/help'), missingRoute)
    assert.deepEqual(await get('/health'), { status: 200, body: { status: 'ready' } })
  })
})

test('failed rollback and reaction disposal recover the same observed table as omission', async () => {
  const runtime = createRuntime(routePlan)
  const ids = launch(runtime, ['web', 'marketplace'])
  await withHttp(runtime, async (get) => {
    const paths = [
      '/api/import/preview',
      '/api/marketplace/sync',
      '/api/panel',
      '/api/marketplace/events',
    ]
    const observe = () => Promise.all(paths.map(get))
    const before = await observe()
    const failed = runtime.install('broken-import')
    runtime.settle()
    assert.ok(runtime.snapshot().fibers.find((fiber) => fiber.id === failed)?.failure)
    assert.deepEqual(await observe(), before)
    runtime.dispose(failed)
    runtime.settle()
    assert.deepEqual(await observe(), before)

    const first = runtime.react(ids.get('marketplace'), 'sync')
    const second = runtime.react(ids.get('marketplace'), 'sync')
    runtime.settle()
    const syncRoute = { status: 200, body: { status: 'running' } }
    assert.deepEqual(await get('/api/marketplace/sync'), syncRoute)
    runtime.dispose(first)
    runtime.settle()
    assert.deepEqual(await get('/api/marketplace/sync'), syncRoute)
    runtime.dispose(second)
    runtime.settle()
    assert.deepEqual(await observe(), before)
  })
})

test('provider replacement recomputes startup failure independently of the old schedule', async () => {
  const { web, support, 'broken-import': importer } = readPlanInput().components
  const plan = definePlan({
    components: {
      web,
      support,
      importer,
      'web-next': {
        requires: [],
        provides: [routesKey],
        program: [{ op: 'provide', key: routesKey, initial: { '/health': { status: 'upgraded' } } }],
      },
    },
  })
  const settled = []
  for (const loadWithOldProvider of [true, false]) {
    const runtime = createRuntime(plan, { profile: 'confluent-failures' })
    const oldWeb = launch(runtime, ['web', 'support']).get('web')
    const oldProvision = runtime
      .inspect()
      .bindings.find((binding) => binding.key === routesKey)?.provision
    assert.notEqual(oldProvision, undefined)
    const importing = runtime.install('importer')
    const importerState = () => runtime.inspect().fibers.find((fiber) => fiber.id === importing)
    const preview = '/api/import/preview'

    await withHttp(runtime, async (get) => {
      assert.deepEqual(await get(preview), missingRoute)
      if (loadWithOldProvider) {
        assert.ok(runtime.advance({ kind: 'begin', fiber: importing }))
        assert.ok(runtime.advance({ kind: 'step', fiber: importing }))
        assert.deepEqual(await get(preview), { status: 200, body: { status: 'stale' } })
        runtime.settle()
        assert.equal(importerState()?.failure, 'user')
        assert.deepEqual(importerState()?.failureView, [{ key: routesKey, provision: oldProvision }])
        assert.deepEqual(await get(preview), missingRoute)
      } else {
        assert.equal(importerState()?.status, 'inactive')
        assert.equal(importerState()?.failure, undefined)
        assert.ok(
          runtime.enabled().some((label) => label.kind === 'begin' && label.fiber === importing),
        )
      }

      runtime.dispose(oldWeb)
      assert.ok(runtime.advance({ kind: 'leave', fiber: oldWeb }))
      const retired = runtime.settle()
      assert.equal(
        runtime.snapshot().fibers.some((fiber) => fiber.id === oldWeb),
        false,
      )
      assert.equal(importerState()?.failure, undefined)
      assert.equal(
        retired.some((step) => step.label.kind === 'clear-failure' && step.label.fiber === importing),
        loadWithOldProvider,
      )
      assert.deepEqual(await get('/health'), missingRoute)

      const replacement = runtime.install('web-next')
      const retried = runtime.settle()
      assert.ok(retried.some((step) => step.label.kind === 'begin' && step.label.fiber === importing))
      const newProvision = runtime
        .inspect()
        .bindings.find((binding) => binding.owner === replacement)?.provision
      assert.notEqual(newProvision, undefined)
      assert.notEqual(newProvision, oldProvision)
      assert.equal(importerState()?.failure, 'user')
      assert.deepEqual(importerState()?.failureView, [{ key: routesKey, provision: newProvision }])
      assert.deepEqual(runtime.enabled(), [])
      settled.push({
        fibers: runtime
          .snapshot()
          .fibers.map(({ component, status, failure }) => [component, status, Boolean(failure)])
          .sort(),
        routes: await Promise.all(['/health', '/api/help', preview].map(get)),
      })
    })
  }
  assert.deepEqual(settled[0], settled[1])
  assert.deepEqual(settled[0], {
    fibers: [
      ['importer', 'inactive', true],
      ['support', 'active', false],
      ['web-next', 'active', false],
    ],
    routes: [
      { status: 200, body: { status: 'upgraded' } },
      { status: 200, body: { owner: 'support' } },
      missingRoute,
    ],
  })
})

test('a provider conflict is refused before activation or any contribution', () => {
  const runtime = createRuntime(routePlan)
  runtime.install('web')
  const before = runtime.snapshot()
  assert.throws(() => runtime.install('web'), TransitionRejected)
  assert.deepEqual(runtime.snapshot(), before)
  runtime.settle()
  assert.equal(runtime.read(routesKey, '/health').kind, 'value')
})

test('teardown finishes the child before undoing the parent contribution that predates spawn', () => {
  const runtime = createRuntime(routePlan)
  const root = launch(runtime, ['web', 'marketplace']).get('marketplace')
  const child = runtime.snapshot().fibers.find((fiber) => fiber.parent === root)
  assert.equal(child?.component, 'marketplace-events')

  runtime.dispose(root)
  let childRemoved = false
  const undoWhenChildIsAbsent = []
  for (let transition = runtime.advance(); transition; transition = runtime.advance()) {
    if (transition.label.fiber === child.id && transition.label.kind === 'remove') {
      childRemoved = true
      assert.deepEqual(runtime.read(routesKey, '/api/marketplace/events'), { kind: 'absent' })
      assert.equal(runtime.read(routesKey, '/api/panel').kind, 'value')
    }
    if (transition.label.fiber === root && transition.label.kind === 'undo') {
      undoWhenChildIsAbsent.push(childRemoved)
      if (!childRemoved) {
        assert.deepEqual(runtime.read(routesKey, '/api/marketplace/settings'), { kind: 'absent' })
        assert.equal(runtime.read(routesKey, '/api/marketplace/events').kind, 'value')
      }
    }
  }
  assert.deepEqual(undoWhenChildIsAbsent, [false, true, true])
  assert.deepEqual(runtime.read(routesKey, '/api/panel'), { kind: 'absent' })
})

test('the CLI and runtime agree on admission of the route plan and refusal of an undeclared access', () => {
  const cli = fileURLToPath(
    new URL('../../packages/eslint-plugin-cordis/bin/cordis-lint.mjs', import.meta.url),
  )
  const runCli = (path) =>
    spawnSync(process.execPath, [cli, 'check', path, '--strict', '--format', 'json'], {
      encoding: 'utf8',
    })
  const admitted = runCli(fileURLToPath(routePlanFile))
  assert.equal(admitted.status, 0, admitted.error?.message ?? `${admitted.stdout}\n${admitted.stderr}`)
  assert.equal(JSON.parse(admitted.stdout).verdict, 'admitted')

  const input = readPlanInput()
  input.components.marketplace.requires = []
  assert.throws(() => definePlan(input))
  const dir = mkdtempSync(join(tmpdir(), 'cordis-rocq-routes-'))
  try {
    const path = join(dir, 'undeclared-route.json')
    writeFileSync(path, JSON.stringify(input), 'utf8')
    const refused = runCli(path)
    assert.equal(refused.status, 1, refused.error?.message ?? `${refused.stdout}\n${refused.stderr}`)
    const report = JSON.parse(refused.stdout)
    assert.equal(report.verdict, 'refused')
    assert(
      report.diagnostics.some(
        (diagnostic) => diagnostic.code === 'CL1012' && diagnostic.category === 'refusal',
      ),
    )
  } finally {
    rmSync(dir, { recursive: true, force: true })
  }
})

test('a late optional provider switches route variants and cannot commit stale startup', async () => {
  const input = readPlanInput()
  const premiumKey = 'feature.premium'
  const searchPath = '/api/search'
  const searchRoute = (mode) => ({ op: 'put', key: routesKey, slot: searchPath, value: { mode } })
  input.components.premium = {
    requires: [],
    provides: [premiumKey],
    program: [{ op: 'provide', key: premiumKey }],
  }
  input.components.search = {
    requires: [routesKey],
    optional: [premiumKey],
    provides: [],
    program: [searchRoute('basic')],
    variants: [
      {
        when: [premiumKey],
        program: [searchRoute('premium'), { op: 'put', key: premiumKey, slot: 'search', value: true }],
      },
    ],
  }

  const runtime = createRuntime(definePlan(input))
  launch(runtime, ['web'])
  const search = runtime.install('search')
  assert.ok(runtime.advance({ kind: 'begin', fiber: search }))
  assert.ok(runtime.advance({ kind: 'step', fiber: search }))
  await withHttp(runtime, async (get) => {
    assert.deepEqual(await get(searchPath), { status: 200, body: { mode: 'basic' } })
    const premium = runtime.install('premium')
    assert.ok(runtime.advance({ kind: 'begin', fiber: premium }))
    assert.ok(runtime.advance({ kind: 'step', fiber: premium }))
    assert.ok(runtime.advance({ kind: 'step', fiber: premium }))
    assert.equal(runtime.advance({ kind: 'step', fiber: search }), undefined)
    assert.ok(runtime.advance({ kind: 'divert', fiber: search }))
    runtime.settle()
    assert.deepEqual(runtime.inspect().fibers.find((fiber) => fiber.id === search)?.optional, [
      premiumKey,
    ])
    assert.deepEqual(await get(searchPath), { status: 200, body: { mode: 'premium' } })
    assert.deepEqual(runtime.read(premiumKey, 'search'), { kind: 'value', value: true })

    runtime.dispose(premium)
    runtime.settle()
    assert.deepEqual(runtime.inspect().fibers.find((fiber) => fiber.id === search)?.optional, [])
    assert.deepEqual(await get(searchPath), { status: 200, body: { mode: 'basic' } })
  })
})

test('payload reactions expire when either their parent or their chosen agent ends', async () => {
  const input = readPlanInput()
  const agents = ['alpha', 'beta']
  for (const agent of agents) {
    const key = `agent.${agent}`
    input.components[agent] = {
      requires: [routesKey],
      provides: [key],
      program: [
        { op: 'provide', key },
        { op: 'put', key: routesKey, slot: `/api/agents/${agent}`, value: { agent } },
      ],
    }
    input.components[`restrict-${agent}`] = {
      requires: [routesKey, key],
      provides: [],
      program: [{ op: 'put', key: routesKey, slot: `/api/restrict/${agent}`, value: { agent } }],
    }
  }
  input.components.restrictor = {
    requires: [],
    provides: [],
    program: [],
    reactions: { attach: { cases: { alpha: 'restrict-alpha', beta: 'restrict-beta' } } },
  }
  const runtime = createRuntime(definePlan(input))
  const ids = launch(runtime, ['web', 'alpha', 'beta', 'restrictor'])
  const parent = ids.get('restrictor')
  const alpha = ids.get('alpha')
  const before = runtime.snapshot()
  assert.throws(() => runtime.react(parent, 'attach', 'gamma'), TransitionRejected)
  assert.deepEqual(runtime.snapshot(), before)
  const alphaRestriction = runtime.react(parent, 'attach', 'alpha')
  const betaRestriction = runtime.react(parent, 'attach', 'beta')
  runtime.settle()
  await withHttp(runtime, async (get) => {
    assert.deepEqual(await get('/api/restrict/alpha'), { status: 200, body: { agent: 'alpha' } })
    assert.deepEqual(await get('/api/restrict/beta'), { status: 200, body: { agent: 'beta' } })
    runtime.dispose(alpha)
    assert.ok(runtime.advance({ kind: 'leave', fiber: alpha }))
    assert.equal(runtime.advance({ kind: 'undo', fiber: alpha }), undefined)
    assert.deepEqual(await get('/api/agents/alpha'), { status: 200, body: { agent: 'alpha' } })
    runtime.settle()
    assert.deepEqual(await get('/api/agents/alpha'), missingRoute)
    assert.deepEqual(await get('/api/restrict/alpha'), missingRoute)
    assert.deepEqual(await get('/api/restrict/beta'), { status: 200, body: { agent: 'beta' } })
    assert.equal(
      runtime.snapshot().fibers.find((fiber) => fiber.id === alphaRestriction)?.status,
      'inactive',
    )

    runtime.dispose(parent)
    runtime.settle()
    assert.deepEqual(await get('/api/restrict/beta'), missingRoute)
    assert.deepEqual(await get('/api/agents/beta'), { status: 200, body: { agent: 'beta' } })
    assert.ok(
      runtime
        .snapshot()
        .fibers.every((fiber) => fiber.id !== alphaRestriction && fiber.id !== betaRestriction),
    )
  })
})

test('queued web replacement preserves the route extensions across provider generations', async () => {
  const input = readPlanInput()
  input.components['web-next'] = {
    requires: [],
    provides: [routesKey],
    program: [{ op: 'provide', key: routesKey, initial: { '/health': { status: 'upgraded' } } }],
  }
  const runtime = createQueuedRuntime(definePlan(input))
  runtime.enqueue('web')
  const { fiber: current } = runtime.admit()
  runtime.enqueue('marketplace')
  runtime.settle()
  await withHttp(runtime, async (get) => {
    assert.deepEqual(await get('/health'), { status: 200, body: { status: 'ready' } })
    assert.deepEqual(await get('/api/panel'), availablePanel)
    runtime.dispose(current)
    const ticket = runtime.enqueue('web-next')
    assert.equal(runtime.admit(), undefined)
    const admission = runtime.settle().find((step) => step.event.kind === 'admitted')
    assert.equal(admission?.event.ticket, ticket)
    assert.deepEqual(runtime.pending(), [])
    assert.deepEqual(await get('/health'), { status: 200, body: { status: 'upgraded' } })
    assert.deepEqual(await get('/api/panel'), availablePanel)
    assert.deepEqual(await get('/api/marketplace/events'), { status: 200, body: { events: [] } })
  })
})
