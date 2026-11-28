import assert from 'node:assert/strict'
import { spawnSync } from 'node:child_process'
import { createHash } from 'node:crypto'
import { once } from 'node:events'
import {
  mkdirSync,
  mkdtempSync,
  readFileSync,
  readdirSync,
  rmSync,
  symlinkSync,
  writeFileSync,
} from 'node:fs'
import { createRequire } from 'node:module'
import { tmpdir } from 'node:os'
import { dirname, join } from 'node:path'
import { test } from 'node:test'
import { fileURLToPath } from 'node:url'
import { defineScopedPlan, describeScopedPlan } from 'cordis-safe'
import {
  createCertifiedScopedSite,
  createCertifiedSite,
} from '../../examples/basic/serve-certified.mjs'

const fromRoot = createRequire(import.meta.url)
const cli = fileURLToPath(
  new URL('../../packages/eslint-plugin-cordis/bin/cordis-lint.mjs', import.meta.url),
)
const sample = readFileSync(new URL('../../examples/basic/certified.ts', import.meta.url), 'utf8')
const scopedSample = readFileSync(
  new URL('../../examples/basic/certified-scoped.ts', import.meta.url),
  'utf8',
)
const sentinel = 'The selected fixture was executed as JavaScript.'

function sourceFixture(context, source = sample) {
  const root = mkdtempSync(join(tmpdir(), 'cordis-certified-'))
  context.after(() => rmSync(root, { recursive: true, force: true }))
  mkdirSync(join(root, 'node_modules'))
  symlinkSync(
    dirname(dirname(fromRoot.resolve('cordis-safe'))),
    join(root, 'node_modules', 'cordis-safe'),
    'junction',
  )
  writeFileSync(join(root, 'package.json'), JSON.stringify({ type: 'module' }))
  writeFileSync(
    join(root, 'tsconfig.json'),
    JSON.stringify({
      compilerOptions: {
        module: 'NodeNext',
        moduleResolution: 'NodeNext',
        target: 'ES2022',
        strict: true,
        types: [],
        outDir: 'emitted-js',
      },
      files: ['certified.ts'],
    }),
  )
  writeFileSync(join(root, 'certified.ts'), `${source}\nthrow new Error(${JSON.stringify(sentinel)})\n`)
  return root
}

function compile(root, ...options) {
  const args = [
    'compile',
    '--project',
    'tsconfig.json',
    '--entry',
    'certified.ts',
    '--export',
    'sitePlan',
    '--format',
    'json',
    ...options,
  ]
  const result = spawnSync(process.execPath, [cli, ...args], { cwd: root, encoding: 'utf8' })
  if (result.error) throw result.error
  assert.equal(result.stderr, '', result.stderr)
  assert.ok(!result.stdout.includes(sentinel))
  return { status: result.status, report: JSON.parse(result.stdout) }
}

async function listen(context, server) {
  const listening = once(server, 'listening')
  server.listen(0, '127.0.0.1')
  await listening
  context.after(async () => {
    const closed = once(server, 'close')
    server.close()
    await closed
  })
  const { port } = server.address()
  return async (route) => {
    const response = await fetch(`http://127.0.0.1:${port}${route}`)
    return { status: response.status, body: await response.json() }
  }
}

const ok = (status) => ({ status: 200, body: { status } })
const missing = { status: 404, body: { error: 'route-unavailable' } }

test('compile statically renders a typed helper, immutable configuration, and optional effects into a runnable HTTP plan', async (context) => {
  const root = sourceFixture(context)
  const before = readdirSync(root).sort()
  const result = compile(root, '--output', 'site.plan.json')
  assert.equal(result.status, 0, JSON.stringify(result.report))
  assert.equal(result.report.formatVersion, 1)
  assert.equal(result.report.verdict, 'admitted')
  assert.equal(result.report.evidence.kind, 'interpreted-elaboration')
  assert.deepEqual(result.report.diagnostics, [])
  assert.deepEqual(readdirSync(root).sort(), [...before, 'site.plan.json'].sort())
  const declaration = JSON.parse(readFileSync(join(root, 'site.plan.json'), 'utf8'))
  const inline = compile(root)
  assert.equal(inline.status, 0)
  assert.deepEqual(inline.report.plan, declaration)
  assert.deepEqual(declaration.components.extension.requires, ['routes'])
  assert.deepEqual(declaration.components.extension.optional, ['search'])
  assert.deepEqual(
    declaration.components.extension.variants.map(({ when }) => when),
    [['search']],
  )

  const { runtime, server, extension } = createCertifiedSite(declaration)
  // The host keeps the admitted values even after its original JSON changes.
  declaration.components.extension.program.find(({ slot }) => slot === '/ready').value.status =
    'changed'
  const get = await listen(context, server)
  assert.deepEqual(await get('/ready'), ok('ready'))
  assert.deepEqual(await get('/help'), ok('help'))
  assert.deepEqual(await get('/search'), ok('local lookup'))

  const search = runtime.install('searchProvider')
  runtime.settle()
  assert.deepEqual(await get('/search'), ok('search enabled'))
  assert.deepEqual(runtime.read('search', 'queryable'), { kind: 'value', value: 'available' })
  runtime.dispose(search)
  runtime.settle()
  assert.deepEqual(await get('/search'), ok('local lookup'))
  runtime.dispose(extension)
  runtime.settle()
  assert.deepEqual(await Promise.all(['/ready', '/help', '/search'].map(get)), [
    missing,
    missing,
    missing,
  ])
})

test('an unsupported ambient operation in an optional projection leaves its destinations untouched', (context) => {
  const staticBranch = "{ status: 'search enabled' }"
  assert.ok(sample.includes(staticBranch))
  const root = sourceFixture(context, sample.replace(staticBranch, '{ status: String(Date.now()) }'))
  const original = readdirSync(root).sort()
  const result = compile(root, '--output', 'rejected.plan.json')
  assert.equal(result.status, 1)
  assert.equal(result.report.verdict, 'unknown')
  assert.equal(result.report.plan, undefined)
  assert.ok(result.report.diagnostics.length > 0)
  assert.deepEqual(readdirSync(root).sort(), original)

  const existing = 'previous output\n'
  writeFileSync(join(root, 'saved.plan.json'), existing)
  const preserved = compile(root, '--output', 'saved.plan.json')
  assert.equal(preserved.status, 1)
  assert.equal(preserved.report.verdict, 'unknown')
  assert.equal(readFileSync(join(root, 'saved.plan.json'), 'utf8'), existing)
})

function deploymentFiles(root, mode) {
  const config = `settings.${mode}.json`
  const bytes = readFileSync(new URL(`../../examples/basic/${config}`, import.meta.url))
  writeFileSync(join(root, config), bytes)
  return { config, bytes, output: `${mode}.plan.json` }
}

function compileDeployment(root, mode) {
  const { config, bytes, output } = deploymentFiles(root, mode)
  const { status, report } = compile(root, '--config', config, '--output', output)
  assert.equal(status, 0, JSON.stringify(report))
  assert.equal(report.verdict, 'admitted')
  assert.equal(report.mode, 'scoped')
  assert.equal(report.evidence.configFile, config)
  assert.equal(report.evidence.configSha256, createHash('sha256').update(bytes).digest('hex'))
  const plan = JSON.parse(readFileSync(join(root, output), 'utf8'))
  assert.deepEqual(plan, report.plan)
  return { plan, evidence: report.evidence }
}

test('two external configurations compile to independent scoped HTTP deployments', async (context) => {
  const root = sourceFixture(context, scopedSample)
  const production = compileDeployment(root, 'production')
  const staging = compileDeployment(root, 'staging')
  assert.equal(production.evidence.sourcesSha256, staging.evidence.sourcesSha256)
  assert.notEqual(production.evidence.configSha256, staging.evidence.configSha256)
  assert.notEqual(production.evidence.planSha256, staging.evidence.planSha256)
  assert.equal(readdirSync(root).includes('emitted-js'), false)
  assert.deepEqual(production.plan.roots, ['primary', 'standby', 'client', 'monitor'])
  writeFileSync(join(root, 'settings.production.json'), 'null')

  const prod = createCertifiedScopedSite(production.plan)
  const stage = createCertifiedScopedSite(staging.plan)
  const getProd = await listen(context, prod.server)
  const getStage = await listen(context, stage.server)
  assert.deepEqual(await getProd('/deployment'), ok('production primary'))
  assert.deepEqual(await getProd('/ready'), ok('production ready'))
  assert.deepEqual(await getStage('/deployment'), ok('staging primary'))
  assert.deepEqual(await getStage('/ready'), ok('staging ready'))

  const { runtime, provider, extension } = prod
  const privateMemo = (owner) =>
    runtime.inspect().bindings.find((item) => item.owner === owner && item.name === 'memo')
  const routeBinding = (owner) =>
    runtime.inspect().bindings.find((item) => item.owner === owner && item.name === 'routes')
  const memoChild = (owner) =>
    runtime.inspect().fibers.find((item) => item.parent === owner && item.component === 'memoWriter')
  const initialClient = runtime.inspect().fibers.find((item) => item.id === extension)
  const primaryRoutes = routeBinding(provider)
  const priorReady = primaryRoutes.entries.find((item) => item.slot === '/ready')
  assert.equal(initialClient.view[0].provision, primaryRoutes.provision)
  assert.ok(priorReady)

  const standby = runtime.install('standby')
  const tied = runtime.settle()
  const conflict = { status: 409, body: { error: 'route-conflict' } }
  const selection = runtime.selectExport('routes')
  assert.equal(selection.kind, 'conflict')
  assert.deepEqual(new Set(selection.fibers), new Set([provider, standby]))
  assert.deepEqual(await getProd('/deployment'), conflict)
  assert.deepEqual(await getProd('/ready'), conflict)
  assert.deepEqual(await getStage('/ready'), ok('staging ready'))
  assert.ok(
    tied.some(
      ({ label, event }) =>
        label.fiber === extension &&
        event.kind === 'undo' &&
        event.action.kind === 'put' &&
        event.action.token === priorReady.token,
    ),
  )
  assert.equal(
    routeBinding(provider).entries.some((item) => item.token === priorReady.token),
    false,
  )

  const primaryMemo = privateMemo(provider)
  const standbyMemo = privateMemo(standby)
  const standbyChild = memoChild(standby)
  assert.notEqual(primaryMemo.key, standbyMemo.key)
  assert.equal(memoChild(provider).view[0].provision, primaryMemo.provision)
  assert.equal(standbyChild.view[0].provision, standbyMemo.provision)
  assert.equal(primaryMemo.entries.find((item) => item.slot === 'deployment').value, 'production ready')
  assert.equal(standbyMemo.entries.find((item) => item.slot === 'deployment').value, 'production ready')
  assert.deepEqual(runtime.read('memo', 'deployment'), { kind: 'absent' })

  runtime.dispose(provider)
  runtime.settle()
  assert.equal(privateMemo(provider), undefined)
  assert.equal(privateMemo(standby).provision, standbyMemo.provision)
  assert.equal(memoChild(standby).id, standbyChild.id)
  assert.equal(runtime.selectExport('routes').fiber, standby)
  assert.deepEqual(await getProd('/deployment'), ok('production standby'))
  assert.deepEqual(await getProd('/ready'), ok('production ready'))
  assert.equal(
    runtime.inspect().fibers.find((item) => item.id === extension).view[0].provision,
    routeBinding(standby).provision,
  )

  runtime.dispose(extension)
  runtime.dispose(standby)
  runtime.settle()
  assert.deepEqual(await getProd('/deployment'), missing)
  assert.deepEqual(await getProd('/ready'), missing)
  assert.deepEqual(await getStage('/deployment'), ok('staging primary'))
})

test('missing, malformed or mismatched deployment configuration preserves the last admitted file', (context) => {
  const root = sourceFixture(context, scopedSample)
  const { output } = deploymentFiles(root, 'production')
  const valid = compile(root, '--config', 'settings.production.json', '--output', output)
  assert.equal(valid.status, 0, JSON.stringify(valid.report))
  const destination = join(root, output)
  const saved = readFileSync(destination, 'utf8')

  writeFileSync(join(root, 'wrong.json'), '{"banner":17,"primaryPages":[],"standbyPages":[]}')
  writeFileSync(join(root, 'malformed.json'), '{"banner":')
  for (const flags of [[], ['--config', 'wrong.json'], ['--config', 'malformed.json']]) {
    const rejected = compile(root, '--output', output, ...flags)
    assert.equal(rejected.status, 1, JSON.stringify(rejected.report))
    assert.equal(rejected.report.verdict, 'unknown')
    assert.equal(rejected.report.plan, undefined)
    assert.ok(rejected.report.diagnostics.length > 0)
    assert.equal(readFileSync(destination, 'utf8'), saved)
  }

  const rejected = compile(root, '--config', 'wrong.json', '--output', 'missing.plan.json')
  assert.equal(rejected.status, 1)
  assert.equal(readdirSync(root).includes('missing.plan.json'), false)
})

test('an unused configuration is outside the selected deployment declaration', (context) => {
  const root = sourceFixture(context)
  const { config, output } = deploymentFiles(root, 'staging')
  const result = compile(root, '--config', config, '--output', output)
  assert.equal(result.status, 1, JSON.stringify(result.report))
  assert.equal(result.report.verdict, 'unknown')
  assert.equal(result.report.plan, undefined)
  assert.equal(readdirSync(root).includes(output), false)
})

function compareJson(left, right) {
  return JSON.stringify(left).localeCompare(JSON.stringify(right))
}

test('same-start scoped plans with startup children agree after two distinct lifecycle schedules', async (context) => {
  const root = sourceFixture(context, scopedSample)
  const { plan } = compileDeployment(root, 'production')
  const description = describeScopedPlan(defineScopedPlan(plan))
  assert.equal(description.spawnConfluence.declarationEligible, true)
  assert.equal(description.controlConfluence.eligible, false)

  function prepare() {
    const run = createCertifiedScopedSite(plan)
    const survivor = run.runtime.install('client')
    run.runtime.settle()
    const standby = run.runtime.install('standby')
    run.runtime.restart(run.extension)
    return { ...run, survivor, standby }
  }

  function fiber(run, id) {
    const item = run.runtime.inspect().fibers.find(({ id: candidate }) => candidate === id)
    assert.ok(item)
    return item
  }

  function readyEntries(run) {
    const binding = run.runtime
      .inspect()
      .bindings.find(({ owner, name }) => owner === run.provider && name === 'routes')
    assert.ok(binding)
    return binding.entries.filter(({ slot }) => slot === '/ready')
  }

  function advance(run, id) {
    const label = run.runtime.enabled().find(({ fiber }) => fiber === id)
    assert.ok(label)
    const transition = run.runtime.advance(label)
    assert.ok(transition)
    return transition
  }

  function endpoint(run) {
    const { fibers, bindings } = run.runtime.inspect()
    return {
      fibers: fibers
        .map(({ scope, component, status, disposed, failure }) => ({
          scope,
          component,
          status,
          disposed,
          failure,
        }))
        .sort(compareJson),
      bags: bindings
        .map(({ scope, name, initial, entries }) => ({
          scope,
          name,
          initial,
          entries: entries
            .map(({ slot, value, priority }) => ({ slot, value, priority }))
            .sort(compareJson),
        }))
        .sort(compareJson),
      selection: run.runtime.selectExport('routes'),
    }
  }

  const restartFirst = prepare()
  const standbyFirst = prepare()
  assert.deepEqual(restartFirst.runtime.inspect(), standbyFirst.runtime.inspect())
  const getA = await listen(context, restartFirst.server)
  const getB = await listen(context, standbyFirst.server)
  assert.deepEqual(await getA('/deployment'), ok('production primary'))
  assert.deepEqual(await getB('/ready'), ok('production ready'))
  const { extension, survivor, standby } = restartFirst
  const previous = fiber(restartFirst, extension).undo.find(({ kind }) => kind === 'put')
  const kept = fiber(restartFirst, survivor).undo.find(({ kind }) => kind === 'put')
  assert.ok(previous && kept)
  assert.notEqual(previous.token, kept.token)
  const overlapping = readyEntries(restartFirst)
  assert.equal(overlapping.length, 2)
  assert.deepEqual(overlapping[0].value, overlapping[1].value)

  const undo = advance(restartFirst, extension)
  assert.deepEqual(undo.event, { kind: 'undo', action: previous })
  assert.deepEqual(
    readyEntries(restartFirst).map(({ token }) => token),
    [kept.token],
  )
  assert.deepEqual(await getA('/ready'), ok('production ready'))

  while (fiber(restartFirst, extension).status !== 'active') {
    advance(restartFirst, extension)
  }
  const refreshed = readyEntries(restartFirst).map(({ token }) => token)
  assert.equal(refreshed.length, 2)
  assert.ok(refreshed.includes(kept.token))
  assert.ok(!refreshed.includes(previous.token))

  const begin = advance(standbyFirst, standbyFirst.standby)
  assert.equal(begin.label.kind, 'begin')
  assert.notDeepEqual(begin.label, undo.label)
  while (standbyFirst.runtime.selectExport('routes').kind !== 'conflict') {
    advance(standbyFirst, standbyFirst.standby)
  }
  assert.deepEqual(readyEntries(standbyFirst), overlapping)

  restartFirst.runtime.settle()
  standbyFirst.runtime.settle()
  for (const run of [restartFirst, standbyFirst]) {
    assert.deepEqual(run.runtime.enabled(), [])
    assert.ok(run.runtime.inspect().fibers.every(({ failure }) => failure === undefined))
  }

  const child = (run) =>
    run.runtime
      .inspect()
      .fibers.find(({ parent, component }) => parent === standby && component === 'memoWriter')
  const childA = child(restartFirst)
  const childB = child(standbyFirst)
  assert.ok(childA && childB)
  assert.notEqual(childA.id, childB.id)
  assert.deepEqual(childA.scope, childB.scope)
  assert.deepEqual(endpoint(restartFirst), endpoint(standbyFirst))

  const observed = endpoint(restartFirst)
  assert.deepEqual(observed.selection, {
    kind: 'conflict',
    fibers: [restartFirst.provider, standby],
    priority: 5,
  })
  const memoBags = observed.bags.filter(({ name }) => name === 'memo')
  assert.equal(memoBags.length, 2)
  assert.ok(
    memoBags.every(({ entries }) =>
      entries.some(({ slot, value }) => slot === 'deployment' && value === 'production ready'),
    ),
  )
  const conflict = { status: 409, body: { error: 'route-conflict' } }
  for (const get of [getA, getB]) {
    assert.deepEqual(await get('/deployment'), conflict)
    assert.deepEqual(await get('/ready'), conflict)
  }
})

test('compiled startup and reaction clients inherit a typed monitor selection across standby handover', async (context) => {
  const root = sourceFixture(context, scopedSample)
  const { plan } = compileDeployment(root, 'production')
  assert.deepEqual(plan.components.monitor.requires, [{ kind: 'global', key: 'routes' }])
  assert.deepEqual(plan.components.monitor.program, [{ op: 'spawn', component: 'client' }])
  assert.deepEqual(plan.components.monitor.reactions, { refresh: 'client' })

  const { runtime, server, provider, extension } = createCertifiedScopedSite(plan)
  const get = await listen(context, server)
  const fiber = (id) => runtime.inspect().fibers.find((item) => item.id === id)
  const childOfMonitor = () => runtime.inspect().fibers.find((item) => item.parent === monitor)
  const routes = (owner) =>
    runtime.inspect().bindings.find((item) => item.owner === owner && item.name === 'routes')
  const view = ({ key, provision }) => [{ key, provision }]
  const advanceToActive = (id) => {
    while (fiber(id)?.status !== 'active') {
      const label = runtime.enabled().find((item) => item.fiber === id)
      assert.ok(label)
      assert.ok(runtime.advance(label))
    }
  }

  runtime.dispose(extension)
  runtime.settle()
  assert.deepEqual(await get('/ready'), missing)

  const monitor = runtime.install('monitor')
  advanceToActive(monitor)
  const initialStartup = childOfMonitor()
  assert.equal(initialStartup?.status, 'inactive')
  const liveReaction = runtime.react(monitor, 'refresh')
  advanceToActive(liveReaction)
  const former = routes(provider)
  assert.deepEqual(fiber(monitor).view, view(former))
  assert.deepEqual(fiber(liveReaction).view, view(former))
  const formerReady = former.entries.find(({ slot }) => slot === '/ready')
  assert.ok(formerReady)
  const pendingReaction = runtime.react(monitor, 'refresh')
  assert.deepEqual(await get('/ready'), ok('production ready'))

  const standby = runtime.install('standby')
  advanceToActive(standby)
  assert.equal(fiber(monitor).status, 'active')
  assert.deepEqual(fiber(monitor).view, view(former))
  assert.deepEqual(await get('/ready'), { status: 409, body: { error: 'route-conflict' } })
  for (const id of [initialStartup.id, pendingReaction]) {
    assert.equal(fiber(id).status, 'inactive')
    assert.equal(runtime.advance({ kind: 'begin', fiber: id }), undefined)
  }

  runtime.dispose(provider)
  const handover = runtime.settle()
  const withdrawn = handover.findIndex(
    ({ label, event }) =>
      label.fiber === liveReaction &&
      event.kind === 'undo' &&
      event.action.kind === 'put' &&
      event.action.token === formerReady.token,
  )
  const rebound = handover.findIndex(({ label }) => label.fiber === monitor && label.kind === 'begin')
  assert.ok(withdrawn >= 0 && withdrawn < rebound)
  for (const id of [initialStartup.id, liveReaction, pendingReaction]) {
    assert.equal(fiber(id), undefined)
  }

  const startup = childOfMonitor()
  assert.equal(startup.status, 'active')
  assert.deepEqual(startup.scope, initialStartup.scope)
  assert.deepEqual(startup.view, view(routes(standby)))
  assert.deepEqual(fiber(monitor).view, startup.view)
  assert.deepEqual(await get('/deployment'), ok('production standby'))
  assert.deepEqual(await get('/ready'), ok('production ready'))

  const anotherReaction = runtime.react(monitor, 'refresh')
  advanceToActive(anotherReaction)
  assert.deepEqual(fiber(anotherReaction).view, startup.view)
  assert.equal(routes(standby).entries.filter(({ slot }) => slot === '/ready').length, 2)
  runtime.dispose(anotherReaction)
  runtime.settle()
  assert.equal(routes(standby).entries.filter(({ slot }) => slot === '/ready').length, 1)
  assert.deepEqual(await get('/ready'), ok('production ready'))

  runtime.dispose(monitor)
  runtime.settle()
  assert.deepEqual(await get('/ready'), missing)
  assert.deepEqual(await get('/deployment'), ok('production standby'))
})

test('compile refuses a typed monitor missing its child global need at both recorded IR paths', (context) => {
  const declared = "requires: [{ kind: 'global', key: 'routes' }], reactions: { refresh: 'client' }"
  assert.ok(scopedSample.includes(declared))
  const root = sourceFixture(
    context,
    scopedSample.replace(declared, "reactions: { refresh: 'client' }"),
  )
  const { config, output } = deploymentFiles(root, 'production')
  const { status, report } = compile(root, '--config', config, '--output', output)
  assert.equal(status, 1, JSON.stringify(report))
  assert.equal(report.verdict, 'refused')
  assert.equal(report.plan, undefined)
  assert.deepEqual(
    report.diagnostics.map(({ code, path }) => ({ code, path })),
    [
      { code: 'CL1033', path: ['components', 'monitor', 'program', 0, 'component'] },
      { code: 'CL1033', path: ['components', 'monitor', 'reactions', 'refresh'] },
    ],
  )
  assert.equal(readdirSync(root).includes(output), false)
})
