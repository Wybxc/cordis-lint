import assert from 'node:assert/strict'
import { once } from 'node:events'
import { mkdtemp, rm } from 'node:fs/promises'
import { createServer } from 'node:http'
import { tmpdir } from 'node:os'
import { join } from 'node:path'
import { DatabaseSync } from 'node:sqlite'
import { Context } from 'cordis'
import {
  callback,
  createLifecycleRuntime,
  defineComponent,
  defineRealm,
  defineScopedPlan,
  defineService,
  describeScopedPlan,
  local,
  operation,
} from 'cordis-safe'

const Profile = defineService('local workspace profile', { read: operation() })
const Journal = defineService('local workspace journal', { read: operation() })
const Routes = defineService('workspace endpoints', {
  health: callback(),
  get: callback(),
})
const role = {
  alpha: { takes: Profile, puts: Journal, shadows: 'journal' },
  beta: { takes: Journal, puts: Profile, shadows: 'profile' },
}
const slots = { router: 3, alpha: 21, beta: 22 }

function sqlite(config, identity, content) {
  const db = new DatabaseSync(join(config.directory, identity + '.sqlite'))
  try {
    db.exec('CREATE TABLE IF NOT EXISTS private_value (content TEXT NOT NULL)')
    db.exec('DELETE FROM private_value')
    db.prepare('INSERT INTO private_value VALUES (?)').run(content)
    const statement = db.prepare('SELECT content FROM private_value')
    config.actions.push(['open', identity])
    return {
      read: () => statement.get().content,
      close() {
        db.close()
        config.actions.push(['close', identity])
      },
    }
  } catch (error) {
    db.close()
    throw error
  }
}

function data(config, label) {
  return [
    config.tenant + '-' + config.version + '-' + label,
    config.tenant + '/' + config.version + '/' + label,
  ]
}

async function reply(config, barrier, profile, journal) {
  if (barrier) {
    barrier.entered.resolve(config.tenant)
    await barrier.resume.promise
  }
  return { profile: profile.read(), journal: journal.read() }
}

const Reader = defineComponent(
  {
    name: 'shared lexical SQLite reader',
    requires: [Routes, local(Profile), local(Journal)],
  },
  (ctx, config) => {
    ctx
      .use(Routes)
      .get('/' + config.tenant, (barrier, scope) =>
        reply(config, barrier, scope.use(Profile), scope.use(Journal)),
      )
  },
)

function middle(tenant, name = tenant + ' middle') {
  const { takes, puts, shadows } = role[tenant]
  return defineComponent(
    {
      name,
      requires: [Routes, local(takes)],
      provides: [puts],
      children: [Reader],
    },
    (ctx, config) => {
      const lease = ctx.acquire({
        acquire: () => sqlite(config, ...data(config, 'nearest-' + shadows)),
        release: (db) => db.close(),
      })
      ctx.provide(puts, { read: lease.read })
      ctx.spawn(Reader, config)
    },
  )
}

function workspace(tenant, mid, name = tenant + ' workspace') {
  return defineComponent(
    {
      name,
      requires: [Routes],
      provides: [Profile, Journal],
      children: [mid],
    },
    (ctx, config) => {
      const profile = ctx.acquire({
        acquire: () => sqlite(config, ...data(config, 'root-profile')),
        release: (db) => db.close(),
      })
      ctx.provide(Profile, { read: profile.read })
      const journal = ctx.acquire({
        acquire: () => sqlite(config, ...data(config, 'root-journal')),
        release: (db) => db.close(),
      })
      ctx.provide(Journal, { read: journal.read })
      ctx.spawn(mid, config)
    },
  )
}

const alphaMiddle = middle('alpha')
const betaMiddle = middle('beta')
const updatedMiddle = middle('alpha', 'replacement alpha middle')
const roots = {
  alpha: workspace('alpha', alphaMiddle),
  beta: workspace('beta', betaMiddle),
}
const Updated = workspace('alpha', updatedMiddle, 'replacement alpha workspace')
const HostRoutes = defineComponent({ name: 'router', exports: [Routes] }, (ctx) => {
  ctx.provide(Routes)
  ctx.use(Routes).health(() => ({ health: 'ok' }))
})

const catalogRealm = defineRealm('lexical catalog workspace')
const componentRefs = {
  router: HostRoutes,
  'alpha workspace': roots.alpha,
  'alpha middle': alphaMiddle,
  'beta workspace': roots.beta,
  'beta middle': betaMiddle,
  'replacement alpha workspace': Updated,
  'replacement alpha middle': updatedMiddle,
  'shared lexical SQLite reader': Reader,
}
const laneRefs = { routes: Routes, profile: Profile, journal: Journal }

async function managed({ changingCatalog, dynamic }) {
  const realm = changingCatalog ? catalogRealm : defineRealm('one lexical workspace')
  const admittedRoots =
    changingCatalog && !dynamic
      ? [Updated, roots.beta, roots.alpha, HostRoutes]
      : [HostRoutes, roots.alpha, roots.beta]
  const runtime = createLifecycleRuntime({
    roots: admittedRoots.map((component) => ({
      realm,
      component,
    })),
    traceLifecycle: true,
  })
  const router = runtime.install(HostRoutes, undefined, {
    realm,
    instance: slots.router,
  })
  const host = runtime.bind(Routes, { realm })
  const mounted = new Map()
  const trace = []
  function capture() {
    trace.push(...runtime.takeLifecycleTrace())
    return trace
  }
  function placement(component) {
    return runtime.lifecycleTraceIdentity({ kind: 'placement', realm, component })
  }

  return {
    admitReplacement(config) {
      const count = capture().length
      assert.equal(placement(Updated), undefined)
      assert.equal(placement(updatedMiddle), undefined)
      assert.equal(capture().length, count)
      assert.throws(
        () => runtime.install(Updated, config, { realm, instance: slots.alpha }),
        /not admitted/,
      )
      runtime.admit({ realm, roots: [Updated] })
      assert.notEqual(placement(Updated), undefined)
      assert.notEqual(placement(updatedMiddle), undefined)
    },
    anchors() {
      if (!changingCatalog) return undefined
      const observed = capture()
      const before = observed.length
      const realmId = runtime.lifecycleTraceIdentity({ kind: 'realm', realm })
      assert.notEqual(realmId, undefined)
      const realms = { [realmId]: 'workspace' }
      const services = Object.entries(laneRefs).map(([name, service]) => {
        const lane = runtime.lifecycleTraceIdentity({ kind: 'lane', realm, service })
        assert.notEqual(lane, undefined)
        const record = observed.find(
          (event) => event.kind === 'lane' && event.realm === realmId && event.lane === lane,
        )
        assert.ok(record)
        return [name, record]
      })
      const lanes = Object.fromEntries(services.map(([name, { lane }]) => [lane, name]))
      const protocols = Object.fromEntries(services.map(([name, { protocol }]) => [protocol, name]))
      const placed = Object.entries(componentRefs).map(([name, reference]) => {
        const component = placement(reference)
        const record = observed.find(
          (event) => event.kind === 'realm-placement' && event.component === component,
        )
        assert.ok(record)
        assert.equal(record.realm, realmId)
        return [name, record]
      })
      const components = Object.fromEntries(placed.map(([name, { component }]) => [component, name]))
      const definitions = Object.fromEntries(placed.map(([name, { definition }]) => [definition, name]))
      assert.equal(capture().length, before, 'querying trace anchors cannot allocate a receipt')
      return { realms, lanes, protocols, components, definitions }
    },
    async mount(tenant, config) {
      const component =
        changingCatalog && tenant === 'alpha' && config.version === 2 ? Updated : roots[tenant]
      const handle = runtime.install(component, config, {
        realm,
        instance: slots[tenant],
      })
      mounted.set(tenant, handle)
      await runtime.settle()
    },
    async stop(tenant) {
      const handle = mounted.get(tenant)
      assert.ok(handle)
      mounted.delete(tenant)
      await runtime.dispose(handle)
    },
    ask(path, barrier) {
      return path === '/healthz' ? host.health(undefined) : host.get(path, barrier)
    },
    capture,
    async close() {
      for (const handle of [...mounted.values()].reverse()) await runtime.dispose(handle)
      await runtime.dispose(router)
      assert.deepEqual(runtime.inspect().cleanupFailures, [])
      capture()
    },
    inspect: () => runtime.inspect().instances,
  }
}

const profile = 'privateProfile'
const journal = 'privateJournal'
const nativeRouter = 'workspaceRouter'
const NativeReader = {
  inject: [profile, journal, nativeRouter],
  apply(ctx, config) {
    const ownedProfile = ctx.get(profile)
    const ownedJournal = ctx.get(journal)
    const { entries } = ctx.get(nativeRouter)
    const path = '/' + config.tenant
    function callback(barrier) {
      return reply(config, barrier, ownedProfile, ownedJournal)
    }
    ctx.effect(() => {
      assert.equal(entries.has(path), false)
      const owned = { callback, held: new Set() }
      entries.set(path, owned)
      config.registration = owned
      return () => {
        if (entries.get(path) === owned) entries.delete(path)
      }
    })
  },
}

async function native({ changingCatalog, dynamic }) {
  const main = new Context()
  let replacementAdmitted = !changingCatalog || !dynamic
  const entries = new Map()
  const mounted = new Map()
  const router = main.use((ctx) => ctx.provide(nativeRouter, { entries }))
  await router

  function mountDb(ctx, config, service, label) {
    let db
    ctx.effect(() => {
      db = sqlite(config, ...data(config, label))
      return db.close
    })
    ctx.provide(service, { read: db.read })
  }

  async function stop(tenant) {
    const { root, registration } = mounted.get(tenant)
    mounted.delete(tenant)
    const path = '/' + tenant
    if (entries.get(path) === registration) entries.delete(path)
    await Promise.allSettled(registration.held)
    await root.dispose()
  }

  return {
    admitReplacement() {
      assert.equal(replacementAdmitted, false)
      replacementAdmitted = true
    },
    async mount(tenant, config) {
      if (tenant === 'alpha' && config.version === 2) {
        assert.ok(replacementAdmitted)
      }
      let mid, leaf
      const lexical = main.isolate(profile, Symbol(tenant)).isolate(journal, Symbol(tenant))
      const root = lexical.use({
        inject: [nativeRouter],
        apply(ctx) {
          mountDb(ctx, config, profile, 'root-profile')
          mountDb(ctx, config, journal, 'root-journal')
          const resource = role[tenant].shadows
          const shadow = resource === 'journal' ? journal : profile
          const inherited = resource === 'journal' ? profile : journal
          mid = ctx.isolate(shadow, Symbol('nearest ' + resource)).use({
            inject: [inherited, nativeRouter],
            apply(ctx) {
              mountDb(ctx, config, shadow, 'nearest-' + resource)
              leaf = ctx.use(NativeReader, config)
            },
          })
        },
      })
      await root
      assert.ok(mid)
      await mid
      assert.ok(leaf)
      await leaf
      mounted.set(tenant, { root, registration: config.registration })
    },
    stop,
    async ask(path, barrier) {
      if (path === '/healthz') return { kind: 'value', value: { health: 'ok' } }
      const row = entries.get(path)
      if (!row) return { kind: 'absent' }
      const call = row.callback(barrier)
      row.held.add(call)
      try {
        return { kind: 'value', value: await call }
      } finally {
        row.held.delete(call)
      }
    },
    capture: () => [],
    inspect: () => [],
    async close() {
      for (const tenant of [...mounted.keys()].reverse()) await stop(tenant)
      await router.dispose()
    },
  }
}

async function openHttp(engine) {
  const barrier = {
    entered: Promise.withResolvers(),
    resume: Promise.withResolvers(),
  }
  const server = createServer(async (request, reply) => {
    const url = new URL(request.url, 'http://localhost')
    try {
      const flag = url.searchParams.get('hold') === '1'
      const result = await engine.ask(url.pathname, flag && barrier)
      reply.writeHead(result.kind === 'value' ? 200 : 404)
      reply.end(JSON.stringify(result.kind === 'value' ? result.value : { error: 'route absent' }))
    } catch (error) {
      reply.writeHead(500)
      reply.end(JSON.stringify({ error: String(error) }))
    }
  })
  const listening = once(server, 'listening')
  server.listen(0, '127.0.0.1')
  await listening
  const origin = 'http://127.0.0.1:' + server.address().port
  return {
    barrier,
    async get(path) {
      const result = await fetch(origin + path)
      return { status: result.status, body: await result.json() }
    },
    async close() {
      const stopped = once(server, 'close')
      server.close()
      server.closeAllConnections()
      await stopped
    },
  }
}

const expected = (tenant, version) => ({
  status: 200,
  body: {
    profile: tenant + '/' + version + (tenant === 'alpha' ? '/root-profile' : '/nearest-profile'),
    journal: tenant + '/' + version + (tenant === 'beta' ? '/root-journal' : '/nearest-journal'),
  },
})

async function endpoint(open, dynamic, changingCatalog) {
  const directory = await mkdtemp(join(tmpdir(), 'cordis-lexical-rank-'))
  const action = []
  const config = (tenant, version) => ({
    tenant,
    version,
    directory,
    actions: action,
  })
  let engine, http, pending, retiring, result, beforeExtension, afterExtension
  try {
    engine = await open({ dynamic, changingCatalog })
    http = await openHttp(engine)
    if (dynamic) {
      await engine.mount('alpha', config('alpha', 1))
      await engine.mount('beta', config('beta', 1))
      assert.deepEqual(await http.get('/alpha'), expected('alpha', 1))
      pending = http.get('/alpha?hold=1')
      assert.equal(await Promise.race([http.barrier.entered.promise, pending]), 'alpha')
      const betaBefore = engine.inspect().filter((entry) => entry.scope.at(-1)[1] === slots.beta)
      if (changingCatalog) {
        beforeExtension = engine.capture().length
        engine.admitReplacement(config('alpha', 2))
        afterExtension = engine.capture().length
        assert.deepEqual(await http.get('/alpha'), expected('alpha', 1))
        assert.deepEqual(await http.get('/beta'), expected('beta', 1))
        assert.ok(!action.some(([phase]) => phase === 'close'))
      }
      retiring = engine.stop('alpha')
      assert.deepEqual(await http.get('/alpha'), {
        status: 404,
        body: { error: 'route absent' },
      })
      assert.deepEqual(await http.get('/beta'), expected('beta', 1))
      assert.deepEqual(await http.get('/healthz'), {
        status: 200,
        body: { health: 'ok' },
      })
      assert.ok(!action.some(([phase]) => phase === 'close'))
      http.barrier.resume.resolve()
      assert.deepEqual(await pending, expected('alpha', 1))
      await retiring
      assert.equal(
        action.filter(([phase, id]) => phase === 'close' && id.startsWith('alpha-1-')).length,
        3,
      )
      await engine.mount('alpha', config('alpha', 2))
      assert.deepEqual(
        engine.inspect().filter((entry) => entry.scope.at(-1)[1] === slots.beta),
        betaBefore,
      )
    } else {
      await engine.mount('beta', config('beta', 1))
      await engine.mount('alpha', config('alpha', 2))
    }
    const observations = {
      alpha: await http.get('/alpha'),
      beta: await http.get('/beta'),
      health: await http.get('/healthz'),
    }
    assert.deepEqual(observations.alpha, expected('alpha', 2))
    assert.deepEqual(observations.beta, expected('beta', 1))
    const settled = engine.capture().length
    result = { observations, settled, active: engine.inspect(), actions: action }
    if (changingCatalog) {
      result.anchors = engine.anchors?.()
      if (dynamic) {
        result.beforeExtension = beforeExtension
        result.afterExtension = afterExtension
      }
    }
  } finally {
    http?.barrier.resume.resolve()
    await Promise.allSettled([pending, retiring])
    try {
      await engine?.close()
    } finally {
      try {
        await http?.close()
      } finally {
        await rm(directory, { recursive: true, force: true })
      }
    }
  }
  return { ...result, trace: engine.capture() }
}

function rankPlan(specialize) {
  const localKey = (key) => ({ kind: 'local', key })
  const provide = (key) => ({ op: 'provide', key })
  const spawn = (component) => ({ op: 'spawn', component })
  const decl = (provides, depends, child) => ({
    private: provides,
    exports: {},
    requires: depends.map(localKey),
    program: [...provides.map(provide), ...(child ? [spawn(child)] : [])],
  })
  const physical = (owner, name) => (specialize ? owner + '_' + name : name)
  const aP = physical('alpha', 'profile'),
    aJ = physical('alpha', 'journal')
  const amJ = physical('alpha_middle', 'journal')
  const bP = physical('beta', 'profile'),
    bJ = physical('beta', 'journal')
  const bmP = physical('beta_middle', 'profile')
  const aLeaf = specialize ? 'alpha_leaf' : 'leaf',
    bLeaf = specialize ? 'beta_leaf' : 'leaf'
  return defineScopedPlan({
    roots: ['alpha', 'beta'],
    components: {
      alpha: decl([aP, aJ], [], 'alpha_middle'),
      beta: decl([bP, bJ], [], 'beta_middle'),
      alpha_middle: decl([amJ], [aP], aLeaf),
      beta_middle: decl([bmP], [bJ], bLeaf),
      ...(specialize
        ? { [aLeaf]: decl([], [aP, amJ]), [bLeaf]: decl([], [bmP, bJ]) }
        : { leaf: decl([], [aP, amJ]) }),
    },
  })
}

function describeEndpoint(endpoint) {
  assert.ok(endpoint.active.every((row) => row.phase === 'active'))
  assert.equal(endpoint.active.length, 7)
  const trace = endpoint.trace.slice(0, endpoint.settled)
  const childRefIds = []
  const localEdges = {}
  for (const tenant of ['alpha', 'beta']) {
    const slot = slots[tenant]
    const branch = endpoint.active.filter((instance) => instance.scope.at(-1)[1] === slot)
    assert.equal(branch.length, 3)
    const root = branch.find(({ parent }) => parent === undefined)
    const middle = branch.find(({ parent }) => parent === root.instance)
    const leaf = branch.find(({ parent }) => parent === middle.instance)
    assert.ok(leaf)
    const nearestProfile = tenant === 'alpha' ? root : middle
    const nearestJournal = tenant === 'alpha' ? middle : root
    assert.deepEqual(
      leaf.dependencies.filter(({ service }) => service.startsWith('local workspace')),
      [
        {
          service: 'local workspace profile',
          generation: nearestProfile.generation,
        },
        {
          service: 'local workspace journal',
          generation: nearestJournal.generation,
        },
      ],
    )
    const leafSpawn = trace.find((event) => event.kind === 'spawn' && event.instance === leaf.instance)
    assert.ok(leafSpawn)
    childRefIds.push(leafSpawn.component)
    const middleSpawn = trace.find(
      (event) => event.kind === 'spawn' && event.instance === middle.instance,
    )
    const middleDecl = trace.find(
      (event) => event.kind === 'declare' && event.component === middleSpawn.component,
    )
    const [[requires]] = middleDecl.dependencies.filter(([, local]) => local)
    const [[provides]] = middleDecl.provisions
    localEdges[tenant] = { requires, provides }
  }
  assert.equal(childRefIds[0], childRefIds[1], 'Both branches spawn the same Reader component')
  assert.equal(localEdges.alpha.requires, localEdges.beta.provides)
  assert.equal(localEdges.beta.requires, localEdges.alpha.provides)
  const roots = endpoint.active.filter(({ parent }) => parent === undefined)
  return {
    childRef: childRefIds[0],
    localEdges,
    rootManifest: roots
      .map(({ component, scope }) => [scope[0][1], component])
      .sort(([a], [b]) => a - b),
    logicalRows: endpoint.active
      .map(({ component, scope }) => [JSON.stringify(scope), component])
      .sort(),
  }
}

function lexicalProbes(endpoint, journal) {
  const alpha = endpoint.active.filter(({ scope }) => scope.at(-1)[1] === slots.alpha)
  const alphaRoot = alpha.find(({ parent }) => parent === undefined)
  const alphaMiddle = alpha.find(({ parent }) => parent === alphaRoot.instance)
  const reader = alpha.find(({ parent }) => parent === alphaMiddle.instance)
  const betaRoot = endpoint.active.find(
    ({ parent, scope }) => parent === undefined && scope[0][1] === slots.beta,
  )
  const index = endpoint.trace.findIndex(
    (event) => event.kind === 'begin' && event.generation === reader.generation,
  )
  const begin = endpoint.trace[index]
  assert.ok(begin && begin.kind === 'begin')
  assert.equal(new Map(begin.view).get(journal), alphaMiddle.generation)

  const prefix = endpoint.trace.slice(0, index)
  function replaceProvider(provider, reason) {
    const { generation } = provider
    assert.notEqual(generation, alphaMiddle.generation)
    assert.ok(
      prefix.some(
        (event) =>
          event.kind === 'provide' && event.service === journal && event.generation === generation,
      ),
    )
    assert.ok(prefix.some((event) => event.kind === 'publish' && event.generation === generation))
    assert.ok(!prefix.some((event) => event.kind === 'close' && event.generation === generation))
    return {
      index,
      event: {
        ...begin,
        view: begin.view.map(([lane, owner]) => [lane, lane === journal ? generation : owner]),
      },
      reason,
    }
  }
  return [
    replaceProvider(alphaRoot, 'bind Alpha’s reader to its farther live Journal ancestor'),
    replaceProvider(betaRoot, 'bind Alpha’s reader to the live private Journal in Beta'),
  ]
}

export async function runLexicalAssemblyPair({ changingCatalog = false } = {}) {
  const dynamic = await endpoint(managed, true, changingCatalog)
  const staticAssembly = await endpoint(managed, false, changingCatalog)
  const nativeDynamic = await endpoint(native, true, changingCatalog)
  const nativeAssembly = await endpoint(native, false, changingCatalog)
  for (const result of [staticAssembly, nativeDynamic, nativeAssembly]) {
    assert.deepEqual(result.observations, dynamic.observations)
  }
  assert.deepEqual(nativeDynamic.actions, dynamic.actions)
  assert.deepEqual(nativeAssembly.actions, staticAssembly.actions)
  return { dynamic, staticAssembly, nativeDynamic, nativeAssembly }
}

export async function runLexicalRankEvidence() {
  const { dynamic, staticAssembly, nativeDynamic, nativeAssembly } = await runLexicalAssemblyPair()
  const physical = describeEndpoint(dynamic)
  const staticPhysical = describeEndpoint(staticAssembly)
  assert.deepEqual(physical.rootManifest, staticPhysical.rootManifest)
  assert.deepEqual(physical.logicalRows, staticPhysical.logicalRows)
  const nominal = describeScopedPlan(rankPlan(false)).liveness
  const specialized = describeScopedPlan(rankPlan(true)).liveness
  assert.equal(nominal.eligible, false)
  assert.ok(nominal.diagnostics.every(({ code }) => code === 'rank-cycle'))
  assert.equal(specialized.eligible, true)
  return {
    dynamic: { ...dynamic, probes: lexicalProbes(dynamic, physical.localEdges.alpha.provides) },
    staticAssembly,
    nativeDynamic,
    nativeAssembly,
    nominal,
    specialized,
    physical,
    staticPhysical,
  }
}
