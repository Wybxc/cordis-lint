import assert from 'node:assert/strict'
import { once } from 'node:events'
import { createServer } from 'node:http'

const section = '/search'
const documents = ['scope kernel', 'rollback journal', 'kernel lifecycle']
const needle = 'kernel'
const search = (engine, term) => ({
  engine,
  hits: documents.filter((document) => document.includes(term)),
})
const absent = { kind: 'absent' }
const unavailable = { status: 404, body: { error: 'absent' } }

function defineSearch(api) {
  const { callback, defineComponent, defineService, operation } = api
  const Routes = defineService('search HTTP routes', { get: callback() })
  const Search = defineService('optional search engine', { find: operation() })
  const Router = defineComponent({ name: 'search router', exports: [Routes] }, (ctx) => {
    ctx.provide(Routes)
  })
  function provider(name, priority) {
    return defineComponent({ name, exports: [{ service: Search, priority }] }, (ctx, engine) =>
      ctx.provide(Search, { find: (term) => search(engine, term) }),
    )
  }
  return {
    Routes,
    Search,
    Router,
    Lower: provider('local index', 1),
    Higher: provider('preferred index', 9),
  }
}

function fixture(api, roots) {
  const runtime = api.createLifecycleRuntime({ roots, traceLifecycle: true })
  const live = new Set()
  const trace = []
  const checkpoints = {}
  function mount(component, config, instance) {
    const handle = runtime.install(component, config, { instance })
    live.add(handle)
    return handle
  }
  async function unmount(handle) {
    await runtime.dispose(handle)
    live.delete(handle)
  }
  async function close() {
    for (const handle of [...live].reverse()) await unmount(handle)
  }
  function checkpoint(stage, response) {
    trace.push(...runtime.takeLifecycleTrace())
    const { instances, cleanupFailures } = runtime.inspect()
    assert.deepEqual(cleanupFailures, [])
    const captured = { after: trace.length, instances, response }
    checkpoints[stage] = captured
    return captured
  }
  return { runtime, mount, unmount, close, trace, checkpoints, checkpoint }
}

function inspect(checkpoint, name) {
  const instance = checkpoint.instances.find(({ component }) => component === name)
  assert.ok(instance, `Missing ${name} at checkpoint ${checkpoint.after}.`)
  return instance
}

function eventIndex(trace, predicate) {
  const index = trace.findIndex(predicate)
  assert.ok(index >= 0, 'Missing optional lifecycle receipt.')
  return index
}

function beginEvents(trace, rows) {
  return rows.map(({ generation }) => {
    const begin = trace.find((event) => event.kind === 'begin' && event.generation === generation)
    assert.ok(begin, `Missing Begin for generation ${generation}.`)
    return begin
  })
}

function checkFixedBody(trace, begins) {
  const bodies = begins.map(({ generation }) =>
    trace
      .filter((event) => event.generation === generation)
      .flatMap((event) => {
        if (event.kind === 'provide') return [['provide', event.service, event.asynchronous]]
        if (event.kind === 'spawn') return [['spawn', event.component, event.slot]]
        if (event.kind === 'own') {
          return [['own', event.resource, event.binding?.[0], event.position, event.priority]]
        }
        return []
      }),
  )
  assert.ok(bodies[0].length)
  assert.deepEqual(
    bodies,
    begins.map(() => bodies[0]),
  )
  return bodies[0]
}

async function listen(dispatch) {
  const server = createServer(async (request, response) => {
    const url = new URL(request.url, 'http://localhost')
    let status
    let body
    try {
      const result = await dispatch(url.pathname, {
        term: url.searchParams.get('q') ?? '',
        hold: url.searchParams.has('hold'),
      })
      status = result.kind === 'value' ? 200 : result.kind === 'conflict' ? 409 : 404
      body = result.kind === 'value' ? result.value : { error: result.kind }
    } catch (error) {
      status = 500
      body = { error: String(error) }
    }
    response.writeHead(status, { 'Content-Type': 'application/json' })
    response.end(JSON.stringify(body))
  })
  const listening = once(server, 'listening')
  server.listen(0, '127.0.0.1')
  await listening
  const { port } = server.address()
  return {
    async get(hold = false) {
      const url = `http://127.0.0.1:${port}${section}?q=${needle}${hold ? '&hold=1' : ''}`
      const response = await fetch(url, { signal: AbortSignal.timeout(10_000) })
      return { status: response.status, body: await response.json() }
    },
    async close() {
      const closed = once(server, 'close')
      server.close()
      await closed
    },
  }
}

export async function runScopedOptionalEvidence(api) {
  const { operation, defineComponent, defineService } = api
  const { Routes, Search, Router, Lower, Higher } = defineSearch(api)
  const Page = defineService('search page state', { mode: operation() })
  const name = 'search page'
  const entered = Promise.withResolvers()
  const resume = Promise.withResolvers()
  const Endpoint = defineComponent(
    { name, requires: [Routes], optional: [Search], provides: [Page] },
    (ctx) => {
      const indexed = ctx.has(Search)
      ctx.provide(Page, { mode: () => (indexed ? 'indexed' : 'scan') })
      ctx.use(Routes).get(section, async ({ term, hold }, scope) => {
        const read = () => (indexed ? scope.use(Search).find(term) : search('scan', term))
        const before = read()
        if (hold) {
          entered.resolve(before)
          await resume.promise
        }
        return { mode: scope.use(Page).mode(), before, after: read() }
      })
    },
  )
  const { runtime, mount, unmount, close, trace, checkpoints, checkpoint } = fixture(api, [
    Router,
    Endpoint,
    Lower,
    Higher,
  ])
  const http = await listen(runtime.bind(Routes).get)
  function assertResponse(response, engine) {
    const result = search(engine, needle)
    assert.deepEqual(response, {
      status: 200,
      body: { mode: engine === 'scan' ? 'scan' : 'indexed', before: result, after: result },
    })
  }
  async function observe(stage, engine) {
    await runtime.settle()
    const response = await http.get()
    assertResponse(response, engine)
    const state = checkpoint(stage, response)
    const endpoint = inspect(state, name)
    assert.equal(endpoint.phase, 'active')
    return endpoint
  }

  let request
  try {
    mount(Router, undefined, 121)
    mount(Endpoint, undefined, 122)
    const missing = await observe('missing', 'scan')

    const lower = mount(Lower, 'local index', 123)
    const present = await observe('present', 'local index')
    const incumbent = inspect(checkpoints.present, 'local index')
    request = http.get(true)
    assert.deepEqual(await Promise.race([entered.promise, request]), search('local index', needle))

    const higher = mount(Higher, 'preferred index', 124)
    const concurrent = await http.get()
    assert.deepEqual(concurrent, unavailable)
    const draining = checkpoint('draining', concurrent)
    assert.equal(inspect(draining, name).phase, 'draining')
    assert.equal(inspect(draining, name).generation, present.generation)
    assert.equal(inspect(draining, 'local index').phase, 'active')
    assert.equal(inspect(draining, 'preferred index').phase, 'active')
    resume.resolve()
    const oldResponse = await request
    assertResponse(oldResponse, 'local index')
    const preferred = await observe('preferred', 'preferred index')
    const chosen = inspect(checkpoints.preferred, 'preferred index')
    assert.equal(inspect(checkpoints.preferred, 'local index').generation, incumbent.generation)

    const competitor = mount(Higher, 'other preferred index', 125)
    const tied = await observe('tied', 'scan')
    assert.equal(
      checkpoints.tied.instances.filter(
        ({ component, phase }) => component === 'preferred index' && phase === 'active',
      ).length,
      2,
    )
    await unmount(competitor)
    const recovered = await observe('recovered', 'preferred index')
    await unmount(higher)
    const fallback = await observe('fallback', 'local index')
    await unmount(lower)
    const gone = await observe('gone', 'scan')

    const endpoints = [missing, present, preferred, tied, recovered, fallback, gone]
    const begins = beginEvents(trace, endpoints)
    assert.equal(new Set(begins.map(({ generation }) => generation)).size, 7)
    assert.ok(begins.every(({ instance }) => instance === missing.instance))
    const required = begins[0].view[0]
    const optional = present.dependencies[1]
    assert.equal(optional.generation, incumbent.generation)
    const [searchService] = begins[1].view[1]
    assert.deepEqual(
      begins.map(({ view }) => view),
      [null, incumbent, chosen, null, chosen, incumbent, null].map((provider) =>
        provider ? [required, [searchService, provider.generation]] : [required],
      ),
    )
    const body = checkFixedBody(trace, begins)
    const held = trace
      .slice(checkpoints.present.after, draining.after)
      .find((event) => event.kind === 'call' && event.owner === present.generation)
    assert.ok(held)
    assert.deepEqual(
      new Set(held.pins),
      new Set([present.generation, required[1], incumbent.generation]),
    )
    const closeIndex = eventIndex(
      trace,
      (event) => event.kind === 'close' && event.generation === present.generation,
    )
    const ack = eventIndex(trace, (event) => event.kind === 'ack' && event.call === held.call)
    assert.ok(closeIndex < ack && ack < trace.indexOf(begins[2]))

    await close()
    assert.deepEqual(await http.get(), unavailable)
    const retired = checkpoint('retired', unavailable)
    assert.deepEqual(retired.instances, [])
    assert.deepEqual(
      trace.filter((event) => event.kind === 'begin' && event.instance === missing.instance),
      begins,
    )
    return { trace, checkpoints, begins, body, oldResponse, held, searchService, routes: required }
  } finally {
    resume.resolve()
    try {
      await request?.catch(() => {})
      await close()
    } finally {
      await http.close()
    }
  }
}

export async function runScopedOptionalChildEvidence(api) {
  const { defineComponent, defineService, local, operation } = api
  const { Routes, Search, Router, Lower, Higher } = defineSearch(api)
  const Workspace = defineService('private search workspace', { name: operation() })
  const Page = defineService('inherited search page state', { mode: operation() })
  const parentName = 'search workspace'
  const childName = 'scoped search page'
  const Child = defineComponent(
    { name: childName, requires: [Routes], optional: [local(Workspace), Search], provides: [Page] },
    (ctx) => {
      assert.ok(ctx.has(Workspace))
      const indexed = ctx.has(Search)
      ctx.provide(Page, { mode: () => (indexed ? 'indexed' : 'scan') })
      ctx.use(Routes).get(section, (term, scope) => ({
        workspace: scope.use(Workspace).name(),
        mode: scope.use(Page).mode(),
        result: indexed ? scope.use(Search).find(term) : search('scan', term),
      }))
    },
  )
  const Parent = defineComponent(
    {
      name: parentName,
      requires: [Routes],
      optional: [Search],
      provides: [Workspace],
      children: [Child],
    },
    (ctx, label) => {
      ctx.provide(Workspace, { name: () => label })
      ctx.spawn(Child, undefined)
    },
  )
  const { runtime, mount, unmount, close, trace, checkpoints, checkpoint } = fixture(api, [
    Router,
    Parent,
    Lower,
    Higher,
  ])
  const { get } = runtime.bind(Routes)
  async function observe(stage, engine) {
    await runtime.settle()
    const response = await get(section, needle)
    assert.deepEqual(response, {
      kind: 'value',
      value: {
        workspace: 'site east',
        mode: engine === 'scan' ? 'scan' : 'indexed',
        result: search(engine, needle),
      },
    })
    const state = checkpoint(stage, response)
    const parent = inspect(state, parentName)
    const child = inspect(state, childName)
    assert.equal(parent.phase, 'active')
    assert.equal(child.phase, 'active')
    assert.equal(child.parent, parent.instance)
    assert.deepEqual(child.scope, [['spawn', 0], ...parent.scope])
    const [routes, ...selected] = parent.dependencies
    assert.deepEqual(child.dependencies, [
      routes,
      { service: 'private search workspace', generation: parent.generation },
      ...selected,
    ])
    return { parent, child }
  }

  try {
    mount(Router, undefined, 131)
    const root = mount(Parent, 'site east', 132)
    const missing = await observe('missing', 'scan')
    mount(Lower, 'local index', 133)
    const present = await observe('present', 'local index')
    const incumbent = inspect(checkpoints.present, 'local index')
    mount(Higher, 'preferred index', 134)
    const preferred = await observe('preferred', 'preferred index')
    const chosen = inspect(checkpoints.preferred, 'preferred index')
    mount(Higher, 'other preferred index', 135)
    const tied = await observe('tied', 'scan')
    const epochs = [missing, present, preferred, tied]
    const parentBegins = beginEvents(
      trace,
      epochs.map(({ parent }) => parent),
    )
    const begins = beginEvents(
      trace,
      epochs.map(({ child }) => child),
    )
    assert.ok(parentBegins.every(({ instance }) => instance === parentBegins[0].instance))
    assert.equal(new Set(parentBegins.map(({ generation }) => generation)).size, epochs.length)
    assert.equal(new Set(begins.map(({ instance }) => instance)).size, epochs.length)
    const routes = parentBegins[0].view[0]
    const [searchService] = parentBegins[1].view[1]
    const views = [null, incumbent, chosen, null].map((provider) =>
      provider ? [routes, [searchService, provider.generation]] : [routes],
    )
    assert.deepEqual(
      parentBegins.map(({ view }) => view),
      views,
    )
    const [privateService] = begins[0].view[1]
    assert.deepEqual(
      begins.map(({ view }) => view),
      views.map(([required, ...selected], index) => [
        required,
        [privateService, parentBegins[index].generation],
        ...selected,
      ]),
    )
    const parentBody = checkFixedBody(trace, parentBegins)
    const body = checkFixedBody(trace, begins)
    await unmount(root)
    assert.deepEqual(await get(section, needle), absent)
    await close()
    const retired = checkpoint('retired', absent)
    assert.deepEqual(retired.instances, [])
    assert.deepEqual(
      trace
        .filter(({ kind }) => kind === 'spawn')
        .map(({ generation, instance, slot }) => [generation, instance, slot]),
      begins.map(({ instance }, index) => [parentBegins[index].generation, instance, 0]),
    )
    return {
      trace,
      checkpoints,
      begins,
      parentBegins,
      body,
      parentBody,
      searchService,
      privateService,
      routes,
    }
  } finally {
    await close()
  }
}
