import assert from 'node:assert/strict'
import { test } from 'node:test'
import {
  callback,
  createLifecycleRuntime,
  createRuntime,
  defineComponent,
  definePlan,
  defineProtocol,
  multicast,
} from 'cordis-safe'

const index = 'desktop.index'
const web = 'webServer'
const entry = 'widget-entry'
const event = 'index-inject'
const absent = { kind: 'absent' }
const listed = { kind: 'value', value: 'widget' }

const plan = definePlan({
  components: {
    index: {
      requires: [],
      provides: [index],
      program: [{ op: 'provide', key: index, initial: { builtIn: 'desktop' } }],
    },
    webServer: {
      requires: [],
      provides: [web],
      program: [{ op: 'provide', key: web, initial: { status: 'running' } }],
    },
    widget: {
      requires: [index],
      provides: [],
      program: [],
      reactions: { [event]: 'inject' },
    },
    inject: {
      requires: [index],
      provides: [],
      program: [{ op: 'put', key: index, slot: entry, value: 'widget' }],
    },
  },
})

test('the index dispatch contributes one owned entry with or without webServer', () => {
  const runtime = createRuntime(plan)
  runtime.install('index')
  const webServer = runtime.install('webServer')
  const widget = runtime.install('widget')
  runtime.settle()
  const indexBinding = () => runtime.inspect().bindings.find((binding) => binding.key === index)
  const entries = () => indexBinding().entries.filter((item) => item.slot === entry)
  const initialProvision = indexBinding().provision
  assert.deepEqual(runtime.read(web, 'status'), { kind: 'value', value: 'running' })
  assert.deepEqual(runtime.read(index, entry), absent)

  const first = runtime.react(widget, event)
  const dispatched = runtime.settle()
  assert.ok(dispatched.some(({ label, event }) => label.fiber === first && event.kind === 'put'))
  assert.deepEqual(runtime.read(index, entry), listed)
  const [registered] = entries()
  const counts = [entries().length]

  runtime.dispose(widget)
  const undone = runtime.settle()
  assert.ok(
    undone.some(
      ({ label, event }) =>
        label.fiber === first &&
        event.kind === 'undo' &&
        event.action.kind === 'put' &&
        event.action.token === registered.token &&
        event.action.provision === initialProvision,
    ),
  )
  assert.deepEqual(runtime.read(index, entry), absent)
  counts.push(entries().length)

  runtime.dispose(webServer)
  runtime.settle()
  assert.deepEqual(runtime.read(web, 'status'), absent)
  assert.equal(
    runtime.snapshot().services.some((service) => service.key === web),
    false,
  )
  assert.equal(indexBinding().provision, initialProvision)

  const replacement = runtime.install('widget')
  runtime.settle()
  const second = runtime.react(replacement, event)
  const dispatchedWithoutWeb = runtime.settle()
  assert.ok(
    dispatchedWithoutWeb.some(({ label, event }) => label.fiber === second && event.kind === 'put'),
  )
  assert.deepEqual(runtime.read(index, entry), listed)
  assert.notEqual(entries()[0].token, registered.token)
  counts.push(entries().length)
  assert.deepEqual(counts, [1, 0, 1])

  runtime.dispose(second)
  runtime.settle()
  assert.deepEqual(runtime.read(index, entry), absent)
  assert.deepEqual(runtime.read(index, 'builtIn'), { kind: 'value', value: 'desktop' })
  assert.equal(runtime.snapshot().fibers.find((fiber) => fiber.id === replacement)?.status, 'active')
})

/** @typedef {{ name: 'desktop' | 'widget', target: string }} IndexRow */
/** @typedef {{ append(row: IndexRow): void }} IndexAssembly */

test('P4 direct index assemblies receive one widget row per emission without webServer', async () => {
  /** @type {import('cordis-safe').MulticastDescriptor<IndexAssembly>} */
  const inject = multicast()
  /** @type {import('cordis-safe').CallbackDescriptor<[], undefined, string>} */
  const status = callback()
  const IndexEvents = defineProtocol('desktop index', { inject })
  const HttpRoutes = defineProtocol(web, { status })
  /** @type {IndexRow} */
  const desktop = { name: 'desktop', target: '/home' }
  const Index = defineComponent({ name: index, exports: [IndexEvents] }, (ctx) => {
    ctx.provide(IndexEvents)
  })
  const BuiltIn = defineComponent({ name: 'builtin entry', requires: [IndexEvents] }, (ctx) => {
    ctx.use(IndexEvents).inject(({ append }) => append(desktop))
  })
  const WebServer = defineComponent({ name: web, exports: [HttpRoutes] }, (ctx) => {
    ctx.provide(HttpRoutes)
    ctx.use(HttpRoutes).status(() => 'running')
  })
  const Widget = defineComponent(
    { name: 'desktop widget', requires: [IndexEvents] },
    (ctx, /** @type {string} */ target) => {
      ctx.use(IndexEvents).inject(({ append }) => append({ name: 'widget', target }))
    },
  )

  const runtime = createLifecycleRuntime({ roots: [Index, BuiltIn, WebServer, Widget] })
  const indexProvider = runtime.install(Index, undefined)
  const builtin = runtime.install(BuiltIn, undefined)
  const webServer = runtime.install(WebServer, undefined)
  const first = runtime.install(Widget, '/first-widget')
  await runtime.settle()

  const indexGeneration = () =>
    runtime.inspect().instances.find(({ component }) => component === index)?.generation
  const generation = indexGeneration()
  assert.ok(generation !== undefined)
  const http = runtime.bind(HttpRoutes)
  const indexHost = runtime.bind(IndexEvents)
  async function assemble() {
    /** @type {IndexRow[]} */
    const rows = []
    const delivery = await indexHost.inject({
      append: (row) => {
        rows.push(row)
      },
    })
    assert.deepEqual(delivery, { kind: 'delivered', fulfilled: rows.length, rejected: [] })
    assert.equal(indexGeneration(), generation)
    return rows.sort((left, right) => left.name.localeCompare(right.name))
  }

  assert.deepEqual(await http.status(undefined), { kind: 'value', value: 'running' })
  const mounted = await assemble()
  assert.deepEqual(mounted, [desktop, { name: 'widget', target: '/first-widget' }])
  assert.deepEqual(await assemble(), mounted)

  await runtime.dispose(first)
  const unloaded = await assemble()
  assert.deepEqual(unloaded, [desktop])
  await runtime.dispose(webServer)
  assert.deepEqual(await http.status(undefined), absent)
  assert.deepEqual(await assemble(), unloaded)

  const replacement = runtime.install(Widget, '/replacement-widget')
  await runtime.settle()
  assert.deepEqual(await http.status(undefined), absent)
  const withoutWeb = await assemble()
  assert.deepEqual(withoutWeb, [desktop, { name: 'widget', target: '/replacement-widget' }])
  assert.deepEqual(await assemble(), withoutWeb)
  assert.deepEqual(
    [mounted, unloaded, withoutWeb].map((rows) => rows.filter(({ name }) => name === 'widget').length),
    [1, 0, 1],
  )

  await runtime.dispose(replacement)
  assert.deepEqual(await assemble(), [desktop])
  await runtime.dispose(builtin)
  assert.deepEqual(await indexHost.inject({ append() {} }), absent)
  assert.equal(indexGeneration(), generation)
  await runtime.dispose(indexProvider)
})
