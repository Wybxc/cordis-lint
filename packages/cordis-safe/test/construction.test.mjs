import assert from 'node:assert/strict'
import { test } from 'node:test'
import {
  componentsOf,
  createComponentAuthoring,
  createScopedComponentAuthoring,
  createScopedRuntime,
  defineRenderService,
} from 'cordis-safe'

const trust = { trust: 'execute-render-callbacks' }
const menu = defineRenderService('menu', {
  register: (name, value) => ({ slot: name, value }),
})
const search = defineRenderService('search', {})

test('rendering is explicit and its capabilities close over detached configuration', () => {
  const { defineComponent, elaboratePlan } = createComponentAuthoring({ menu, search })
  let escaped
  let renders = 0
  const component = defineComponent({ requires: ['menu'], optional: ['search'] }, (ctx, config) => {
    renders++
    assert.ok(Object.isFrozen(config) && Object.isFrozen(config.items))
    escaped = ctx.use('menu')
    escaped.register('links', config.items)
    if (ctx.optional('search')) escaped.register('search', '/search')
  })
  const config = { items: ['home'] }
  const input = { config, components: { component } }
  assert.equal(renders, 0)
  assert.throws(() => elaboratePlan(input), /Explicit trust/)
  assert.equal(renders, 0)
  const plan = elaboratePlan(input, trust)
  assert.equal(renders, 2)
  assert.throws(() => escaped.register('stale', '/stale'), /closed/)
  config.items.push('changed')
  const declaration = componentsOf(plan).component
  assert.deepEqual(declaration.program[0].value, ['home'])
  assert.deepEqual(declaration.variants[0].when, ['search'])
  assert.equal(declaration.variants[0].program[1].slot, 'search')
})

test('projection budgets are enforced before rendering and instruction refusal survives a catch', () => {
  const { defineComponent, elaboratePlan } = createComponentAuthoring(
    { menu, search },
    { maxProjections: 1, maxInstructions: 1 },
  )
  let renders = 0
  const conditional = defineComponent({ optional: ['search'] }, () => {
    renders++
  })
  assert.throws(
    () => elaboratePlan({ config: null, components: { conditional } }, trust),
    /budget of 1 render projections/,
  )
  assert.equal(renders, 0)

  const overflow = defineComponent({ requires: ['menu'] }, (ctx) => {
    const links = ctx.use('menu')
    links.register('first', '/first')
    assert.throws(() => links.register('second', '/second'), /at most 1 instructions/)
  })
  assert.throws(
    () => elaboratePlan({ config: null, components: { overflow } }, trust),
    /at most 1 instructions/,
  )
})

test('scoped authoring records provision, startup and reaction capabilities against one snapshot', () => {
  const cache = defineRenderService('cache', { set: (slot, value) => ({ slot, value }) })
  const { defineComponent, elaboratePlan } = createScopedComponentAuthoring({ menu, cache })
  const declaration = { exports: { menu: 7 } }
  const provider = defineComponent(declaration, (ctx) => ctx.provide('menu'))
  const parent = defineComponent(
    {
      requires: [{ kind: 'global', key: 'menu' }],
      private: ['cache'],
      reactions: { opened: 'worker' },
    },
    (ctx) => {
      ctx.provide('cache')
      ctx.spawn('worker')
    },
  )
  declaration.exports.menu = 1
  let escaped
  let renders = 0
  const worker = defineComponent(
    {
      requires: [
        { kind: 'global', key: 'menu' },
        { kind: 'local', key: 'cache' },
      ],
    },
    (ctx, config) => {
      renders++
      assert.ok(Object.isFrozen(config))
      assert.equal(ctx.optional, undefined)
      assert.equal(ctx.acquire, undefined)
      ctx.use('cache').set('private', config.path)
      escaped = ctx.use('menu')
      escaped.register('public', config.path)
    },
  )
  const config = { path: '/ready' }
  const input = { roots: ['provider', 'parent'], config, components: { provider, parent, worker } }
  assert.throws(() => elaboratePlan(input), /Explicit trust/)
  assert.throws(() => elaboratePlan({ ...input, roots: ['missing'] }, trust), /Unknown root/)
  assert.equal(renders, 0)

  const plan = elaboratePlan(input, trust)
  assert.equal(renders, 1)
  assert.throws(() => escaped.register('stale', '/stale'), /closed/)
  config.path = '/changed'
  const runtime = createScopedRuntime(plan)
  const exporter = runtime.install('provider')
  const root = runtime.install('parent')
  runtime.settle()
  const selection = runtime.selectExport('menu')
  assert.deepEqual(selection, { kind: 'selected', fiber: exporter, priority: 7 })
  assert.deepEqual(runtime.read('menu', 'public'), { kind: 'value', value: '/ready' })
  const privateBinding = runtime.inspect().bindings.find(({ name }) => name === 'cache')
  assert.equal(privateBinding.entries[0].value, '/ready')
  const reaction = runtime.react(root, 'opened')
  runtime.settle()
  assert.equal(runtime.inspect().fibers.find(({ id }) => id === reaction).status, 'active')
  runtime.dispose(root)
  runtime.dispose(exporter)
  runtime.settle()
  assert.deepEqual(runtime.inspect().fibers, [])
  assert.deepEqual(runtime.inspect().bindings, [])
})

test('scoped authoring shares render budgets and enforces scoped admission', () => {
  const { defineComponent, elaboratePlan } = createScopedComponentAuthoring(
    { menu },
    { maxProjections: 1, maxInstructions: 1 },
  )
  let renders = 0
  const component = defineComponent({ exports: { menu: 1 } }, () => {
    renders++
  })
  assert.throws(
    () =>
      elaboratePlan(
        { roots: ['first'], config: null, components: { first: component, second: component } },
        trust,
      ),
    /budget of 1 render projections/,
  )
  assert.equal(renders, 0)
  assert.throws(
    () => elaboratePlan({ roots: ['component'], config: null, components: { component } }, trust),
    /Successful startup must provide menu/,
  )
  const overflows = defineComponent({ exports: { menu: 1 } }, (ctx) => {
    ctx.provide('menu')
    assert.throws(() => ctx.use('menu').register('path', '/ready'), /at most 1 instructions/)
  })
  assert.throws(
    () => elaboratePlan({ roots: ['overflows'], config: null, components: { overflows } }, trust),
    /at most 1 instructions/,
  )
})
