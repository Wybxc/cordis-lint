import assert from 'node:assert/strict'
import { test } from 'node:test'
import { componentsOf, createComponentAuthoring, defineService } from 'cordis-safe'

const trust = { trust: 'execute-render-callbacks' }
const menu = defineService('menu', {
  register: (name, value) => ({ slot: name, value }),
})
const search = defineService('search', {})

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
