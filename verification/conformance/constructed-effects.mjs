import assert from 'node:assert/strict'
import { fileURLToPath } from 'node:url'
import { recordScenario, replay } from './runtime.mjs'

function recordedProgram(api) {
  const routes = api.defineRenderService('routes', { register: (slot, value) => ({ slot, value }) })
  const flags = api.defineRenderService('flags', { mark: (value) => ({ slot: 'search', value }) })
  const { defineComponent, elaboratePlan } = api.createComponentAuthoring({ routes, flags })
  const host = defineComponent({ provides: ['routes'] }, (ctx) =>
    ctx.provide('routes', { fallback: true }),
  )
  const feature = defineComponent({ provides: ['flags'] }, (ctx) => ctx.provide('flags'))
  const child = defineComponent({ requires: ['routes'] }, (ctx) =>
    ctx.use('routes').register('/child', true),
  )
  const plugin = defineComponent({ requires: ['routes'], optional: ['flags'] }, (ctx, { pages }) => {
    const registry = ctx.use('routes')
    for (const page of pages) registry.register(page, true)
    const search = ctx.optional('flags')
    if (search) search.mark(true)
    registry.register('/search', search ? 'global' : 'local')
    ctx.spawn('child')
  })
  const broken = defineComponent({ requires: ['routes'] }, (ctx) => {
    ctx.use('routes').register('/partial', true)
    ctx.fail()
  })
  return elaboratePlan(
    { components: { host, feature, child, plugin, broken }, config: { pages: ['/docs'] } },
    { trust: 'execute-render-callbacks' },
  )
}

export function verifyConstructedEffects(api, run) {
  const admittedPlan = recordedProgram(api)
  const trace = recordScenario(api, {
    name: 'authored effects with presence, spawn, and rollback',
    admittedPlan,
    model: 'optional',
    script({ install, dispose, settle, runtime }) {
      install('host')
      const plugin = install('plugin')
      settle(0)
      assert.deepEqual(runtime.read('routes', '/search'), { kind: 'value', value: 'local' })
      assert.deepEqual(runtime.read('routes', '/child'), { kind: 'value', value: true })

      const feature = install('feature')
      settle(1)
      assert.deepEqual(runtime.read('routes', '/search'), { kind: 'value', value: 'global' })
      assert.deepEqual(runtime.read('flags', 'search'), { kind: 'value', value: true })

      const broken = install('broken')
      settle(2)
      assert.equal(runtime.inspect().fibers.find(({ id }) => id === broken).failure, 'user')
      assert.deepEqual(runtime.read('routes', '/partial'), { kind: 'absent' })

      dispose(feature)
      settle(3)
      assert.deepEqual(runtime.read('routes', '/search'), { kind: 'value', value: 'local' })

      dispose(plugin)
      settle(4)
      assert.deepEqual(runtime.read('routes', '/docs'), { kind: 'absent' })
      assert.deepEqual(runtime.read('routes', '/child'), { kind: 'absent' })
      assert.deepEqual(runtime.read('routes', 'fallback'), { kind: 'value', value: true })
    },
  })
  const states = replay(run, trace)

  const refusals = [
    ['-', '0', ['put 0 0 0 0', 'provide 0 -']],
    ['-', '0', ['provide 0 -', 'provide 0 -']],
    ['-', '0', []],
    ['-', '-', ['provide 0 -']],
    ['0', '-', ['fail', 'put 0 0 0 0']],
  ]
  for (const [required, provided, program] of refusals) {
    const component = ['component', 0, required, '-', provided, 0, program.length, 0].join(' ')
    const raw = ['keys 0', component, ...program, 'new', ''].join('\n')
    assert.throws(
      () => run(raw),
      /linear program violates declared access, provision, or failure order/,
    )
  }
  console.log(
    `Rocq recorded effects: ${states} matching authored states and ${refusals.length} rejected declarations.`,
  )
}

export function verifyCompiledEffects(api, compileProject, run) {
  const example = (name) => fileURLToPath(new URL('../../examples/basic/' + name, import.meta.url))
  const result = compileProject(example('tsconfig.certified.json'), {
    entry: example('certified.ts'),
    exportName: 'sitePlan',
  })
  assert.equal(result.verdict, 'admitted', JSON.stringify(result.diagnostics))
  const trace = recordScenario(api, {
    name: 'TypeScript source compiler with optional presence',
    plan: result.plan,
    model: 'optional',
    script({ install, dispose, settle, runtime }) {
      const expectStatus = (path, status) => {
        const result = runtime.read('routes', path)
        assert.deepEqual([result.kind, result.value?.status], ['value', status])
      }
      install('web')
      const extension = install('extension')
      settle(0)
      expectStatus('/ready', 'ready')
      expectStatus('/search', 'local lookup')

      const search = install('searchProvider')
      settle(1)
      expectStatus('/search', 'search enabled')
      assert.deepEqual(runtime.read('search', 'queryable'), { kind: 'value', value: 'available' })

      dispose(search)
      settle(2)
      expectStatus('/search', 'local lookup')

      dispose(extension)
      settle(3)
      assert.deepEqual(runtime.read('routes', '/search'), { kind: 'absent' })
      assert.deepEqual(runtime.read('routes', '/ready'), { kind: 'absent' })
    },
  })
  const states = replay(run, trace)
  console.log(`Rocq source-compiled effects: ${states} matching states.`)
}
