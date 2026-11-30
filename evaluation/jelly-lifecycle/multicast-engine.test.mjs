import assert from 'node:assert/strict'
import { createHash } from 'node:crypto'
import { mkdir, mkdtemp, rm, writeFile } from 'node:fs/promises'
import { tmpdir } from 'node:os'
import { join } from 'node:path'
import { test } from 'node:test'
import { inspectJellyProject } from '../../packages/eslint-plugin-cordis/lib/analyzer/index.js'
import { analyzeJelly } from '../../packages/eslint-plugin-cordis/lib/analyzer/jelly-engine.js'

const engineDir = process.env.CORDIS_JELLY_ROOT

test(
  'multicast seeds propagate a payload and cannot certify an imitation of Cordis',
  { skip: !engineDir && 'Set CORDIS_JELLY_ROOT to run the pinned Jelly bridge' },
  async (context) => {
    const baseDir = await mkdtemp(join(tmpdir(), 'cordis-jelly-multicast-engine-'))
    context.after(() => rm(baseDir, { recursive: true, force: true }))
    const file = join(baseDir, 'imitation.mjs')
    const projectConfig = join(baseDir, 'tsconfig.json')
    const external = join(baseDir, 'node_modules', 'opaque-context')
    await mkdir(external, { recursive: true })
    await writeFile(
      join(external, 'package.json'),
      JSON.stringify({ name: 'opaque-context', type: 'module', main: 'index.mjs' }),
    )
    await writeFile(join(external, 'index.mjs'), 'export const context = {}')
    const service = "defineService('events', { created: multicast() })"
    const decoy = "defineService('events', { created: multicast(), unrelated: true })"
    const payload = 'function note() {}'
    const self = 'scope.self(Events)'
    const dispatch = self + '.created(note)'
    const providerEntry = '(scope) => ' + dispatch
    const implementation = 'startup.implement(' + providerEntry + ')'
    const provision = 'startup.provide(Events, { publish: ' + implementation + ' })'
    const startupEntry = '(startup) => ' + provision
    const startup = 'ctx.start(' + startupEntry + ')'
    const providerActivation = '(ctx) => ' + startup
    const provider = 'defineComponent({ exports: [Events] }, ' + providerActivation + ')'
    const use = 'ctx.use(Events)'
    const payloadCall = 'data()'
    const child = '() => 42'
    const fork = 'scope.withScope(' + child + ')'
    const listener = '(data, scope) => { ' + payloadCall + '; return ' + fork + ' }'
    const registration = use + '.created(' + listener + ')'
    const activation = '(ctx) => ' + registration
    const observer = 'defineComponent({ requires: [Events] }, ' + activation + ')'
    const source = [
      "import { context } from 'opaque-context'",
      'const defineService = () => ({})',
      'const defineComponent = (_, activate) => activate(context)',
      'const multicast = () => ({})',
      'const Events = ' + service,
      'const Decoy = ' + decoy,
      payload,
      'export const Provider = ' + provider,
      'export const Observer = ' + observer,
      'export { Decoy }',
    ].join('\n')
    await writeFile(file, source)
    await writeFile(
      projectConfig,
      JSON.stringify({
        compilerOptions: { allowJs: true, noEmit: true, module: 'NodeNext' },
        files: [file],
      }),
    )
    const sha256 = createHash('sha256').update(source).digest('hex')
    function span(text) {
      const start = source.indexOf(text)
      assert.ok(start >= 0 && start === source.lastIndexOf(text), text)
      return { file, start, end: start + text.length, sha256 }
    }
    const flow = {
      site: span(dispatch),
      self: span(self),
      service: span(service),
      definition: span(service),
      member: 'created',
      provider: {
        component: span(provider),
        activation: span(providerActivation),
        startup: span(startup),
        startupEntry: span(startupEntry),
        provision: span(provision),
        implementation: span(implementation),
        entry: span(providerEntry),
        member: 'publish',
      },
      registrations: [
        {
          component: span(observer),
          activation: span(activation),
          site: span(registration),
          entry: span(listener),
          use: span(use),
        },
      ],
    }
    const request = {
      engineDir,
      baseDir,
      projectConfig,
      entries: [file],
      ignoreDependencies: true,
      queries: [flow.site, span(registration), span(implementation), span(payloadCall), span(fork)],
    }
    const raw = await analyzeJelly(request)
    const seeded = await analyzeJelly({ ...request, multicastFlows: [flow] })
    assert.equal(seeded.diagnostics.incomplete, false)
    assert.deepEqual(seeded.raw, raw.raw)
    assert.deepEqual(
      raw.raw[0].targets.map(({ start }) => start),
      [span(payload).start],
    )
    assert.deepEqual(
      raw.raw[1].targets.map(({ start }) => start),
      [span(listener).start],
    )
    assert.equal(seeded.multicastDeliveries[0].status, 'flowed')
    assert.equal(seeded.multicastDeliveries[0].registrations[0].status, 'flowed')
    assert.equal(seeded.multicastDeliveries[0].registrations[0].deliveryStatus, 'flowed')
    const [route, observedRegistration, observedImplementation, calledPayload, scopedChild] =
      seeded.augmented
    assert.deepEqual(
      route.targets.map(({ start }) => start).sort((left, right) => left - right),
      [span(payload).start, span(listener).start],
    )
    assert.deepEqual(
      calledPayload.targets.map(({ start }) => start),
      [span(payload).start],
    )
    assert.deepEqual(
      scopedChild.targets.map(({ start }) => start),
      [span(child).start],
    )
    assert.deepEqual(observedRegistration, raw.raw[1])
    assert.deepEqual(observedImplementation, raw.raw[2])
    assert.deepEqual(
      seeded.modeledCalls.map(({ kind }) => kind),
      ['multicast-dispatch', 'with-scope'],
    )

    const decoyFlow = { ...flow, service: span(decoy), definition: span(decoy) }
    const substituted = await analyzeJelly({ ...request, multicastFlows: [decoyFlow] })
    assert.deepEqual(substituted.raw, raw.raw)
    assert.equal(substituted.multicastDeliveries[0].status, 'open')
    assert.equal(substituted.multicastDeliveries[0].registrations[0].deliveryStatus, 'open')
    assert.deepEqual(substituted.modeledCalls, [])

    const authenticated = await inspectJellyProject(projectConfig, {
      engineDir,
      baseDir,
      entry: file,
      multicast: true,
    })
    assert.deepEqual(authenticated.multicast, [])
    assert.deepEqual(authenticated.engine.multicastDeliveries, [])
    assert.ok(!authenticated.engine.modeledCalls.some(({ kind }) => kind === 'multicast-dispatch'))
  },
)
