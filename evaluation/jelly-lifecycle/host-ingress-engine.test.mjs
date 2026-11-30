import assert from 'node:assert/strict'
import { existsSync } from 'node:fs'
import { mkdtemp, readFile, rm, writeFile } from 'node:fs/promises'
import { tmpdir } from 'node:os'
import { join } from 'node:path'
import { test } from 'node:test'
import { fileURLToPath } from 'node:url'
import { analyzeJelly } from '../../packages/eslint-plugin-cordis/lib/analyzer/jelly-engine.js'
import { inspectJellyProject } from '../../packages/eslint-plugin-cordis/lib/analyzer/jelly-project.js'

const engineDir = process.env.CORDIS_JELLY_ROOT
const source = `
const runtimeActual = {}
const router = {}
function capture(runtime) { return runtime }
function forward(binding) {
  return (input, execution) => binding.invoke(input, execution.signal)
}
function anotherFactory(runtime) { return runtime }
function defineComponent(meta, activation) {}
function payload() {}
function poison() {}
function result() {}
function nested() {}
function handler(input, scope) {
  input.read()
  scope.read()
  scope.withScope(nested)
  return result
}
function unrelated() {}
function activation(ctx) {
  router.run('key', handler)
  router.run('another', handler)
}
const component = defineComponent({}, activation)
const captured = capture(runtimeActual)
const adapter = forward(captured)
const response = adapter({ read: payload }, { signal: { read: poison } })
response()
`

test(
  'host dispatch seeds only the exact registered handler input and a managed scope',
  { skip: !engineDir && 'Set CORDIS_JELLY_ROOT to run the pinned Jelly bridge' },
  async () => {
    const baseDir = await mkdtemp(join(tmpdir(), 'cordis-jelly-host-ingress-'))
    try {
      const file = join(baseDir, 'host.mjs')
      await writeFile(file, source)
      const span = (text) => {
        const start = source.indexOf(text)
        assert.ok(start >= 0 && start === source.lastIndexOf(text), text)
        return { file, start, end: start + text.length }
      }
      const body = (name, next) => span(source.slice(source.indexOf(name), source.indexOf(next)))
      const flow = {
        site: span('binding.invoke(input, execution.signal)'),
        capture: {
          site: span('capture(runtimeActual)'),
          entry: span('function capture(runtime) { return runtime }'),
        },
        adapter: {
          site: span('forward(captured)'),
          entry: body('function forward(binding)', '\nfunction anotherFactory'),
        },
        registration: {
          site: span("router.run('key', handler)"),
          component: span('defineComponent({}, activation)'),
          activation: body('function activation(ctx)', '\nconst component'),
          entry: body('function handler(input, scope)', '\nfunction unrelated'),
          handlerIndex: 1,
          scopeIndex: 1,
        },
      }
      const otherRegistration = span("router.run('another', handler)")
      const payload = span('function payload() {}')
      const nested = span('function nested() {}')
      const compact = (targets) => targets.map(({ start, end }) => [start, end])
      const coords = ({ start, end }) => [[start, end]]
      const request = {
        engineDir,
        baseDir,
        entries: [file],
        queries: [flow.site, span('input.read()'), span('scope.read()'), span('response()')],
      }
      const report = await analyzeJelly({
        ...request,
        hostIngressFlows: [
          flow,
          flow,
          { ...flow, registration: { ...flow.registration, site: otherRegistration } },
        ],
      })
      assert.equal(report.diagnostics.incomplete, false)
      assert.deepEqual(report.unresolved, [])
      assert.deepEqual(
        report.raw.slice(0, 4).map(({ targets }) => compact(targets)),
        [[], [], [], []],
      )
      assert.deepEqual(
        report.augmented.slice(0, 4).map(({ targets }) => compact(targets)),
        [coords(flow.registration.entry), coords(payload), [], []],
      )
      assert.deepEqual(
        report.modeledCalls
          .filter(({ kind }) => kind === 'host-ingress-callback')
          .map(({ entry, registration }) => [entry.start, registration.start])
          .sort((left, right) => left[1] - right[1]),
        [
          [flow.registration.entry.start, flow.registration.site.start],
          [flow.registration.entry.start, otherRegistration.start],
        ],
      )
      assert.ok(
        report.modeledCalls.some(
          ({ kind, entry }) => kind === 'with-scope' && entry.start === nested.start,
        ),
      )

      const controls = [
        {
          ...flow,
          capture: {
            ...flow.capture,
            entry: span('function anotherFactory(runtime) { return runtime }'),
          },
        },
        {
          ...flow,
          registration: { ...flow.registration, entry: span('function unrelated() {}') },
        },
      ]
      for (const control of controls) {
        const result = await analyzeJelly({ ...request, hostIngressFlows: [control] })
        assert.equal(result.diagnostics.incomplete, false)
        assert.deepEqual(result.modeledCalls, [])
        assert.equal(result.unresolved.length, 1)
        assert.deepEqual(
          result.augmented.slice(0, 4).map(({ targets }) => targets),
          [[], [], [], []],
        )
      }
    } finally {
      await rm(baseDir, { recursive: true, force: true })
    }
  },
)

const repository = fileURLToPath(new URL('../../', import.meta.url))
const fixture = join(repository, 'examples/dsh-free-search-settings/fixture')
const dshInstalled = existsSync(join(fixture, 'node_modules/@deepseek-ai/dsh-tools/package.json'))

test(
  'pinned Jelly adds the managed tool delivery missing from the real DSH graph',
  {
    skip:
      (!engineDir && 'Set CORDIS_JELLY_ROOT to run the pinned Jelly bridge') ||
      (!dshInstalled && 'Install the pinned DSH fixture packages'),
  },
  async () => {
    const report = await inspectJellyProject(join(fixture, 'tsconfig.tool-ingress.json'), {
      engineDir,
      baseDir: repository,
      entry: join(fixture, 'managed-tool-ingress-evidence.mjs'),
    })
    assert.equal(report.engine.diagnostics.incomplete, false)
    assert.equal(report.hostForwardings.length, 2)
    const [old, replacement] = report.hostForwardings
    for (const row of [old, replacement]) {
      assert.deepEqual(row.candidates, { capture: 'exact', adapter: 'exact' })
      assert.equal(row.forwarding.status, 'forwarded')
      assert.equal(row.deliveries.length, 1)
      assert.equal(row.deliveries[0].candidate, 'modeled')
      for (const property of Object.values(row.boundary)) assert.equal(property, 'unknown')
      assert.equal(row.verdict, 'unknown')
    }
    assert.deepEqual(old.deliveries, replacement.deliveries)
    const edges = report.engine.modeledCalls.filter(({ kind }) => kind === 'host-ingress-callback')
    assert.equal(edges.length, 1)
    const [edge] = edges
    assert.deepEqual(edge.entry, old.deliveries[0].handler)
    assert.deepEqual(edge.registration, old.deliveries[0].registration)
    const key = ({ file, start, end }) => JSON.stringify([file, start, end])
    const raw = report.engine.raw.find(({ site }) => key(site) === key(edge.site))
    const augmented = report.engine.augmented.find(({ site }) => key(site) === key(edge.site))
    assert.ok(!raw.targets.some((target) => key(target) === key(edge.entry)))
    assert.ok(augmented.targets.some((target) => key(target) === key(edge.entry)))
    const authored = await readFile(edge.entry.file, 'utf8')
    assert.match(
      authored.slice(edge.registration.start, edge.registration.end),
      /^ctx\.use\(ToolRoute\)\.run\(/,
    )
    assert.match(
      authored.slice(edge.entry.start, edge.entry.end),
      /config\.entered\?\.\(config\.label, input\)/,
    )
  },
)
