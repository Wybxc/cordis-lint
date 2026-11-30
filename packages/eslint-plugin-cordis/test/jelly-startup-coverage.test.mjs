import assert from 'node:assert/strict'
import { mkdtempSync, readFileSync, rmSync, writeFileSync } from 'node:fs'
import { dirname, join } from 'node:path'
import { test } from 'node:test'
import { fileURLToPath } from 'node:url'
import ts from 'typescript'
import { auditJellyCoverageFacts } from '../lib/analyzer/jelly-coverage.js'
import { inspectStartupCoverage, refineStartups } from '../lib/analyzer/jelly-startup-coverage.js'

const fixture = `
import { defineComponent, defineService, operation } from 'cordis-safe'

const Notes = defineService('notes', { read: operation<() => number>() })
const Other = defineService('other', { read: operation<() => number>() })
defineComponent({ name: 'database', exports: [Notes] }, ctx => {
  function release({ n }: { n: number }) { void n }
  ctx.start(async startup => {
    const lease = await startup.acquire({
      async acquire() {
        const lease = { n: 1 }
        try { return lease } catch (error) { release(lease); throw error }
      },
      release,
    })
    startup.provide(Notes, { read: () => lease.n })
  })
})
`

function analyze(context, input) {
  const directory = mkdtempSync(join(fileURLToPath(new URL('.', import.meta.url)), '.jelly-startup-'))
  context.after(() => rmSync(directory, { recursive: true, force: true }))
  const file = join(directory, 'startup.ts')
  writeFileSync(file, input)
  const program = ts.createProgram([file], {
    module: ts.ModuleKind.NodeNext,
    target: ts.ScriptTarget.ES2022,
    strict: true,
    types: ['node'],
  })
  assert.deepEqual(
    ts.getPreEmitDiagnostics(program).map(({ messageText }) => messageText),
    [],
  )
  return inspectStartupCoverage(program)
}

test('startup source coverage binds the direct task, private lease and exact declared provision', (context) => {
  const { demands, startups, flows } = analyze(context, fixture)
  assert.equal(startups.length, 1)
  assert.equal(flows.length, 1)
  const [flow] = flows
  const [driver] = flow.drivers
  assert.deepEqual(
    demands.map(({ relation }) => relation),
    ['startup-task', 'startup-acquire', 'startup-release', 'startup-provision'],
  )
  assert.deepEqual(demands[0].callers, [flow.component, flow.activation])
  assert.deepEqual(demands[1].callers, [flow.site, flow.entry])
  assert.deepEqual(demands[2].callers, [flow.site, flow.entry, driver.acquire])
  assert.deepEqual(demands[3].callers, [flow.site, flow.entry])
  assert.equal(flow.entry.start, fixture.indexOf('async startup'))
  assert.equal(driver.acquire.start, fixture.indexOf('async acquire'))
  assert.equal(driver.release.start, fixture.indexOf('function release'))
  assert.equal(driver.lease.start, fixture.indexOf('{ n: 1 }'))
  assert.equal(flow.provisions[0].service.start, fixture.indexOf("defineService('notes'"))

  const audit = auditJellyCoverageFacts(demands, demands)
  const [verified] = refineStartups(startups, audit)
  assert.equal(verified.verdict, 'verified')
  assert.equal(verified.conditionalOn, 'runtime-admits-exact-startup')
  assert.deepEqual(verified.assumptions, [
    'exact-cordis-api',
    'non-thenable-fresh-startup-lease',
    'standard-promise-semantics',
  ])
  for (const missing of demands) {
    const without = demands.filter((demand) => demand !== missing)
    const [result] = refineStartups(startups, auditJellyCoverageFacts(demands, without))
    assert.equal(result.verdict, 'unknown')
    assert.equal(result.missing, missing.relation)
  }
  const [swapped] = refineStartups(
    startups,
    auditJellyCoverageFacts(
      demands,
      demands.map((fact) =>
        fact.relation === 'startup-release'
          ? { ...fact, evidence: { ...fact.evidence, lease: flow.entry } }
          : fact,
      ),
    ),
  )
  assert.equal(swapped.verdict, 'unknown')
  assert.equal(swapped.missing, 'startup-release')
  const [incomplete] = refineStartups(startups, auditJellyCoverageFacts(demands, demands, true))
  assert.equal(incomplete.verdict, 'unknown')
  assert.equal(incomplete.missing, 'startup-task')
  const [empty] = refineStartups([{ ...startups[0], demands: [] }], audit)
  assert.equal(empty.verdict, 'unknown')
  assert.equal(empty.missing, 'source')
})

test('startup source coverage authenticates the real Notebook SQLite lease and Notes provision', () => {
  const root = fileURLToPath(new URL('../../../', import.meta.url))
  const configFile = join(root, 'examples/lifecycle-effects/tsconfig.json')
  const app = join(dirname(configFile), 'app.ts')
  const { config } = ts.readConfigFile(configFile, ts.sys.readFile)
  const parsed = ts.parseJsonConfigFileContent(config, ts.sys, dirname(configFile))
  const program = ts.createProgram(parsed.fileNames, parsed.options)
  assert.deepEqual(
    ts.getPreEmitDiagnostics(program).map(({ messageText }) => messageText),
    [],
  )
  const text = readFileSync(app, 'utf8')
  const { flows, demands, startups } = inspectStartupCoverage(program)
  const [flow] = flows
  assert.equal(startups.length, 1)
  assert.equal(flows.length, 1)
  assert.equal(demands.length, 4)
  assert.equal(flow.site.start, text.indexOf('ctx.start(async'))
  assert.equal(flow.entry.start, text.indexOf('async (startup)'))
  assert.equal(flow.drivers[0].site.start, text.indexOf('startup.acquire('))
  assert.equal(flow.drivers[0].acquire.start, text.indexOf('async acquire(signal)'))
  assert.equal(flow.drivers[0].release.start, text.indexOf('function release('))
  assert.equal(
    flow.drivers[0].lease.start,
    text.indexOf('{ connection, generation }', text.indexOf('const lease =')),
  )
  assert.equal(flow.provisions[0].site.start, text.indexOf('startup.provide(Notes'))
  assert.equal(flow.provisions[0].service.start, text.indexOf("defineService('notes database'"))
})

test('startup source remains open for incomplete sequencing, unknown leases and out-of-scope provisions', (context) => {
  const variants = [
    fixture
      .replace('await startup.acquire', 'startup.acquire')
      .replace('read: () => lease.n', 'read: () => 0'),
    fixture.replace(
      'try { return lease }',
      'try { if (Date.now() > 0) return { n: 2 }; return lease }',
    ),
    fixture
      .replace('try { return lease }', 'try { if (Date.now() > 0) return lease }')
      .replace(
        'function release({ n }: { n: number }) { void n }',
        'function release(value: { n: number } | undefined) { void value }',
      )
      .replace('read: () => lease.n', 'read: () => lease?.n ?? 0'),
    fixture.replace('const lease = { n: 1 }', 'const lease = { n: 1, then: null }'),
    fixture.replace('try { return lease }', 'try { Object.freeze(lease); return lease }'),
    fixture.replace('startup.provide(Notes', 'startup.provide(Other as typeof Notes'),
    fixture.replace(
      'const lease = await startup.acquire',
      'if (Date.now() > 0) return\n    const lease = await startup.acquire',
    ),
    fixture.replace(
      'const lease = await startup.acquire',
      'const deferred = () => startup.signal\n    void deferred\n    const lease = await startup.acquire',
    ),
    fixture.replace(
      'ctx.start(async startup => {',
      'ctx.start(async startup => {\n    startup.provide(Notes, { read: () => 0 })',
    ),
    fixture
      .replace(
        'ctx.start(async startup => {',
        'let mutableRelease = release\n  ctx.start(async startup => {',
      )
      .replace('      release,', '      release: mutableRelease,'),
  ]
  for (const variant of variants) {
    const { flows, demands, startups } = analyze(context, variant)
    assert.equal(startups.length, 1)
    assert.deepEqual(flows, [])
    assert.equal(demands.length, 1)
    assert.equal(demands[0].evidence.kind, 'open')
    const [result] = refineStartups(startups, auditJellyCoverageFacts(demands, demands))
    assert.equal(result.verdict, 'unknown')
    assert.equal(result.missing, 'source')
  }
})

test('startup lease coverage shares successful exits across protected acquisition and finalization', (context) => {
  const protectedAcquire = 'try { return lease } catch (error) { release(lease); throw error }'
  const preserved = fixture.replace(protectedAcquire, protectedAcquire + ' finally { void 0 }')
  const [normal] = analyze(context, preserved).flows
  assert.equal(normal?.drivers[0].lease.start, preserved.indexOf('{ n: 1 }'))

  const overridden = fixture.replace(
    protectedAcquire,
    'try { return { n: 2 } } finally { return { n: 3 } }',
  )
  const [replacement] = analyze(context, overridden).flows
  assert.equal(replacement?.drivers[0].lease.start, overridden.indexOf('{ n: 3 }'))

  for (const variant of [
    fixture
      .replace(protectedAcquire, 'try { return { n: 2 } } finally { throw new Error() }')
      .replace('read: () => lease.n', 'read: () => 0'),
    fixture.replace(
      protectedAcquire,
      'try { return { n: 2 } } finally { if (Date.now() > 0) return { n: 3 } }',
    ),
    fixture.replace(protectedAcquire, protectedAcquire + ' finally { release(lease) }'),
  ]) {
    const { flows, startups, demands } = analyze(context, variant)
    assert.deepEqual(flows, [])
    const [result] = refineStartups(startups, auditJellyCoverageFacts(demands, demands))
    assert.equal(result.verdict, 'unknown')
    assert.equal(result.missing, 'source')
  }
})
