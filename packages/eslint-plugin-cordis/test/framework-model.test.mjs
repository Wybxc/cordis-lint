import assert from 'node:assert/strict'
import { createHash } from 'node:crypto'
import { mkdtempSync, readFileSync, realpathSync, rmSync, writeFileSync } from 'node:fs'
import { join } from 'node:path'
import { test } from 'node:test'
import { fileURLToPath } from 'node:url'
import {
  inspectFrameworkModel,
  inspectFrameworkProject,
  inspectNativeHandoffCoverage,
} from 'eslint-plugin-cordis/analyzer'
import ts from 'typescript'

const here = fileURLToPath(new URL('.', import.meta.url))
const fixture = fileURLToPath(
  new URL('../../../verification/conformance/fixtures/provider-source-http.ts', import.meta.url),
)
const options = { module: ts.ModuleKind.NodeNext, target: ts.ScriptTarget.ES2022, strict: true }

const sourceAt = ({ file, start, end }) => readFileSync(file, 'utf8').slice(start, end)

test('the authenticated HTTP call introduces a conditional SQLite Provider candidate', () => {
  const program = ts.createProgram([fixture], options)
  const model = inspectFrameworkModel(program)
  const [call] = model.calls
  assert.equal(model.calls.length, 1)
  assert.equal(call.kind, 'provider-operation')
  assert.equal(call.member, 'read')
  assert.equal(call.scopeIndex, 0)
  assert.equal(call.argumentOffset, 0)
  assert.equal(sourceAt(call.site), 'scope.use(Notes).read(hold)')
  assert.match(sourceAt(call.entry), /^async \(scope, hold\)/)
  assert.match(sourceAt(call.service), /^defineService\('provider source notes'/)
  const registration = model.boundaries.find(({ kind }) => kind === 'registered-callback')
  assert.equal(registration.scopeIndex, 1)
  assert.match(sourceAt(registration.site), /^ctx\.use\(Http\)\.get/)
  const lease = model.boundaries.filter(({ kind }) => kind.startsWith('resource-'))
  assert.deepEqual(
    lease.map(({ kind }) => kind),
    ['resource-acquire', 'resource-release'],
  )
  assert.equal(lease[0].site.start, lease[1].site.start)
  assert.match(sourceAt(lease[0].entry), /^acquire\(\)/)
  assert.match(sourceAt(lease[1].entry), /^release\(database\)/)
  const bytes = readFileSync(fixture)
  assert.equal(model.sources[realpathSync(fixture)], createHash('sha256').update(bytes).digest('hex'))
})

test('type casts and display names do not establish framework identity', (context) => {
  const root = mkdtempSync(join(here, '.cordis-test-framework-'))
  context.after(() => rmSync(root, { recursive: true, force: true }))
  const file = join(root, 'main.ts')
  writeFileSync(
    file,
    `
import { callback, callbackNamespace, createLifecycleRuntime, defineComponent, defineService, operation } from 'cordis-safe'
const shared = callbackNamespace<string, string>('shared')
const Shared = defineService('shared routes', {
  internal: callback<[string], string, string>({ namespace: shared }),
  get: callback<[string], string, string>({ namespace: shared }),
})
const Routes = defineService('routes', { get: callback<[string], string, string>() })
const One = defineService('duplicate', { read: operation<() => string>() })
const Two = defineService('duplicate', { read: operation<() => string>() })
const First = defineComponent({ name: 'first', exports: [One] }, ctx => {
  ctx.provide(One, { read: () => 'first' })
})
const Second = defineComponent({ name: 'second', exports: [Two] }, ctx => {
  ctx.provide(Two, { read: () => 'second' })
})
const Handlers = defineComponent({ name: 'handlers', exports: [Routes], requires: [One] }, ctx => {
  ctx.provide(Routes)
  ctx.use(Routes).get('/notes', (_input, scope) => {
    const fake = { use: () => ({ read: () => 'fake' }) } as unknown as typeof scope
    fake.use(One).read()
    return scope.use(One).read()
  })
})
const runtime = createLifecycleRuntime({ roots: [First, Second, Handlers] })
const response = runtime.bind(Routes).get('/notes', 'input')
;(runtime.bind(One) as unknown as { read(): string }).read()
runtime.bind(Shared).get('/notes', 'input')
`,
  )
  const model = inspectFrameworkModel(ts.createProgram([file], options))
  assert.equal(model.calls.length, 2)
  assert.ok(model.calls.every(({ site }) => !sourceAt(site).startsWith('fake.')))
  const provider = model.calls.find(({ kind }) => kind === 'provider-operation')
  const dispatched = model.calls.find(({ kind }) => kind === 'callback-dispatch')
  assert.equal(sourceAt(provider.entry), "() => 'first'")
  assert.equal(model.unresolved.filter(({ reason }) => reason === 'open-member').length, 1)
  assert.equal(model.unresolved.filter(({ reason }) => reason === 'open-namespace').length, 1)
  assert.equal(dispatched.argumentOffset, 1)
  assert.equal(dispatched.scopeIndex, 1)
  assert.match(sourceAt(dispatched.entry), /^\(_input, scope\)/)
})

test('Agent file drivers share their scope boundary through the authored joined wrapper', () => {
  const config = fileURLToPath(
    new URL('../../../examples/agent-harness/tsconfig.json', import.meta.url),
  )
  const model = inspectFrameworkProject(config)
  const method = model.boundaries.filter(
    ({ kind, site }) =>
      kind.startsWith('resource-') && sourceAt(site).startsWith('scope.acquire(InputFile,'),
  )
  assert.deepEqual(
    method.map(({ kind }) => kind),
    ['resource-acquire', 'resource-release'],
  )
  assert.equal(method[0].site.start, method[1].site.start)
  assert.match(sourceAt(method[0].entry), /return fileLease\(config, tool, job, signal\)/)
  assert.equal(sourceAt(method[1].entry), '(lease) => lease.close()')
  const [acquire] = model.calls.filter(
    ({ kind, site }) => kind === 'resource-acquire' && site.start === method[0].site.start,
  )
  assert.deepEqual(acquire.entry, method[0].entry)
  assert.equal(acquire.argumentOffset, 2)
  assert.equal(acquire.scopeIndex, undefined)
  const pair = model.resourcePairs.find(
    ({ site }) => site.file === acquire.site.file && site.start === acquire.site.start,
  )
  assert.deepEqual(pair, { site: acquire.site, acquire: method[0].entry, release: method[1].entry })
})

test('Agent source demands the paired private release and identifies the returned lease', () => {
  const directory = realpathSync(
    fileURLToPath(new URL('../../../examples/agent-harness/', import.meta.url)),
  )
  const inputs = [join(directory, 'app.ts')]
  const program = ts.createProgram(inputs, { ...options, allowImportingTsExtensions: true })
  const model = inspectFrameworkModel(program)
  const handoff = inspectNativeHandoffCoverage(program, model)
  const pair = handoff.resourcePairs.find(({ lease }) => lease !== undefined)
  const demand = handoff.demands.find(({ relation }) => relation === 'private-release')
  assert.ok(pair?.lease)
  assert.deepEqual(demand, {
    relation: 'private-release',
    site: pair.site,
    callers: [pair.acquire],
    evidence: { kind: 'known', target: pair.release, lease: pair.lease },
  })
  assert.match(sourceAt(pair.lease), /async close\(\)/)
  assert.match(sourceAt(pair.lease), /await file.close\(\)/)
})

test('publication candidates bind exact projections, leased entries and their unique producer', (context) => {
  const root = mkdtempSync(join(here, '.cordis-test-publication-model-'))
  context.after(() => rmSync(root, { recursive: true, force: true }))
  const file = join(root, 'main.ts')
  writeFileSync(
    file,
    `
import { callback, defineComponent, defineService, operation, priorityRegister, select } from 'cordis-safe'
const Settings = defineService('settings', { rule: priorityRegister<[], number>() })
const View = defineService('duplicate', {
  read: operation<() => Promise<string>>(),
  hidden: operation<() => Promise<string>>(),
})
const Other = defineService('duplicate', { read: operation<() => Promise<string>>() })
const Ambiguous = defineService('ambiguous', { read: operation<() => Promise<string>>() })
const Opaque = defineService('opaque', { read: operation<() => Promise<string>>() })
const ReadOnly = select(View, { invoke: ['read'] })
const Routes = defineService('routes', { get: callback<[string], string, string>() })
const coordinate = { service: Settings, member: 'rule', keys: [] } as const

defineComponent({ name: 'one', requires: [Settings], exports: [View] }, ctx => {
  ctx.derive(coordinate, View, () => {
    return {
      async read() { return 'view' },
      async hidden() { return 'hidden' },
    }
  })
})
defineComponent({ name: 'other', requires: [Settings], exports: [Other] }, ctx => {
  ctx.derive(coordinate, Other, () => ({ read: async () => 'other' }))
})
defineComponent({ name: 'ambiguous', requires: [Settings], exports: [Ambiguous] }, ctx => {
  ctx.derive(coordinate, Ambiguous, () => ({ read: async () => 'first' }))
  ctx.derive(coordinate, Ambiguous, () => ({ read: async () => 'second' }))
})
defineComponent({ name: 'opaque', requires: [Settings], exports: [Opaque] }, ctx => {
  ctx.derive(coordinate, Opaque, () => ({ ...{ read: async () => 'spread' } }))
})

defineComponent({ name: 'handler', requires: [Routes, ReadOnly, Other, Ambiguous, Opaque] }, ctx => {
  const routes = ctx.use(Routes)
  routes.get('/lease', (_input, scope) => {
    const { withPublication: retain } = scope
    const counterfeit = { withPublication: retain } as typeof scope
    counterfeit.withPublication(ReadOnly, selected => selected.read())
    return retain(ReadOnly, selected => {
      const alias = selected
      const { read: leasedRead } = alias
      const hidden = alias as typeof alias & { hidden(): Promise<string> }
      void hidden.hidden()
      return leasedRead()
    })
  })
  routes.get('/other', (_input, scope) =>
    scope.withPublication(Other, ({ read: otherRead }) => otherRead()),
  )
  routes.get('/ambiguous', (_input, scope) =>
    scope.withPublication(Ambiguous, ambiguous => ambiguous.read()),
  )
  routes.get('/opaque', (_input, scope) =>
    scope.withPublication(Opaque, opaque => opaque.read()),
  )
  routes.get('/rebound', (_input, scope) => scope.withPublication(ReadOnly, selected => {
    selected = { read: async () => 'not a lease' }
    return selected.read()
  }))
})
`,
  )
  const model = inspectFrameworkModel(ts.createProgram([file], options))
  const scopes = model.calls.filter(({ kind }) => kind === 'publication-scope')
  const builders = model.calls.filter(({ kind }) => kind === 'derivation-build')
  const operations = model.calls.filter(({ kind }) => kind === 'publication-operation')
  assert.equal(scopes.length, 5)
  assert.equal(builders.length, 5)
  assert.ok(
    scopes.every(({ argumentOffset, scopeIndex }) => argumentOffset === 2 && scopeIndex === undefined),
  )
  assert.ok(
    builders.every(
      ({ argumentOffset, scopeIndex }) => argumentOffset === 3 && scopeIndex === undefined,
    ),
  )
  assert.ok(scopes.every(({ site }) => !sourceAt(site).includes('counterfeit')))
  assert.deepEqual(
    operations.map(({ site, entry }) => [sourceAt(site), sourceAt(entry)]),
    [
      ['leasedRead()', "async read() { return 'view' }"],
      ['otherRead()', "async () => 'other'"],
    ],
  )
  for (const operation of operations) {
    assert.ok(
      scopes.some(
        ({ site, service }) =>
          site.start === operation.publicationSite.start && service.start === operation.service.start,
      ),
    )
    assert.ok(
      builders.some(
        ({ site, service }) =>
          site.start === operation.producerSite.start && service.start === operation.service.start,
      ),
    )
    assert.ok(sourceAt(operation.operationRecord).includes(sourceAt(operation.entry)))
    assert.equal(operation.argumentOffset, 0)
    assert.equal(operation.scopeIndex, undefined)
  }
  assert.deepEqual(
    model.unresolved.map(({ site, reason }) => [sourceAt(site), reason]),
    [
      ['hidden.hidden()', 'open-member'],
      ['ambiguous.read()', 'open-entry'],
      ['opaque.read()', 'open-entry'],
    ],
  )
})
