import assert from 'node:assert/strict'
import { createHash } from 'node:crypto'
import { mkdtempSync, rmSync, writeFileSync } from 'node:fs'
import { dirname, join } from 'node:path'
import { test } from 'node:test'
import { fileURLToPath, pathToFileURL } from 'node:url'
import { inspectReactionSourceAuthority } from 'eslint-plugin-cordis/analyzer'
import ts from 'typescript'

const integrationSource = fileURLToPath(
  new URL('../../../examples/dsh-free-search-settings/fixture/scoped-reactions.mjs', import.meta.url),
)
const integrationConfig = fileURLToPath(
  new URL('../../../benchmarks/corpora/application-lifetime/tsconfig.dsh.json', import.meta.url),
)

function inspect(program, file, entry, selector) {
  const source = program.getSourceFile(file)
  assert.ok(source)
  const offset = source.text.indexOf(selector)
  assert.ok(offset > 0)
  return inspectReactionSourceAuthority(program, source, { entry, offset })
}

test('the DSH authored reaction has three closed attachment paths with exact declaration identities', () => {
  const config = ts.readConfigFile(integrationConfig, ts.sys.readFile)
  const parsed = ts.parseJsonConfigFileContent(config.config, ts.sys, dirname(integrationConfig))
  const program = ts.createProgram(parsed.fileNames, parsed.options)
  const candidate = inspect(
    program,
    integrationSource,
    'runScopedReactionEvidence',
    'runtime.react(plugin.handle, Restriction, subject.handle, {',
  )
  assert.equal(candidate.status, 'candidate', candidate.reason)
  const { evidence } = candidate
  const source = program.getSourceFile(integrationSource)
  const suffix = ({ offset }) => source.text.slice(offset)
  assert.equal(evidence.sourceSha256, createHash('sha256').update(source.text).digest('hex'))
  assert.match(suffix(evidence.entry), /^export async function runScopedReactionEvidence\(/)
  assert.match(suffix(evidence.apiDefault), /^cordisSafe\)/)
  assert.match(suffix(evidence.site), /^runtime\.react\(plugin\.handle, Restriction, subject\.handle, /)
  assert.match(suffix(evidence.declaration), /^\{ component: Restriction, subject: Subject \}/)
  assert.match(suffix(evidence.owner), /^defineComponent\(\s*\{ name: 'DSH tool policy plugin'/)
  assert.match(suffix(evidence.subject), /^defineComponent\(\{ name: 'DSH agent scope'/)
  assert.match(
    suffix(evidence.component),
    /^defineComponent\(\s*\{ name: 'DSH scoped tool restriction'/,
  )
  assert.match(suffix(evidence.projection), /^select\(Scope, \{\}\)/)
  assert.match(suffix(evidence.service), /^defineService\('published DSH scope', /)
  assert.deepEqual(
    evidence.paths.map(({ call }) => suffix(call).match(/^attach\([^\n]+?\)/)[0]),
    ['attach(first, alpha)', 'attach(first, beta)', 'attach(second, replacement)'],
  )
  assert.ok(
    evidence.paths.every(
      ({ ownerInstall, subjectInstall }) =>
        ownerInstall.offset === subjectInstall.offset &&
        suffix(ownerInstall).startsWith('runtime.install(component, config, { instance: slot })'),
    ),
  )
  assert.deepEqual(evidence.premises, [
    'exact-cordis-api',
    'selected-source-site-reached',
    'runtime-admits-exact-endpoints',
  ])
})

const normal = `
import * as cordis from 'cordis-safe'
export async function run(api = cordis) {
  const { defineService, select, defineComponent, createLifecycleRuntime } = api
  const Scope = defineService('scope', {})
  const Grant = select(Scope, {})
  const Target = defineComponent({ name: 'target', exports: [Scope] }, ctx => {
    ctx.acquire({ acquire: () => 'scope', release: value => audit.push(value) })
    ctx.provide(Scope)
  })
  const Child = defineComponent({ name: 'restriction', requires: [Grant] }, ctx => {
    ctx.acquire({ acquire: () => 'restriction', release: value => audit.push(value) })
  })
  const Owner = defineComponent({ name: 'owner', reactions: [{ component: Child, subject: Grant }] }, ctx => {
    ctx.acquire({ acquire: () => 'owner', release: value => audit.push(value) })
  })
  const runtime = createLifecycleRuntime({ roots: [Owner, Target], traceLifecycle: true })
  const audit = []
  function install(component) {
    const handle = runtime.install(component, undefined)
    return { handle }
  }
  function attach(owner, subject) {
    return runtime.react(owner.handle, Child, subject.handle, undefined)
  }
  const owner = install(Owner)
  const subject = install(Target)
  attach(owner, subject)
  await runtime.dispose(subject.handle)
  await runtime.dispose(owner.handle)
  return { audit, trace: runtime.takeLifecycleTrace() }
}
`

test('the source profile declines mutated or substituted endpoint and API identity', async (context) => {
  const directory = fileURLToPath(new URL('.', import.meta.url))
  const root = mkdtempSync(join(directory, '.cordis-test-reaction-source-'))
  context.after(() => rmSync(root, { recursive: true, force: true }))
  const cases = {
    good: normal,
    wrongProjection: normal
      .replace('  const Child =', '  const Another = select(Scope, {})\n  const Child =')
      .replace('requires: [Grant]', 'requires: [Another]'),
    boundToForeignRuntime: normal
      .replace(
        'const audit = []',
        'const other = createLifecycleRuntime({ roots: [Owner, Target] }); const audit = []',
      )
      .replace('const handle = runtime.install', 'const handle = other.install'),
    changedHandle: normal.replace(
      '  attach(owner, subject)',
      '  subject.handle = owner.handle\n  attach(owner, subject)',
    ),
    deletedHandle: normal.replace(
      '  attach(owner, subject)',
      '  delete subject.handle\n  attach(owner, subject)',
    ),
    sharedRecord: normal.replace(
      '  attach(owner, subject)',
      '  Reflect.set(subject, "handle", owner.handle)\n  attach(owner, subject)',
    ),
    nestedHandle: normal
      .replace('return { handle }', 'return { nested: { handle } }')
      .replace(
        'owner.handle, Child, subject.handle,',
        'owner.nested.handle, Child, subject.nested.handle,',
      ),
    accessor: normal.replace('return { handle }', 'return { get handle() { return handle } }'),
    apiRebound: normal.replace(
      '  const { defineService',
      '  api = { ...api }\n  const { defineService',
    ),
    apiWrongDefault: normal.replace('run(api = cordis)', 'run(api = { ...cordis })'),
    fakeConstructor: normal.replace(
      '  const runtime = createLifecycleRuntime',
      '  const fake = (options) => createLifecycleRuntime(options)\n  const runtime = fake',
    ),
    forgedHost: normal.replace(
      '  attach(owner, subject)',
      '  attach(owner, { handle: Object.create(null) })',
    ),
    moduleMethodMutated: normal.replace(
      '  attach(owner, subject)',
      '  install = () => ({ handle: subject.handle })\n  attach(owner, subject)',
    ),
    moduleRecord: `
import { defineComponent, defineService, select, createLifecycleRuntime } from 'cordis-safe'
const Service = defineService('scope', {})
const Grant = select(Service, {})
const Target = defineComponent({ name: 'target', exports: [Service] }, ctx => ctx.provide(Service))
const Child = defineComponent({ name: 'child', requires: [Grant] }, () => {})
const Owner = defineComponent({ name: 'owner', reactions: [{ component: Child, subject: Grant }] }, () => {})
const runtime = createLifecycleRuntime({ roots: [Owner, Target], traceLifecycle: true })
const owner = { handle: runtime.install(Owner, undefined) }
const replacement = runtime.install(Owner, undefined, { instance: 2 })
const subject = { handle: runtime.install(Target, undefined) }
export function replaceOwner() { owner.handle = replacement }
export async function run() {
  await runtime.settle()
  const expected = runtime.inspect().instances.find(({ scope }) => scope[0][1] === 2).generation
  const child = runtime.react(owner.handle, Child, subject.handle, undefined)
  const actual = runtime.takeLifecycleTrace().find(({ kind }) => kind === 'attach-reaction').owner
  await runtime.dispose(child)
  return { expected, actual }
}
`,
    unsafeRegeneration: normal.replace(
      '  const Grant = select(Scope, {})',
      '  function newGrant() { return select(Scope, {}) }\n  const Grant = newGrant()',
    ),
  }
  const files = Object.fromEntries(Object.keys(cases).map((name) => [name, join(root, name + '.mjs')]))
  for (const [name, source] of Object.entries(cases)) writeFileSync(files[name], source)
  const program = ts.createProgram(Object.values(files), {
    allowJs: true,
    checkJs: false,
    module: ts.ModuleKind.NodeNext,
    target: ts.ScriptTarget.ES2022,
  })
  for (const [name, file] of Object.entries(files)) {
    const source = program.getSourceFile(file)
    assert.ok(source, name)
    const result = inspect(program, file, 'run', 'runtime.react(owner.')
    assert.equal(result.status, name === 'good' ? 'candidate' : 'unknown', name + ': ' + result.reason)
  }
  const changed = await import(pathToFileURL(files.moduleRecord).href)
  changed.replaceOwner()
  const { expected, actual } = await changed.run()
  assert.equal(actual, expected)

  const { run } = await import(pathToFileURL(files.good).href)
  const { audit, trace } = await run()
  assert.deepEqual(audit, ['restriction', 'scope', 'owner'])
  const attachments = trace.filter(({ kind }) => kind === 'attach-reaction')
  assert.equal(attachments.length, 1)
  const [attached] = attachments
  const capture = trace.find(({ kind, instance }) => kind === 'begin' && instance === attached.instance)
  assert.deepEqual(capture.view, [[attached.service, attached.subject]])
})
