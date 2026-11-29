import assert from 'node:assert/strict'
import { createHash } from 'node:crypto'
import { mkdtempSync, rmSync, writeFileSync } from 'node:fs'
import { dirname, join } from 'node:path'
import test from 'node:test'
import { fileURLToPath } from 'node:url'
import { analyzeEffectsSource, inspectAsyncSourceWitness } from 'eslint-plugin-cordis/analyzer'
import ts from 'typescript'

const directory = fileURLToPath(new URL('.', import.meta.url))
const setup = `
import { callback, defineComponent, defineService } from 'cordis-safe'
export const Routes = defineService('same display title', {
  run: callback<[string], string, string>(),
  other: callback<[string], string, string>(),
})
`

function fixture(context, contents) {
  const scratch = mkdtempSync(join(directory, '.cordis-test-async-word-'))
  context.after(() => rmSync(scratch, { recursive: true, force: true }))
  const filename = join(scratch, 'app.ts')
  writeFileSync(filename, contents)
  const program = ts.createProgram([filename], {
    module: ts.ModuleKind.NodeNext,
    target: ts.ScriptTarget.ES2022,
    types: ['node'],
    strict: true,
  })
  const source = program.getSourceFile(filename)
  assert.deepEqual(
    ts.getPreEmitDiagnostics(program).map((diagnostic) => diagnostic.messageText),
    [],
  )
  return { program, source }
}

test('owned-child source words preserve exact scopes, call sites, helper aliases and registration ordinals', (context) => {
  const sourceText =
    setup +
    `
export const Controller = defineComponent({ name: 'same display title', exports: [Routes] }, (ctx) => {
  ctx.provide(Routes)
  ctx.use(Routes).other('same display title', () => 'ordinary handler')
  ctx.use(Routes).run('same display title', (_input, scope) => {
    const borrowed = scope
    const { withScope: fork } = borrowed
    const submit = (task: typeof fork, body: (child: typeof scope) => Promise<string>) => task(body)
    return submit(fork, async (child) => {
      // The source word covers admission of this child. Its invocation work is separate.
      child.use(Routes)
      return 'finished'
    })
  })
})
`
  const { program, source } = fixture(context, sourceText)
  const lowered = inspectAsyncSourceWitness(program, source, {
    component: 'Controller',
    registration: 1,
  })
  assert.equal(lowered.status, 'candidate', lowered.reason)
  const evidence = lowered.evidence
  assert.equal(evidence.componentExport, 'Controller')
  assert.equal(evidence.sourceSha256, createHash('sha256').update(sourceText).digest('hex'))
  assert.equal(evidence.registrationCount, 2)
  assert.equal(evidence.registration.ordinal, 1)
  assert.equal(evidence.registration.member, 'run')
  assert.equal(evidence.helpers.length, 1)
  assert.equal(sourceText.slice(evidence.site.offset, evidence.site.offset + 10), 'task(body)')
  assert.equal(
    sourceText.slice(evidence.helpers[0].offset, evidence.helpers[0].offset + 11),
    'submit(fork',
  )
  assert.deepEqual(evidence.word, {
    bindings: [
      { kind: 'alias', target: 1, source: 0 },
      { kind: 'with-scope', target: 2, source: 1 },
      { kind: 'alias', target: 3, source: 2 },
      { kind: 'alias', target: 4, source: 3 },
    ],
    receiver: 4,
  })
  assert.ok(Object.isFrozen(evidence.word.bindings[0]))
  assert.equal(
    inspectAsyncSourceWitness(program, source, { component: 'Controller', registration: 0 }).status,
    'unknown',
  )
  assert.equal(
    inspectAsyncSourceWitness(program, source, { component: 'Controller', registration: 2 }).status,
    'unknown',
  )
  assert.equal(
    inspectAsyncSourceWitness(program, source, { component: 'same display title', registration: 1 })
      .status,
    'unknown',
  )
  const unbound = ts.createSourceFile(source.fileName, sourceText, ts.ScriptTarget.ES2022, true)
  assert.equal(
    inspectAsyncSourceWitness(program, unbound, { component: 'Controller', registration: 1 }).status,
    'unknown',
  )
  assert.ok(
    analyzeEffectsSource(program, source).obligations.some(
      ({ check, verdict, evidence: fact }) =>
        check === 'async-work-ownership' &&
        verdict === 'verified' &&
        fact.ownership === 'framework-child' &&
        fact.site.line === evidence.site.line,
    ),
  )
})

test('unrelated statements, branch control, forged receivers, and extra child effects stay outside the profile', (context) => {
  const { program, source } = fixture(
    context,
    setup +
      `
const Unrelated = defineComponent({ name: 'unrelated', requires: [Routes] }, (ctx) => {
  ctx.use(Routes).run('hello', (_, scope) => {
    void console.log('ordinary unrelated effect')
    return scope.withScope(async () => 'finished')
  })
})
const Branched = defineComponent({ name: 'branched', requires: [Routes] }, (ctx) => {
  ctx.use(Routes).run('hello', (input, scope) => {
    if (input) return scope.withScope(async () => 'finished')
    return 'skipped'
  })
})
const Multiple = defineComponent({ name: 'multiple', requires: [Routes] }, (ctx) => {
  ctx.use(Routes).run('hello', (_, scope) => {
    void scope.withScope(async () => 'one')
    return scope.withScope(async () => 'two')
  })
})
const Forged = defineComponent({ name: 'forged', requires: [Routes] }, (ctx) => {
  ctx.use(Routes).run('hello', (_, scope) => {
    const fake = { withScope(_task: unknown) { return 'ordinary' } } as unknown as typeof scope
    return fake.withScope(async () => 'finished')
  })
})
const NonfiniteKey = defineComponent({ name: 'nonfinite key', requires: [Routes] }, (ctx) => {
  ctx.use(Routes).run(1e999 as unknown as string, (_, scope) => scope.withScope(async () => 'finished'))
})
const ConditionalRegistry = defineComponent({ name: 'conditional', requires: [Routes] }, (ctx) => {
  if (ctx.has(Routes)) ctx.use(Routes).run('hello', (_, scope) => scope.withScope(async () => 'finished'))
})
`,
  )
  for (const component of [
    'Unrelated',
    'Branched',
    'Multiple',
    'Forged',
    'NonfiniteKey',
    'ConditionalRegistry',
  ]) {
    const result = inspectAsyncSourceWitness(program, source, { component, registration: 0 })
    assert.equal(result.status, 'unknown', component)
    assert.ok(result.reason, component)
  }
})

test('the real Agent Harness source produces the direct owned-child word with no minted runtime anchor', () => {
  const config = fileURLToPath(
    new URL('../../../examples/agent-harness/tsconfig.json', import.meta.url),
  )
  const input = ts.readConfigFile(config, ts.sys.readFile)
  assert.equal(input.error, undefined)
  const parsed = ts.parseJsonConfigFileContent(
    input.config,
    ts.sys,
    dirname(config),
    { noEmit: true },
    config,
  )
  assert.deepEqual(parsed.errors, [])
  const program = ts.createProgram(parsed.fileNames, parsed.options)
  const source = program.getSourceFile(join(dirname(config), 'app.ts'))
  assert.ok(source)
  const result = inspectAsyncSourceWitness(program, source, { component: 'Driver', registration: 0 })
  assert.equal(result.status, 'candidate', result.reason)
  assert.equal(result.evidence.componentExport, undefined)
  assert.equal(result.evidence.registration.member, 'run')
  assert.equal(result.evidence.registrationCount, 2)
  assert.match(source.text.slice(result.evidence.site.offset), /^scope\.withScope\(/)
  assert.deepEqual(result.evidence.word, {
    bindings: [{ kind: 'with-scope', target: 1, source: 0 }],
    receiver: 1,
  })
})
