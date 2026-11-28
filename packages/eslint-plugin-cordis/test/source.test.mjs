import assert from 'node:assert/strict'
import { mkdtempSync, rmSync, writeFileSync } from 'node:fs'
import { join } from 'node:path'
import { test } from 'node:test'
import { fileURLToPath } from 'node:url'
import { checkPlan } from 'cordis-safe'
import ts from 'typescript'
import {
  analyzePlan,
  analyzeProject,
  analyzeSource,
  renderDiagnostic,
  sourceDiagnosticCatalog,
} from 'eslint-plugin-cordis/analyzer'

const testDirectory = fileURLToPath(new URL('.', import.meta.url))
const empty = { components: { demo: { requires: [], provides: [], program: [] } } }
const refused = { components: { demo: { requires: [], provides: ['mail'], program: [] } } }
const literalDeclaration = (data) =>
  "import { definePlan as plan } from 'cordis-safe'\nexport const declared = plan(" +
  JSON.stringify(data) +
  ')\n'
const compilerOptions = {
  module: ts.ModuleKind.NodeNext,
  moduleResolution: ts.ModuleResolutionKind.NodeNext,
  target: ts.ScriptTarget.ES2022,
  types: [],
}

function fixture(context, content, overrides = {}) {
  const directory = mkdtempSync(join(testDirectory, '.cordis-test-'))
  context.after(() => rmSync(directory, { recursive: true, force: true }))
  const file = join(directory, 'plan.ts')
  writeFileSync(file, content)
  const createProgram = () =>
    ts.createProgram([file], { ...compilerOptions, ...overrides, baseUrl: directory })
  return {
    directory,
    file,
    createProgram,
    analyze() {
      const program = createProgram()
      return analyzeSource(program, program.getSourceFile(file))
    },
    config(extra = []) {
      const file = join(directory, 'tsconfig.json')
      writeFileSync(
        file,
        JSON.stringify({
          compilerOptions: {
            module: 'NodeNext',
            moduleResolution: 'NodeNext',
            target: 'es2022',
            types: [],
            strict: true,
          },
          files: ['plan.ts', ...extra],
        }),
      )
      return file
    },
  }
}

test('model admission and source admission cite the same checker and diagnostics', (context) => {
  const plain = analyzePlan(refused)
  assert.equal(plain.verdict, 'refused')
  assert.equal(plain.obligations[0].evidence.kind, 'model-checker')
  assert.deepEqual(
    plain.diagnostics.map(({ stableCode, category, ...issue }) => issue),
    checkPlan(refused),
  )

  const source = fixture(context, literalDeclaration(refused)).analyze()
  assert.equal(source.plans, 1)
  assert.equal(source.verdict, plain.verdict)
  assert.deepEqual(
    source.diagnostics.map(({ file, line, column, ...issue }) => issue),
    plain.diagnostics,
  )
  assert.ok(source.diagnostics.every((issue) => issue.line === 2 && issue.column > 20))
  assert.equal(source.coverage.checkedDeclarations, 1)
  assert.match(renderDiagnostic(plain.diagnostics[0]), /^CL1\d{3} \$/)
})

test('a renamed value import is recognized with lexical shadowing and erased type queries', (context) => {
  const source = fixture(
    context,
    literalDeclaration(empty) +
      'function unrelated(plan: (value: number) => void) { plan(1) }\n' +
      'export type Factory = typeof plan\n',
  ).analyze()
  assert.equal(source.verdict, 'admitted')
  assert.equal(source.plans, 1)
  assert.deepEqual(source.diagnostics, [])
  assert.deepEqual(source.coverage, {
    sources: 1,
    declarations: 1,
    checkedDeclarations: 1,
    verified: 1,
    refuted: 0,
    unknown: 0,
  })
  assert.equal(source.obligations[0].kind, 'plan-admission')
  assert.equal(source.obligations[0].verdict, 'verified')
})

test('checker output is cached per Program and source objects cannot cross Program boundaries', (context) => {
  const item = fixture(context, literalDeclaration(empty))
  const first = item.createProgram()
  const source = first.getSourceFile(item.file)
  const initial = analyzeSource(first, source)
  assert.strictEqual(analyzeSource(first, source), initial)
  assert.ok(Object.isFrozen(initial) && Object.isFrozen(initial.obligations))
  writeFileSync(item.file, literalDeclaration(refused))
  const next = item.createProgram()
  const refusedReport = analyzeSource(next, next.getSourceFile(item.file))
  assert.equal(refusedReport.verdict, 'refused')
  const unknown = analyzeSource(next, source)
  assert.equal(unknown.verdict, 'unknown')
  assert.equal(unknown.diagnostics[0].stableCode, 'CL2005')
})

for (const [name, code, messageId] of [
  ['cached data', 'const data = {}; export const plan = definePlan(data)', 'CL2003'],
  ['getter', 'export const plan = definePlan({get components() { return {} }})', 'CL2003'],
  ['spread', 'export const plan = definePlan({components: {...{} }})', 'CL2003'],
  ['array hole', 'export const plan = definePlan({components: { demo: {program: [,]} }})', 'CL2003'],
  ['computed property', "export const plan = definePlan({['components']: {}})", 'CL2003'],
  [
    'computed prototype',
    "export const plan = definePlan({components: {}, ['__proto__']: {}})",
    'CL2003',
  ],
  [
    'escaped prototype',
    'export const plan = definePlan({components: {}, "\\u005f_proto__": {}})',
    'CL2003',
  ],
  ['duplicate property', 'export const plan = definePlan({components: {}, components: {}})', 'CL2003'],
  ['prototype setter', 'export const plan = definePlan({components: {}, "__proto__": {}})', 'CL2003'],
  ['first-class constructor', 'export const escaped = { definePlan }', 'CL2002'],
  ['re-exported constructor', 'export { definePlan }', 'CL2002'],
  ['mutable binding', 'export let plan = definePlan({components: {}})', 'CL2002'],
  ['callback', 'export const plan = () => definePlan({components: {}})', 'CL2002'],
  ['dynamic import', "export const api = import('cordis-safe')", 'CL2001'],
]) {
  test('strict frontend refuses ' + name, (context) => {
    const actual = fixture(context, "import { definePlan } from 'cordis-safe'\n" + code).analyze()
    assert.equal(actual.verdict, 'refused')
    assert.ok(actual.diagnostics.some((issue) => issue.stableCode === messageId))
    assert.ok(sourceDiagnosticCatalog[messageId])
  })
}

test('model and frontend agree about optional services and payload-dispatched reactions', (context) => {
  const plan = {
    components: {
      registry: { requires: [], provides: ['routes'], program: [{ op: 'provide', key: 'routes' }] },
      router: {
        requires: [],
        optional: ['routes'],
        provides: [],
        program: [],
        variants: [
          { when: ['routes'], program: [{ op: 'put', key: 'routes', slot: 'root', value: '/' }] },
        ],
        reactions: { request: { cases: { refresh: 'audit' } } },
      },
      audit: { requires: ['routes'], provides: [], program: [] },
    },
  }
  assert.equal(fixture(context, literalDeclaration(plan)).analyze().verdict, 'admitted')
  plan.components.router.variants[0].when = ['missing']
  const source = fixture(context, literalDeclaration(plan)).analyze()
  assert.equal(source.verdict, 'refused')
  assert.ok(source.diagnostics.some((issue) => issue.code === 'undeclared-optional'))
})

test('a TypeScript path alias cannot substitute a same-named local constructor', (context) => {
  const item = fixture(context, literalDeclaration(empty), {
    paths: { 'cordis-safe': ['./fake.ts'] },
  })
  writeFileSync(
    join(item.directory, 'fake.ts'),
    'export const definePlan = (input: unknown) => input\n',
  )
  const actual = item.analyze()
  assert.equal(actual.plans, 0)
  assert.equal(actual.verdict, 'refused')
  assert.equal(actual.diagnostics[0].stableCode, 'CL2001')
})

test('project analysis does not execute code and reports ambient legacy sources as unknown', (context) => {
  const item = fixture(
    context,
    literalDeclaration(empty) + '\nthrow new Error("application code was executed")\n',
  )
  let actual = analyzeProject(item.config())
  assert.equal(actual.verdict, 'admitted')
  assert.equal(actual.plans, 1)

  const legacy = join(item.directory, 'legacy.ts')
  writeFileSync(legacy, 'declare const ctx: { effect(fn: () => void): void }; ctx.effect(() => {})')
  actual = analyzeProject(item.config(['legacy.ts']))
  assert.equal(actual.verdict, 'unknown')
  assert.equal(actual.plans, 1)
  assert.equal(actual.coverage.unknown, 1)
  assert.ok(
    actual.diagnostics.some(
      (issue) => issue.stableCode === 'CL2004' && issue.category === 'unknown' && issue.file === legacy,
    ),
  )
})

test('project analysis reports TypeScript failures separately from plan coverage', (context) => {
  const item = fixture(context, literalDeclaration(empty) + '\nconst unexpected: boolean = 1\n')
  const actual = analyzeProject(item.config())
  assert.equal(actual.verdict, 'refused')
  assert.equal(actual.coverage.verified, 1)
  assert.ok(
    actual.diagnostics.some((issue) => issue.stableCode === 'CL2006' && issue.code === 'TS2322'),
  )
})

test('closed plan admission leaves ordinary TypeScript render elaboration unknown', (context) => {
  const source = fixture(
    context,
    literalDeclaration(empty) +
      `import { createComponentAuthoring, defineRenderService } from 'cordis-safe'
const menu = defineRenderService('menu', { register: (name: string) => ({ slot: name, value: '/' + name }) })
const { defineComponent: describe } = createComponentAuthoring({ menu })
export const component = describe({ requires: ['menu'] }, (ctx) => {
  const entries: string[] = []
  for (const entry of ['home', 'help']) entries.push(entry)
  for (const entry of entries) ctx.use('menu').register(entry)
})
`,
  ).analyze()
  assert.equal(source.verdict, 'unknown')
  assert.deepEqual(
    source.diagnostics.map(({ stableCode }) => stableCode),
    ['CL5001'],
  )
  assert.deepEqual(
    source.obligations.map(({ kind, verdict }) => [kind, verdict]),
    [
      ['plan-admission', 'verified'],
      ['effect-elaboration', 'unknown'],
    ],
  )
})

test('render source analysis locates direct ambient effects on authentic component callbacks', (context) => {
  const source = fixture(
    context,
    `import { createComponentAuthoring } from 'cordis-safe'
declare global { var counter: number }
const authoring = createComponentAuthoring({})
const render = () => {
  process.on('exit', () => {})
  globalThis.counter++
}
export const component = authoring.defineComponent({}, render)
function unrelated(globalThis: { counter: number }) {
  globalThis.counter++
}
`,
    { types: ['node'] },
  ).analyze()
  assert.equal(source.verdict, 'refused')
  assert.deepEqual(
    source.diagnostics.map(({ stableCode, line, column }) => [stableCode, line, column]),
    [
      ['CL5002', 5, 3],
      ['CL5003', 6, 3],
    ],
  )
  assert.ok(
    source.obligations.every(
      ({ kind, verdict, evidence }) =>
        kind === 'effect-elaboration' && verdict === 'refuted' && evidence.kind === 'ambient-effect',
    ),
  )
})

test('a structural lookalike is not attributed to cordis-safe effect authoring', (context) => {
  const source = fixture(
    context,
    `interface ComponentAuthoring { defineComponent(data: unknown, render: () => void): void }
declare const fake: ComponentAuthoring
declare global { var counter: number }
export const component = fake.defineComponent({}, () => { globalThis.counter++ })
`,
  ).analyze()
  assert.equal(source.verdict, 'unknown')
  assert.deepEqual(
    source.diagnostics.map(({ stableCode }) => stableCode),
    ['CL2004'],
  )
})
