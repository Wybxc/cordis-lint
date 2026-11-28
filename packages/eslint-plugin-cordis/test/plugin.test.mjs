import assert from 'node:assert/strict'
import { mkdtempSync, rmSync, writeFileSync } from 'node:fs'
import { join } from 'node:path'
import { test } from 'node:test'
import { fileURLToPath } from 'node:url'
import parser from '@typescript-eslint/parser'
import { Linter } from 'eslint'
import ts from 'typescript'
import { analyzePlan, renderDiagnostic } from 'eslint-plugin-cordis/analyzer'
import plugin from 'eslint-plugin-cordis'

const packageDirectory = fileURLToPath(new URL('..', import.meta.url))
const refused = { components: { demo: { requires: [], provides: ['mail'], program: [] } } }
const accepted = { components: { demo: { requires: [], provides: [], program: [] } } }

const declarePlan = (value) =>
  "import { definePlan } from 'cordis-safe'\nexport const plan = definePlan(" +
  JSON.stringify(value) +
  ')\n'

function lint(context, code, typed = true) {
  const directory = mkdtempSync(join(packageDirectory, 'test', '.cordis-test-'))
  context.after(() => rmSync(directory, { recursive: true, force: true }))
  const filename = join(directory, 'plan.ts')
  writeFileSync(filename, code)
  const program = ts.createProgram([filename], {
    module: ts.ModuleKind.NodeNext,
    moduleResolution: ts.ModuleResolutionKind.NodeNext,
    target: ts.ScriptTarget.ES2022,
    types: [],
  })
  const linter = new Linter({ cwd: packageDirectory })
  return linter.verify(
    code,
    [
      {
        ...plugin.configs.strict,
        files: ['**/*.ts'],
        languageOptions: { parser, parserOptions: typed ? { programs: [program] } : {} },
      },
    ],
    filename,
  )
}

test('strict preset reports the model diagnostic with the original TypeScript position', (context) => {
  const messages = lint(context, declarePlan(refused))
  assert.deepEqual(
    messages.map((message) => message.message).sort(),
    analyzePlan(refused).diagnostics.map(renderDiagnostic).sort(),
  )
  assert.ok(
    messages.every((message) => message.line === 2 && message.column > 20 && message.severity === 2),
  )
})

test('strict preset admits a closed declaration', (context) => {
  assert.deepEqual(lint(context, declarePlan(accepted)), [])
})

test('strict preset reports an inherited global dependency at the spawn target', (context) => {
  const code = `import { defineScopedPlan } from 'cordis-safe'
export const plan = defineScopedPlan({
  roots: ['parent'],
  components: {
    parent: {
      requires: [], private: [], exports: {},
      program: [{ op: 'spawn', component: 'worker' }],
    },
    worker: {
      requires: [{ kind: 'global', key: 'registry' }], private: [], exports: {}, program: [],
    },
  },
})`
  const [issue, ...rest] = lint(context, code)
  assert.deepEqual(rest, [])
  assert.match(issue.message, /^CL1033 .*registry/)
  const lines = code.split('\n')
  const line = lines.findIndex((line) => line.includes("component: 'worker'"))
  assert.equal(issue.line, line + 1)
  assert.equal(issue.column, lines[line].indexOf("'worker'") + 1)
  assert.equal(issue.severity, 2)
})

test('strict preset reports unknown when a checked file has only ambient code', (context) => {
  const messages = lint(context, 'export const legacyValue = 1')
  assert.equal(messages.length, 1)
  assert.match(messages[0].message, /^CL2004 /)
})

test('strict preset requires TypeScript parser services', (context) => {
  const messages = lint(context, declarePlan(accepted), false)
  assert.equal(messages.length, 1)
  assert.match(messages[0].message, /^CL2007 /)
})

test('strict preset prevents inline suppression of admission findings', (context) => {
  const messages = lint(
    context,
    '// eslint-disable-next-line cordis/closed-plan\n' + declarePlan(refused),
  )
  assert.ok(messages.some((message) => /^CL1\d{3} /.test(message.message) && message.severity === 2))
})
