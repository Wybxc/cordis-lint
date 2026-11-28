import assert from 'node:assert/strict'
import { execFileSync, spawnSync } from 'node:child_process'
import { mkdtempSync, rmSync, writeFileSync } from 'node:fs'
import { join } from 'node:path'
import { test } from 'node:test'
import { fileURLToPath } from 'node:url'
import parser from '@typescript-eslint/parser'
import { Linter } from 'eslint'
import plugin from 'eslint-plugin-cordis'
import { analyzeEffectsSource, analyzeProject } from 'eslint-plugin-cordis/analyzer'
import ts from 'typescript'

const directory = fileURLToPath(new URL('.', import.meta.url))
const bin = fileURLToPath(new URL('../bin/cordis-lint.mjs', import.meta.url))
const preamble = `import { setTimeout as pause } from 'node:timers/promises'
import { defineComponent as component, defineRegistryService, defineOperationalService } from 'cordis-safe'
const Registry = defineRegistryService<string, string>('routes')
const Host = defineOperationalService<{ send(value: string): string }>('host', ['send'])
`

function fixture(context, contents) {
  const root = mkdtempSync(join(directory, '.cordis-test-'))
  context.after(() => rmSync(root, { recursive: true, force: true }))
  const file = join(root, 'effects.ts')
  const config = join(root, 'tsconfig.json')
  writeFileSync(file, contents)
  writeFileSync(
    config,
    JSON.stringify({
      compilerOptions: { module: 'NodeNext', target: 'es2022', types: ['node'], strict: true },
      files: ['effects.ts'],
    }),
  )
  const program = ts.createProgram([file], {
    module: ts.ModuleKind.NodeNext,
    target: ts.ScriptTarget.ES2022,
    types: ['node'],
    strict: true,
  })
  return { root, file, config, program, source: program.getSourceFile(file), contents }
}

const refused = (reports) => reports.diagnostics.filter(({ category }) => category === 'refusal')

test('direct analysis recognizes genuine aliases while asynchronous registered work stays unknown', (context) => {
  const item = fixture(
    context,
    preamble +
      `
const alias = component
function unrelated(component: typeof alias) {
  return component({ name: 'not resolved' }, async () => {})
}
alias({ name: 'ok', requires: [Registry, Host] }, ({ use, acquire }) => {
  const stop = () => {}
  acquire({
    acquire() { process.on('exit', stop); return stop },
    release(value) { process.off('exit', value) },
  })
  const { register } = use(Registry)
  register('/ok', async (request, scope) => {
    await pause(1)
    const response = await fetch('https://example.test')
    return scope.use(Host).send(request + response.status)
  })
})
`,
  )
  const result = analyzeEffectsSource(item.program, item.source)
  assert.equal(result.mode, 'effects')
  assert.equal(result.components, 1)
  assert.equal(result.plans, 0)
  assert.equal(result.verdict, 'unknown')
  assert.deepEqual(refused(result), [])
  assert.equal(result.obligations.filter(({ phase }) => phase === 'handler').length, 2)
  assert.ok(result.obligations.every(({ verdict }) => verdict === 'unknown'))
  assert.strictEqual(analyzeEffectsSource(item.program, item.source), result)
})

test('direct analysis distinguishes deferred activation capture, export of authority and ambient effects', (context) => {
  const item = fixture(
    context,
    preamble +
      `
let escaped: unknown
component({ name: 'bad', requires: [Registry] }, (activation) => {
  const { register } = activation.use(Registry)
  const aliased = activation
  register('/bad', async (request) => {
    const handle = aliased.has(Registry)
    const processAlias = process
    processAlias.on('exit', () => {})
    return handle ? request : ''
  })
  const root = globalThis as typeof globalThis & { leaked: boolean }
  root.leaked = true
  escaped = { authority: activation }
})
component({ name: 'async' }, async () => {
  await Promise.resolve()
})
component({ name: 'returning a promise' }, () => Promise.resolve())
`,
  )
  const result = analyzeEffectsSource(item.program, item.source)
  assert.equal(result.verdict, 'refused')
  assert.equal(result.components, 3)
  const actual = refused(result)
  assert.deepEqual(actual.map(({ stableCode }) => stableCode).sort(), [
    'CL6001',
    'CL6001',
    'CL6002',
    'CL6002',
    'CL6003',
    'CL6003',
  ])
  assert.ok(actual.every(({ file, endLine, endColumn }) => file === item.file && endLine && endColumn))
  assert.ok(
    result.obligations.some(
      ({ phase, check, verdict }) =>
        phase === 'handler' && check === 'scope-lifetime' && verdict === 'refuted',
    ),
  )
})

test('check --effects and the typed ESLint rule share source refusals without interpreting code', (context) => {
  const item = fixture(
    context,
    preamble +
      `
throw new Error('source audit must not execute this')
component({ name: 'bad' }, async () => {})
`,
  )
  const command = spawnSync(
    process.execPath,
    [bin, 'check', '--effects', '--project', item.config, '--format', 'json'],
    { cwd: item.root, encoding: 'utf8' },
  )
  assert.equal(command.status, 1, command.stderr)
  const output = JSON.parse(command.stdout)
  assert.equal(output.mode, 'effects')
  assert.equal(output.components, 1)
  assert.equal(output.verdict, 'refused')
  assert.ok(output.diagnostics.some(({ code }) => code === 'CL6001'))
  assert.equal(analyzeProject(item.config, { mode: 'effects' }).verdict, 'refused')

  const linter = new Linter({ cwd: item.root })
  const issues = linter.verify(
    item.contents,
    [
      {
        files: ['**/*.ts'],
        languageOptions: { parser, parserOptions: { programs: [item.program] } },
        plugins: { cordis: plugin },
        rules: { 'cordis/direct-effects': 'error' },
      },
    ],
    { filename: item.file },
  )
  assert.equal(issues.length, 1)
  assert.equal(issues[0].ruleId, 'cordis/direct-effects')
  assert.match(issues[0].message, /CL6001/)
})

test('project-only direct auditing reports incomplete coverage and strict fails closed', (context) => {
  const item = fixture(context, preamble + "component({name:'ok'}, () => {})\n")
  const args = [bin, 'check', '--effects', '--project', item.config, '--format', 'json']
  const report = JSON.parse(execFileSync(process.execPath, args, { encoding: 'utf8' }))
  assert.equal(report.verdict, 'unknown')
  assert.equal(report.components, 1)
  assert.equal(spawnSync(process.execPath, [...args, '--strict'], { encoding: 'utf8' }).status, 1)
})

test('business state writes are allowed, while storing a call scope and installing an unowned interval are refused', (context) => {
  const item = fixture(
    context,
    preamble +
      `
component({ name: 'business', requires: [Registry] }, (activation) => {
  activation.use(Registry).register('/notes', async (request, scope) => {
    const state = globalThis as typeof globalThis & { durableData: string; leakedScope: unknown }
    state.durableData = request
    state.leakedScope = scope
    setInterval(() => {}, 100)
    return request
  })
})
`,
  )
  const report = analyzeEffectsSource(item.program, item.source)
  assert.deepEqual(
    refused(report).map(({ stableCode }) => stableCode),
    ['CL6002', 'CL6003'],
  )
  assert.ok(
    report.obligations.some(
      ({ phase, check, verdict }) =>
        phase === 'handler' && check === 'managed-effects' && verdict === 'refuted',
    ),
  )
})

test('type assertions cannot substitute a fake namespace or a mutable callback property', (context) => {
  const item = fixture(
    context,
    preamble +
      `
import * as original from 'cordis-safe'
const substitute = { defineComponent: () => {} } as unknown as typeof original
substitute.defineComponent({name:'lookalike'}, async () => {})
const installed = original
installed['defineComponent']({name:'real'}, () => {})
const typedAs = { async callback() {} }
const overridden: typeof typedAs = { async callback() {} }
component({name:'opaque'}, overridden.callback)
`,
  )
  const result = analyzeEffectsSource(item.program, item.source)
  assert.equal(result.components, 2)
  assert.equal(result.verdict, 'unknown')
  assert.deepEqual(refused(result), [])
  assert.ok(result.diagnostics.some(({ message }) => /could not be resolved/.test(message)))
})
