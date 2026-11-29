import assert from 'node:assert/strict'
import { spawnSync } from 'node:child_process'
import { mkdirSync, mkdtempSync, rmSync, writeFileSync } from 'node:fs'
import { createRequire } from 'node:module'
import { join } from 'node:path'
import { fileURLToPath, pathToFileURL } from 'node:url'
import ts from 'typescript'
import { Linter } from 'eslint'
import tsParser from '@typescript-eslint/parser'
import { directCases } from './cases.mjs'

const root = fileURLToPath(new URL('../../../', import.meta.url))
const cli = join(root, 'packages/eslint-plugin-cordis/bin/cordis-lint.mjs')
const requirePlugin = createRequire(join(root, 'packages/eslint-plugin-cordis/package.json'))
const { default: plugin } = await import(requirePlugin.resolve('eslint-plugin-cordis'))
const { analyzeProject, inspectEffectsAssembly } = await import(
  requirePlugin.resolve('eslint-plugin-cordis/analyzer')
)
const work = mkdtempSync(join(root, 'evaluation/linter-status/features/.probe-'))
const report = {
  revision: spawnSync('git', ['rev-parse', 'HEAD'], { cwd: root, encoding: 'utf8' }).stdout?.trim(),
  node: process.version,
  typescript: ts.version,
  eslint: Linter.version,
  features: {},
  interfaces: {},
  recorded: {},
}

function run(cwd, args) {
  const result = spawnSync(process.execPath, args, { cwd, encoding: 'utf8', timeout: 30_000 })
  assert.ifError(result.error)
  assert.ok(result.status !== null, result.signal)
  return { exit: result.status, stdout: result.stdout, stderr: result.stderr }
}

function fixture(id, files, allowJs = false) {
  const cwd = join(work, id)
  mkdirSync(cwd)
  const config = join(cwd, 'tsconfig.json')
  for (const [name, content] of Object.entries(files)) writeFileSync(join(cwd, name), content)
  writeFileSync(
    config,
    JSON.stringify({
      compilerOptions: {
        target: 'ES2022',
        module: 'NodeNext',
        allowImportingTsExtensions: true,
        allowJs,
        noEmit: true,
        skipLibCheck: true,
        types: ['node'],
        strict: true,
      },
      files: ['case.ts'],
    }),
  )
  return { cwd, config }
}

const host = `
import { callback, defineComponent, defineService } from 'cordis-safe'
export const Slots = defineService('slots', {
  run: callback<[key: string], string, string>(),
})
export const Host = defineComponent({ name: 'host', exports: [Slots] }, ctx => ctx.provide(Slots))
`

function managedProgram(entry) {
  return `
import { defineComponent } from 'cordis-safe'
import { Slots } from './host.ts'
${entry.imports ?? ''}
${entry.before ?? ''}
export const Layer = defineComponent(
  { name: 'layer', ${entry.declaration ?? 'requires: [Slots]'} },
  ${entry.modifier ?? ''}(${entry.parameters ?? 'ctx'}) => {
    ${entry.body}
  },
)
`
}

function driver(entry) {
  const extra = entry.before?.includes('export const extra') ? 'target.extra()' : 'null'
  return `
import { createLifecycleRuntime } from 'cordis-safe'
import { Host, Slots } from './host.ts'
import * as target from './case.ts'
const runtime = createLifecycleRuntime({ roots: [Host, target.Layer] })
const host = runtime.install(Host, undefined)
const handle = runtime.install(target.Layer, ${entry.config ?? 'undefined'})
await runtime.settle()
const outcome = await runtime.bind(Slots).run('x', 'request')
await runtime.dispose(handle)
await runtime.dispose(host)
console.log(JSON.stringify({ outcome, postDisposeObservation: ${extra} }))
`
}

function readableStack(text, cwd) {
  return text
    .replaceAll(pathToFileURL(cwd + '/').href, 'file:///fixture/')
    .replaceAll(pathToFileURL(root).href, 'file:///workspace/')
    .replaceAll(cwd + '/', 'fixture/')
    .replaceAll(root, 'workspace/')
}

function stable(value, cwd) {
  return JSON.parse(
    JSON.stringify(value)
      .split(cwd + '/')
      .join(''),
  )
}

try {
  const selected = new Set(process.argv.slice(2))
  for (const entry of directCases) {
    if (selected.size && !selected.has(entry.id)) continue
    const source = managedProgram(entry)
    const { cwd, config } = fixture(
      entry.id,
      {
        'case.ts': source,
        'host.ts': host,
        'driver.ts': driver(entry),
        ...entry.files,
      },
      entry.allowJs,
    )
    const actual = analyzeProject(config, { mode: 'effects' })
    const runtime = run(cwd, ['driver.ts'])
    const audit = {
      source,
      extraSources: entry.files,
      analyzer: stable(actual, cwd),
      runtime: {
        exit: runtime.exit,
        ...(runtime.exit
          ? { stderr: readableStack(runtime.stderr, cwd) }
          : { observed: JSON.parse(runtime.stdout) }),
      },
    }
    report.features[entry.id] = audit
    if (
      [
        'const-destructuring',
        'async-business',
        'ambient-listener',
        'async-activation',
        'typescript-error',
      ].includes(entry.id)
    ) {
      const readCLI = (flags) => {
        const output = run(cwd, [cli, 'check', '--project', 'tsconfig.json', '--effects', ...flags])
        return {
          exit: output.exit,
          data: JSON.parse(output.stdout),
        }
      }
      const linter = new Linter({ cwd })
      const configFile = {
        files: ['**/*.ts'],
        languageOptions: {
          parser: tsParser,
          parserOptions: { project: config, tsconfigRootDir: cwd },
        },
      }
      report.interfaces[entry.id] = {
        standalone: actual.verdict,
        normal: readCLI(['--format', 'json']),
        strict: readCLI(['--strict', '--format', 'json']),
        sarif: readCLI(['--format', 'sarif']),
        eslint: linter.verify(source, [configFile, plugin.configs.effects], {
          filename: join(cwd, 'case.ts'),
        }),
      }
    }
  }
  if (!selected.size) {
    const budgetCase = {
      imports: "import { Host } from './host.ts'",
      declaration: 'requires: [Slots], maxEffects: 0',
      body: "ctx.use(Slots).run('x', () => 'never admitted')",
    }
    const assemblySource =
      managedProgram(budgetCase) + 'export const roots = Object.freeze([Host, Layer])'
    const assembly = fixture('assembly-word-vs-debit', {
      'case.ts': assemblySource,
      'host.ts': host,
      'driver.ts': driver(budgetCase),
    })
    report.projectedBudget = {
      source: assemblySource,
      sourceAudit: stable(analyzeProject(assembly.config, { mode: 'effects' }), assembly.cwd),
      assembly: inspectEffectsAssembly(assembly.config, { entry: 'case.ts' }),
      runtime: JSON.parse(run(assembly.cwd, ['driver.ts']).stdout),
    }
    const output = run(root, [cli, 'explain', 'CL6003', '--format', 'json'])
    assert.equal(output.exit, 0, output.stderr)
    report.interfaces.help = JSON.parse(output.stdout)
    const source = `
import { createComponentAuthoring, defineRenderService } from 'cordis-safe'
import { keys } from './helper.ts'
const menu = defineRenderService('menu', { register: (path: string) => ({ slot: path, value: path }) })
const build = createComponentAuthoring({ menu })
const host = build.defineComponent({ provides: ['menu'] }, ctx => ctx.provide('menu'))
const plugin = build.defineComponent({ requires: ['menu'] }, ctx => {
  for (const path of keys()) ctx.use('menu').register(path)
})
export const plan = build.elaboratePlan(
  { config: null, components: { host, plugin } },
  { trust: 'execute-render-callbacks' },
)
`
    const variants = {
      'local-loop-and-higher-order': `export function keys() {
  let count = 0
  const result: string[] = []
  while (count < 3) { result.push(String(++count)) }
  return result.filter(x => x !== '2').map(x => '/' + x)
}`,
      'opaque-host-call':
        "import { basename } from 'node:path'; export const keys = () => [basename('/x')]",
    }
    for (const [id, helper] of Object.entries(variants)) {
      const { cwd } = fixture(id, { 'case.ts': source, 'helper.ts': helper })
      const result = run(cwd, [
        cli,
        'compile',
        '--project',
        'tsconfig.json',
        '--entry',
        'case.ts',
        '--format',
        'json',
      ])
      report.recorded[id] = { source, helper, exit: result.exit, result: JSON.parse(result.stdout) }
    }
  }
} finally {
  rmSync(work, { recursive: true, force: true })
}

console.log(JSON.stringify(report, null, 2))
