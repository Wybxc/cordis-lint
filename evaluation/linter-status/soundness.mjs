import assert from 'node:assert/strict'
import { spawnSync } from 'node:child_process'
import { mkdirSync, mkdtempSync, readFileSync, rmSync, writeFileSync } from 'node:fs'
import { join, relative } from 'node:path'
import { fileURLToPath } from 'node:url'
import parser from '@typescript-eslint/parser'
import { ESLint } from 'eslint'
import plugin from '../../packages/eslint-plugin-cordis/lib/eslint/index.js'

const args = process.argv.slice(2)
assert.ok(args.length === 0 || (args.length === 1 && args[0] === '--baseline'))
const baseline = args[0] === '--baseline'

const root = fileURLToPath(new URL('../../', import.meta.url))
const cli = join(root, 'packages/eslint-plugin-cordis/bin/cordis-lint.mjs')
const safe =
  "import { createLifecycleRuntime, defineComponent, defineService, callback } from 'cordis-safe'\n"
const plan = "import { definePlan } from 'cordis-safe'\n"
const native =
  "import { Context } from 'cordis'\nconst ctx = new Context()\nconst listener = () => {}\n"
const render = `
import { createComponentAuthoring, defineRenderService } from 'cordis-safe'
const service = defineRenderService('commands', {})
const build = createComponentAuthoring({ commands: service })
`
const observeListener = `
const runtime = createLifecycleRuntime({ roots: [App] })
const handle = runtime.install(App, undefined)
await runtime.settle()
await runtime.dispose(handle)
console.log(JSON.stringify({ remaining: process.listeners('beforeExit').filter((entry) => entry === listener).length }))
process.off('beforeExit', listener)
`
const cases = [
  {
    id: 'closed-plan-admitted',
    rule: 'strict',
    premise: 'A closed plan supplies every declared service and contains no effect.',
    source:
      plan +
      `export const plan = definePlan({ components: { app: { requires: [], provides: [], program: [] } } })`,
  },
  {
    id: 'closed-plan-refused',
    rule: 'strict',
    premise: 'The finite instruction targets an undeclared service.',
    source:
      plan +
      `export const plan = definePlan({ components: { app: { requires: [], provides: [], program: [{ op: 'put', key: 'web', slot: '/', value: true }] } } })`,
  },
  {
    id: 'closed-plan-unknown',
    rule: 'strict',
    premise: 'No closed plan is supplied by this source.',
    source: 'export const components = () => ({ app: { requires: [], provides: [], program: [] } })',
  },
  {
    id: 'closed-plan-helper-refused',
    rule: 'strict',
    premise:
      'A helper constructs a runtime-valid declaration. A closed declaration profile refuses the call in its input syntax.',
    source:
      plan +
      `const components = () => ({ app: { requires: [], provides: [], program: [] } })
export const plan = definePlan({ components: components() })`,
  },
  {
    id: 'compiled-plan-admitted',
    rule: 'compiled',
    premise: 'A bounded authored component provides its declared service.',
    source:
      render +
      `const host = build.defineComponent({ provides: ['commands'] }, (scope) => { scope.provide('commands') })
export const plan = build.elaboratePlan({ config: null, components: { host } }, { trust: 'execute-render-callbacks' })`,
  },
  {
    id: 'compiled-plan-refused',
    rule: 'compiled',
    premise: 'The elaborated component declares a provision and emits no provide instruction.',
    source:
      render +
      `const host = build.defineComponent({ provides: ['commands'] }, () => {})
export const plan = build.elaboratePlan({ config: null, components: { host } }, { trust: 'execute-render-callbacks' })`,
  },
  {
    id: 'compiled-plan-unknown',
    rule: 'compiled',
    premise: 'A write to a captured mutable array falls outside the finite evaluator.',
    source:
      render +
      `const shared: string[] = []
const host = build.defineComponent({}, () => { shared.push('side effect') })
export const plan = build.elaboratePlan({ config: null, components: { host } }, { trust: 'execute-render-callbacks' })`,
  },
  {
    id: 'native-own-listener',
    rule: 'native',
    premise: 'The exact listener is explicitly removed with a recognized dispose hook.',
    source:
      native +
      `const fiber = ctx.use((scope: Context) => {
  scope.effect(() => {
    process.on('beforeExit', listener)
    return () => { process.off('beforeExit', listener) }
  })
})
await fiber
await fiber.dispose()
console.log(JSON.stringify({ remaining: process.listeners('beforeExit').filter((entry) => entry === listener).length }))`,
    runtime: true,
  },
  {
    id: 'native-unowned-listener',
    rule: 'native',
    premise: 'The setup directly registers a process listener and supplies no cleanup.',
    source: native + `ctx.use((_scope: Context) => { process.on('beforeExit', listener) })`,
  },
  {
    id: 'native-unrelated-cleanup',
    rule: 'native',
    premise: 'A dispose hook exists but never removes the listener.',
    source:
      native +
      `const fiber = ctx.use((scope: Context) => {
  process.on('beforeExit', listener)
  scope.effect(() => () => {})
})
await fiber
await fiber.dispose()
console.log(JSON.stringify({ remaining: process.listeners('beforeExit').filter((entry) => entry === listener).length }))
process.off('beforeExit', listener)`,
    runtime: true,
  },
  {
    id: 'native-opaque-listener',
    rule: 'native',
    premise: 'A helper closes over the unowned listener; the migration heuristic does not follow it.',
    source:
      native +
      `const register = () => { process.on('beforeExit', listener) }
ctx.use((_scope: Context) => { register() })`,
  },
  {
    id: 'direct-closed',
    rule: 'effects',
    premise: 'A managed command table provision has a direct, finite effect.',
    source:
      safe +
      `const Commands = defineService('commands', { run: callback() })
export const App = defineComponent({ name: 'closed', exports: [Commands] }, (scope) => {
  scope.provide(Commands)
})`,
  },
  {
    id: 'direct-ambient-leak',
    rule: 'effects',
    premise:
      'The real runtime executes the ambient listener registration and fails to own its removal.',
    source:
      safe +
      `const listener = () => {}
export const App = defineComponent({ name: 'leak' }, () => {
  process.on('beforeExit', listener)
})
` +
      observeListener,
    runtime: true,
  },
  {
    id: 'direct-dead-ambient',
    rule: 'effects',
    premise: 'The forbidden-looking call is unreachable because the condition is the literal false.',
    source:
      safe +
      `const listener = () => {}
export const App = defineComponent({ name: 'dead' }, () => {
  if (false) process.on('beforeExit', listener)
})
` +
      observeListener,
    runtime: true,
  },
  {
    id: 'direct-manual-cleanup',
    rule: 'effects',
    premise: 'The listener is immediately removed. Both ambient operations still execute.',
    source:
      safe +
      `const listener = () => {}
export const App = defineComponent({ name: 'manual cleanup' }, () => {
  process.on('beforeExit', listener)
  process.off('beforeExit', listener)
})
` +
      observeListener,
    runtime: true,
  },
  {
    id: 'direct-opaque-startup',
    rule: 'effects',
    premise: 'The runtime manages an async startup; the analyzer lacks a separate body contract.',
    source:
      safe +
      `export const App = defineComponent({ name: 'opaque startup' }, (scope) => {
  scope.start(async () => { await Promise.resolve() })
})`,
  },
  {
    id: 'direct-missing-provision',
    rule: 'effects',
    premise: 'The callback is closed but omits the service advertised by its declaration.',
    source:
      safe +
      `const Commands = defineService('commands', { run: callback() })
export const App = defineComponent({ name: 'missing', exports: [Commands] }, () => {})
export const roots = Object.freeze([App])
const runtime = createLifecycleRuntime({ roots })
runtime.install(App, undefined)
await runtime.settle()
const rows = runtime.inspect()
console.log(JSON.stringify(rows))`,
    runtime: true,
    assembly: true,
  },
  {
    id: 'direct-uninspected-module-effect',
    rule: 'effects',
    premise:
      'The checked callback is empty. Module initialization registers an extra listener before a runtime exists.',
    source:
      safe +
      `const listener = () => {}
process.on('beforeExit', listener)
export const App = defineComponent({ name: 'closed' }, () => {})
const runtime = createLifecycleRuntime({ roots: [App] })
const handle = runtime.install(App, undefined)
await runtime.settle()
await runtime.dispose(handle)
console.log(JSON.stringify({ remaining: process.listeners('beforeExit').filter((entry) => entry === listener).length }))
process.off('beforeExit', listener)`,
    runtime: true,
  },
]

const base = join(root, 'examples/existing-cordis')
const scratch = mkdtempSync(join(base, '.cordis-test-linter-soundness-'))
const reports = []

function run(args) {
  const result = spawnSync(process.execPath, args, { cwd: root, timeout: 15_000, encoding: 'utf8' })
  if (result.error) throw result.error
  return { status: result.status, stdout: result.stdout, stderr: result.stderr }
}

function output(result) {
  assert.ok(result.stdout.trim(), result.stderr || 'CLI produced no JSON')
  return { status: result.status, json: JSON.parse(result.stdout) }
}

function normalize(value) {
  const contents = JSON.stringify(value)
    .replaceAll(scratch, 'soundness-fixtures')
    .replaceAll(relative(root, scratch), 'soundness-fixtures')
  return JSON.parse(contents)
}

try {
  for (const { id, rule, premise, source, runtime, assembly } of cases) {
    const directory = join(scratch, id)
    mkdirSync(directory)
    const entry = join(directory, 'module.ts')
    const config = join(directory, 'tsconfig.json')
    writeFileSync(entry, source)
    writeFileSync(
      config,
      JSON.stringify({
        extends: join(root, 'tsconfig.base.json'),
        compilerOptions: { allowImportingTsExtensions: true, noEmit: true },
        include: ['module.ts'],
      }),
    )
    const args =
      rule === 'compiled'
        ? ['compile', '--project', config, '--entry', entry, '--format', 'json']
        : [
            'check',
            '--project',
            config,
            ...(rule === 'native' || rule === 'effects' ? ['--' + rule] : []),
            '--format',
            'json',
          ]
    const defaults = output(run([cli, ...args]))
    const strict = rule === 'compiled' ? undefined : output(run([cli, ...args, '--strict']))
    const lint = new ESLint({
      cwd: directory,
      ignore: false,
      overrideConfigFile: true,
      overrideConfig: [
        { files: ['**/*.ts'], languageOptions: { parser, parserOptions: { project: config } } },
        { plugins: { cordis: plugin } },
        plugin.configs[rule],
      ],
    })
    const [result] = await lint.lintFiles([entry])
    reports.push(
      normalize({
        id,
        rule,
        premise,
        source: readFileSync(entry, 'utf8'),
        check: defaults,
        strict,
        lint: result.messages,
        runtime: runtime ? run([entry]) : undefined,
        assembly: assembly
          ? output(
              run([
                cli,
                'inspect',
                '--effects',
                '--project',
                config,
                '--entry',
                relative(directory, entry),
                '--export',
                'roots',
                '--format',
                'json',
              ]),
            )
          : undefined,
      }),
    )
  }

  console.log(JSON.stringify(reports, null, 2))
  const summary = new Map(reports.map((row) => [row.id, row]))
  function expect(id, verdict, code) {
    const row = summary.get(id)
    assert.equal(row.check.json.verdict, verdict, id)
    if (code)
      assert.ok(
        row.check.json.diagnostics.some((item) => item.code === code),
        id,
      )
  }
  expect('closed-plan-admitted', 'admitted')
  expect('closed-plan-refused', 'refused')
  expect('closed-plan-unknown', 'unknown')
  expect('closed-plan-helper-refused', 'refused')
  expect('compiled-plan-admitted', 'admitted')
  expect('compiled-plan-refused', 'refused')
  expect('compiled-plan-unknown', 'unknown')
  expect('native-unowned-listener', 'unknown', 'CL4002')
  expect('direct-closed', 'admitted')
  expect('direct-ambient-leak', 'refused', 'CL6003')
  expect('direct-opaque-startup', 'unknown')
  expect('direct-missing-provision', 'admitted')
  if (baseline) {
    expect('direct-dead-ambient', 'refused', 'CL6003')
    expect('direct-uninspected-module-effect', 'admitted')
  } else {
    // The observation harness explicitly removes the test listener at module scope.
    // Its cleanup is independent of the callback effect being tested.
    expect('direct-dead-ambient', 'unknown', 'CL6006')
    expect('direct-uninspected-module-effect', 'unknown', 'CL6006')
    const dead = summary.get('direct-dead-ambient')
    assert.ok(dead.check.json.diagnostics.every(({ code }) => code !== 'CL6003'))
    assert.deepEqual(dead.lint, [])
    for (const [id, operations] of [
      ['direct-dead-ambient', ['process.off']],
      ['direct-uninspected-module-effect', ['process.on', 'process.off']],
    ]) {
      const row = summary.get(id)
      const found = row.check.json.obligations
        .filter(({ kind }) => kind === 'module-initialization')
        .map(({ evidence }) => evidence.operation)
      assert.deepEqual(found, operations, id)
      assert.equal(row.check.status, 0, id)
      assert.equal(row.strict.status, 1, id)
    }
  }
  for (const row of reports) {
    assert.ok(!row.check.json.diagnostics.some(({ rule }) => /^TS\d+/.test(rule)), row.id)
  }
  const missedNativeCase = summary.get('native-unrelated-cleanup')
  assert.equal(missedNativeCase.check.status, 0)
  assert.equal(missedNativeCase.check.json.verdict, 'unknown')
  assert.ok(missedNativeCase.check.json.diagnostics.every(({ code }) => code === 'CL4000'))
  const missingProvision = summary.get('direct-missing-provision')
  assert.equal(missingProvision.assembly.json.status, 'refused')
  assert.equal(JSON.parse(missingProvision.runtime.stdout).instances[0].phase, 'failed')
  for (const [id, remaining] of [
    ['native-own-listener', 0],
    ['native-unrelated-cleanup', 1],
    ['direct-ambient-leak', 1],
    ['direct-dead-ambient', 0],
    ['direct-manual-cleanup', 0],
    ['direct-uninspected-module-effect', 1],
  ]) {
    const runtime = summary.get(id).runtime
    assert.equal(runtime.status, 0, runtime.stderr)
    assert.deepEqual(JSON.parse(runtime.stdout), { remaining }, id)
  }
} finally {
  rmSync(scratch, { recursive: true, force: true })
}
