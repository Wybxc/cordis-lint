import assert from 'node:assert/strict'
import { spawnSync } from 'node:child_process'
import {
  linkSync,
  mkdirSync,
  mkdtempSync,
  readFileSync,
  rmSync,
  symlinkSync,
  writeFileSync,
} from 'node:fs'
import { createRequire } from 'node:module'
import { tmpdir } from 'node:os'
import { dirname, join } from 'node:path'
import { test } from 'node:test'
import { fileURLToPath } from 'node:url'

import { compileProject } from 'eslint-plugin-cordis/analyzer'

const executable = fileURLToPath(new URL('../bin/cordis-lint.mjs', import.meta.url))
const dependencies = createRequire(executable)
const simple = { components: { host: { requires: [], provides: [], program: [] } } }
const unresolved = {
  components: {
    plugin: {
      requires: [],
      provides: [],
      program: [{ op: 'put', key: 'web', slot: 'route', value: true }],
    },
  },
}

function fixture(testContext) {
  const cwd = mkdtempSync(join(tmpdir(), 'cordis-lint-cli-'))
  testContext.after(() => rmSync(cwd, { recursive: true, force: true }))
  const file = (path, data) =>
    writeFileSync(join(cwd, path), typeof data === 'string' ? data : JSON.stringify(data), 'utf8')
  const run = (...args) => {
    const result = spawnSync(process.execPath, [executable, ...args], { cwd, encoding: 'utf8' })
    if (result.error) throw result.error
    return result
  }
  return { cwd, file, run }
}

function project({ cwd, file }) {
  file('package.json', { type: 'module' })
  file('tsconfig.json', {
    compilerOptions: { module: 'NodeNext', moduleResolution: 'NodeNext', strict: true, types: [] },
    include: ['*.ts'],
  })
  const modules = join(cwd, 'node_modules')
  mkdirSync(modules, { recursive: true })
  const installed = dirname(dirname(dependencies.resolve('cordis-safe')))
  symlinkSync(installed, join(modules, 'cordis-safe'), 'junction')
}

function success(result) {
  assert.equal(result.status, 0, result.stderr || result.stdout)
  assert.equal(result.stderr, '')
  return result.stdout
}

test('init creates a valid starter plan and does not overwrite it', (context) => {
  const { cwd, run } = fixture(context)
  assert.match(success(run('init')), /Created cordis\.plan\.json/)
  const target = join(cwd, 'cordis.plan.json')
  const before = readFileSync(target, 'utf8')
  const refused = run('init')
  assert.equal(refused.status, 2)
  assert.match(refused.stderr, /already exists/)
  assert.equal(readFileSync(target, 'utf8'), before)
  assert.match(success(run('check')), /admitted for 1 plan/)
  assert.match(success(run('--version')), /^\d+\.\d+\.\d+/)
})

test('multi-file JSON checks retain stable diagnostics, coverage and evidence', (context) => {
  const { file, run } = fixture(context)
  file('a.json', simple)
  file('z.json', unresolved)
  const report = run('check', 'z.json', 'a.json', '--strict', '--format', 'json')
  assert.equal(report.status, 1)
  assert.equal(report.stderr, '')
  const value = JSON.parse(report.stdout)
  assert.equal(value.formatVersion, 1)
  assert.equal(value.verdict, 'refused')
  assert.equal(value.strict, true)
  assert.equal(value.plans, 2)
  assert.equal(value.coverage.checkedDeclarations, 2)
  assert.equal(value.coverage.verified, 1)
  assert.equal(value.coverage.refuted, 1)
  assert.deepEqual(
    value.obligations.map(({ file, verdict }) => [file, verdict]),
    [
      ['a.json', 'verified'],
      ['z.json', 'refuted'],
    ],
  )
  assert.deepEqual(
    value.diagnostics.map(({ file, code, category, path }) => ({ file, code, category, path })),
    [
      {
        file: 'z.json',
        code: 'CL1012',
        category: 'refusal',
        path: ['components', 'plugin', 'program', 0, 'key'],
      },
    ],
  )
  const terminal = run('check', 'z.json')
  assert.equal(terminal.status, 1)
  assert.match(terminal.stderr, /z\.json CL1012 .*web/)
})

test('malformed JSON is a diagnosable refusal, while missing input and conflicting flags exit 2', (context) => {
  const { file, run } = fixture(context)
  file('broken.json', '{ broken')
  const malformed = run('check', 'broken.json', '--format=json')
  assert.equal(malformed.status, 1)
  assert.equal(JSON.parse(malformed.stdout).diagnostics[0].code, 'CL3001')
  const missing = run('check')
  assert.equal(missing.status, 2)
  assert.match(missing.stderr, /Pass a JSON plan path or --project/)
  assert.equal(run('check', 'nonexistent.json').status, 2)
  assert.equal(run('check', 'broken.json', '--project', 'tsconfig.json').status, 2)
  assert.equal(run('inspect', '--format', 'sarif').status, 2)
})

test('SARIF carries relative escaped URIs and consistent diagnostic rule metadata', (context) => {
  const { cwd, file, run } = fixture(context)
  mkdirSync(join(cwd, '配置 logs'))
  file('配置 logs/route #1.json', unresolved)
  const result = run('check', '配置 logs/route #1.json', '--format=sarif')
  assert.equal(result.status, 1)
  assert.equal(result.stderr, '')
  const sarif = JSON.parse(result.stdout)
  assert.equal(sarif.version, '2.1.0')
  const [execution] = sarif.runs
  assert.equal(execution.tool.driver.name, 'cordis-lint')
  const [diagnostic] = execution.results
  assert.equal(diagnostic.level, 'error')
  assert.equal(execution.tool.driver.rules[diagnostic.ruleIndex].id, 'CL1012')
  const { artifactLocation, region } = diagnostic.locations[0].physicalLocation
  assert.equal(artifactLocation.uri, '%E9%85%8D%E7%BD%AE%20logs/route%20%231.json')
  assert.deepEqual(region, { startLine: 1 })
})

test('explain and inspect use public model information', (context) => {
  const { file, run } = fixture(context)
  success(run('init', 'my-plan.json'))
  assert.match(success(run('explain', 'CL1012')), /Declare the service in requires/)
  assert.match(success(run('explain', 'CL1033')), /global dependency on this parent/)
  assert.match(success(run('explain', 'CL2004')), /No recognized plan/)
  assert.match(success(run('explain', 'CL3001')), /Invalid JSON plan text/)
  assert.equal(run('explain', 'CL0000').status, 2)
  const description = JSON.parse(success(run('inspect', 'my-plan.json', '--format', 'json')))
  assert.deepEqual(description.bounds, { program: 1, rank: 1 })
  assert.deepEqual(description.ranks.map(({ component, rank }) => [component, rank]).sort(), [
    ['extension', 1],
    ['host', 0],
  ])
  assert.equal(description.noOptionalChildren, true)
  assert.equal(description.noProvidingChildren, true)

  assert.equal(description.trackedFailure.eligible, true)
  assert.equal(description.trackedFailure.rootOrchestrationRequired, true)
  assert.match(success(run('inspect', 'my-plan.json')), /Confluent startup with failures eligible/)
  assert.match(success(run('explain', 'CL1020')), /outside the confluent startup profile/)

  file('effects.json', {
    components: {
      host: {
        requires: [],
        provides: ['hooks'],
        world: { config: { kind: 'value', value: 'ready' } },
        program: [
          { op: 'read', request: 'config', as: 'input' },
          { op: 'provide', key: 'hooks' },
          { op: 'put-read', key: 'hooks', slot: 'config', from: 'input' },
          { op: 'acquire', driver: 'listener', key: 'hooks', slot: 'report', value: null },
        ],
      },
    },
  })
  assert.match(success(run('check', 'effects.json', '--strict')), /admitted for 1 plan/)
  const effects = JSON.parse(success(run('inspect', 'effects.json', '--format', 'json')))
  assert.equal(effects.preparedReads[0].outcome, 'value')
  assert.deepEqual(effects.resourceAcquisitions, [
    { component: 'host', driver: 'listener', path: ['components', 'host', 'program', 3] },
  ])
  const terminal = success(run('inspect', 'effects.json'))
  assert.match(terminal, /Prepared read "config" value/)
  assert.match(terminal, /Host driver "listener" required/)
})

test('default project checks the direct TypeScript plan without executing module code', (context) => {
  const work = fixture(context)
  project(work)
  work.file(
    'module.ts',
    `import { definePlan } from 'cordis-safe'\n` +
      `export const example = definePlan(${JSON.stringify(simple)})\n` +
      `throw new Error('The CLI must never execute TypeScript source.')\n`,
  )
  work.file('cordis.plan.json', unresolved)
  const report = JSON.parse(success(work.run('check', '--strict', '--format', 'json')))
  assert.equal(report.verdict, 'admitted')
  assert.equal(report.coverage.sources, 1)
  assert.equal(report.obligations[0].file, 'module.ts')
})

test('a typed refusal reports source positions and unknown is only fatal in strict mode', (context) => {
  const work = fixture(context)
  project(work)
  work.file('module.ts', `export const ordinary = 1\n`)
  const report = JSON.parse(
    success(work.run('check', '--project', 'tsconfig.json', '--format', 'json')),
  )
  assert.equal(report.verdict, 'unknown')
  assert.equal(report.diagnostics[0].code, 'CL2004')
  assert.equal(report.diagnostics[0].category, 'unknown')
  const strict = work.run('check', '--strict', '--format=json')
  assert.equal(strict.status, 1)
  assert.equal(JSON.parse(strict.stdout).verdict, 'unknown')

  work.file(
    'module.ts',
    `import { definePlan } from 'cordis-safe'\n` +
      `export const example = definePlan(${JSON.stringify(unresolved)})\n`,
  )
  const invalid = work.run('check', '--format', 'sarif')
  assert.equal(invalid.status, 1)
  const [result] = JSON.parse(invalid.stdout).runs[0].results
  assert.equal(result.ruleId, 'CL1012')
  assert.equal(result.locations[0].physicalLocation.region.startLine, 2)
  assert.ok(result.locations[0].physicalLocation.region.startColumn > 1)
})

test('scoped JSON and typed plans use the same checker and source diagnostic', (context) => {
  const work = fixture(context)
  project(work)
  const valid = {
    roots: ['parent'],
    components: {
      parent: {
        requires: [],
        private: ['cache'],
        exports: {},
        program: [
          { op: 'provide', key: 'cache' },
          { op: 'spawn', component: 'child' },
        ],
      },
      child: {
        requires: [{ kind: 'local', key: 'cache' }],
        private: [],
        exports: {},
        program: [{ op: 'put', key: 'cache', slot: 'active', value: true }],
      },
    },
  }
  work.file('good.json', valid)
  const admitted = JSON.parse(
    success(work.run('check', 'good.json', '--scoped', '--strict', '--format', 'json')),
  )
  assert.deepEqual(admitted.obligations[0].evidence, {
    kind: 'model-checker',
    checker: 'checkScopedPlan',
  })
  const inspection = JSON.parse(
    success(work.run('inspect', 'good.json', '--scoped', '--format', 'json')),
  )
  assert.deepEqual(inspection.roots, ['parent'])
  assert.deepEqual(inspection.bounds, { program: 2, rank: 1 })
  assert.equal(inspection.liveness.eligible, true)
  assert.equal(inspection.liveness.rankBound, 1)
  assert.deepEqual(inspection.spawnConfluence, { declarationEligible: true })
  assert.deepEqual(inspection.controlConfluence, {
    eligible: false,
    startupSpawnBlockers: [
      {
        component: 'parent',
        target: 'child',
        path: ['components', 'parent', 'program', 1, 'component'],
      },
    ],
  })

  const invalid = { ...valid, roots: ['child'] }
  work.file('bad.json', invalid)
  work.file(
    'plan.ts',
    "import { defineScopedPlan as scope } from 'cordis-safe'\nexport const plan = scope(" +
      JSON.stringify(invalid, null, 2) +
      ')\n',
  )
  const json = work.run('check', 'bad.json', '--scoped', '--strict', '--format', 'json')
  const typed = work.run('check', '--project', 'tsconfig.json', '--strict', '--format', 'json')
  assert.equal(json.status, 1)
  assert.equal(typed.status, 1)
  const expected = JSON.parse(json.stdout).diagnostics[0]
  const checked = JSON.parse(typed.stdout)
  assert.equal(checked.obligations[0].evidence.checker, 'checkScopedPlan')
  assert.equal(checked.diagnostics[0].code, 'CL1032')
  assert.equal(checked.diagnostics[0].code, expected.code)
  assert.deepEqual(checked.diagnostics[0].path, ['components', 'child', 'requires', 0, 'key'])
  assert.deepEqual(checked.diagnostics[0].path, expected.path)
  assert.ok(checked.diagnostics[0].line > 1)

  const child = valid.components.child
  const missingGlobal = {
    ...valid,
    components: {
      ...valid.components,
      child: { ...child, requires: [...child.requires, { kind: 'global', key: 'registry' }] },
    },
  }
  work.file('missing-global.json', missingGlobal)
  work.file(
    'plan.ts',
    "import { defineScopedPlan } from 'cordis-safe'\nexport const plan = defineScopedPlan(" +
      JSON.stringify(missingGlobal, null, 2) +
      ')\n',
  )
  const jsonRefusal = work.run(
    'check',
    'missing-global.json',
    '--scoped',
    '--strict',
    '--format',
    'json',
  )
  const sourceRefusal = work.run('check', '--project', 'tsconfig.json', '--strict', '--format', 'json')
  assert.equal(jsonRefusal.status, 1)
  assert.equal(sourceRefusal.status, 1)
  const [jsonDiagnostic] = JSON.parse(jsonRefusal.stdout).diagnostics
  const [sourceDiagnostic] = JSON.parse(sourceRefusal.stdout).diagnostics
  assert.equal(jsonDiagnostic.code, 'CL1033')
  assert.equal(sourceDiagnostic.code, jsonDiagnostic.code)
  assert.deepEqual(sourceDiagnostic.path, ['components', 'parent', 'program', 1, 'component'])
  assert.deepEqual(sourceDiagnostic.path, jsonDiagnostic.path)
  assert.ok(sourceDiagnostic.line > 1)
})

test('compile interprets imported typed helpers and finite higher-order array methods', (context) => {
  const work = fixture(context)
  project(work)
  work.file(
    'pages.ts',
    `export const pages = [
  { path: 'home', visible: true },
  { path: 'draft', visible: false },
  { path: 'help', visible: true },
] as const
export function enabledPaths(prefix: string) {
  return pages.filter(page => page.visible).map(page => \`\${prefix}/\${page.path}\`)
}
`,
  )
  work.file(
    'module.ts',
    `import { createComponentAuthoring, defineRenderService } from 'cordis-safe'
import { enabledPaths } from './pages.js'
const menu = defineRenderService('menu', {
  register: (path: string) => ({ slot: path, value: path }),
})
const build = createComponentAuthoring({ menu })
const host = build.defineComponent({ provides: ['menu'] }, ctx => ctx.provide('menu'))
const pages = build.defineComponent({ requires: ['menu'] }, (ctx, config: { prefix: string }) => {
  const capability = ctx.use('menu')
  enabledPaths(config.prefix).forEach(path => capability.register(path))
})
export const plan = build.elaboratePlan(
  { config: { prefix: '/docs' }, components: { host, pages } },
  { trust: 'execute-render-callbacks' },
)
`,
  )
  const input = ['compile', '--project', 'tsconfig.json', '--entry', 'module.ts']
  const report = JSON.parse(success(work.run(...input)))
  assert.equal(report.verdict, 'admitted')
  assert.deepEqual(
    report.plan.components.pages.program.map(({ slot }) => slot),
    ['/docs/home', '/docs/help'],
  )
  assert.match(report.evidence.compiler, /^\d+\.\d+\.\d+/)
  assert.match(report.evidence.planSha256, /^[a-f0-9]{64}$/)
  assert.match(report.evidence.sourcesSha256, /^[a-f0-9]{64}$/)
})

test('compile leaves captured writes unknown and committed output untouched', (context) => {
  const work = fixture(context)
  project(work)
  work.file(
    'module.ts',
    `import { createComponentAuthoring } from 'cordis-safe'
const paths: string[] = []
const build = createComponentAuthoring({})
const plugin = build.defineComponent({}, () => {
  paths.push('escaped')
})
export const plan = build.elaboratePlan(
  { config: null, components: { plugin } },
  { trust: 'execute-render-callbacks' },
)
`,
  )
  work.file('previous.json', { previous: true })
  const refused = work.run(
    'compile',
    '--project',
    'tsconfig.json',
    '--entry',
    'module.ts',
    '--output',
    'previous.json',
  )
  assert.equal(refused.status, 1)
  const report = JSON.parse(refused.stdout)
  assert.equal(report.verdict, 'unknown')
  assert.equal(report.diagnostics[0].code, 'CL5101')
  assert.equal(report.plan, undefined)
  assert.equal(readFileSync(join(work.cwd, 'previous.json'), 'utf8'), '{"previous":true}')
})

test('the bounded elaboration stops a nonterminating render before producing IR', (context) => {
  const work = fixture(context)
  project(work)
  work.file(
    'module.ts',
    `import { createComponentAuthoring } from 'cordis-safe'
const build = createComponentAuthoring({})
const plugin = build.defineComponent({}, () => {
  while (true) {}
})
export const plan = build.elaboratePlan(
  { config: null, components: { plugin } },
  { trust: 'execute-render-callbacks' },
)
`,
  )
  const compiled = compileProject(join(work.cwd, 'tsconfig.json'), {
    entry: join(work.cwd, 'module.ts'),
    limits: { fuel: 250 },
  })
  assert.equal(compiled.verdict, 'unknown')
  assert.equal(compiled.diagnostics[0].stableCode, 'CL5101')
  assert.match(compiled.diagnostics[0].message, /fuel exhausted/i)
})

test('compile authenticates the actual TypeScript import, including an ambient shadow', (context) => {
  const work = fixture(context)
  project(work)
  work.file(
    'ambient.d.ts',
    "declare module 'cordis-safe' { export const createComponentAuthoring: any }",
  )
  work.file(
    'module.ts',
    `import { createComponentAuthoring } from 'cordis-safe'
const build = createComponentAuthoring({})
export const plan = build.elaboratePlan(
  { config: null, components: {} },
  { trust: 'execute-render-callbacks' },
)
`,
  )
  const result = work.run('compile', '--project', 'tsconfig.json', '--entry', 'module.ts')
  assert.equal(result.status, 1)
  const report = JSON.parse(result.stdout)
  assert.equal(report.verdict, 'unknown')
  assert.equal(report.diagnostics[0].code, 'CL5101')
  assert.match(report.diagnostics[0].message, /cordis-safe/)
  assert.equal(report.plan, undefined)
})

test('successful compilation protects the sources and configuration it reads', (context) => {
  const work = fixture(context)
  project(work)
  work.file('tsconfig.base.json', readFileSync(join(work.cwd, 'tsconfig.json'), 'utf8'))
  work.file('tsconfig.json', { extends: './tsconfig.base.json', files: ['module.ts'] })
  work.file('helper.ts', 'export const config = null\n')
  work.file(
    'module.ts',
    `import { createComponentAuthoring } from 'cordis-safe'
import { config } from './helper.js'
const build = createComponentAuthoring({})
export const plan = build.elaboratePlan(
  { config, components: {} },
  { trust: 'execute-render-callbacks' },
)
`,
  )
  const command = ['compile', '--project', 'tsconfig.json', '--entry', 'module.ts']
  linkSync(join(work.cwd, 'helper.ts'), join(work.cwd, 'linked.json'))
  for (const file of ['helper.ts', 'tsconfig.base.json', 'package.json', 'linked.json']) {
    const path = join(work.cwd, file)
    const before = readFileSync(path, 'utf8')
    const result = work.run(...command, '--output', file)
    assert.equal(result.status, 2, result.stdout || result.stderr)
    assert.match(result.stderr, /output cannot replace an input/)
    assert.equal(readFileSync(path, 'utf8'), before)
  }

  work.file('generated.json', 'previous generated artifact\n')
  success(work.run(...command, '--output', 'generated.json'))
  assert.deepEqual(JSON.parse(readFileSync(join(work.cwd, 'generated.json'), 'utf8')), {
    components: {},
  })
})

test('typed JSON configuration checks union tags, readonly collections, and excess indexed values', (context) => {
  const work = fixture(context)
  project(work)
  work.file(
    'module.ts',
    `import { configurationInput, createComponentAuthoring, defineRenderService } from 'cordis-safe'
type Config =
  | { mode: 'single'; labels: readonly [string, string?]; enabled: true; weights?: Record<string, number> }
  | { mode: 'many'; labels: readonly { name: string }[]; enabled: false }
const menu = defineRenderService('menu', {
  add: (name: string) => ({ slot: name, value: name }),
})
const build = createComponentAuthoring({ menu })
const host = build.defineComponent({ provides: ['menu'] }, ctx => ctx.provide('menu'))
const pages = build.defineComponent({ requires: ['menu'] }, (ctx, config: Config) => {
  const capability = ctx.use('menu')
  if (config.mode === 'single') {
    for (const label of config.labels) {
      if (label !== undefined) capability.add(label)
    }
  } else {
    for (const entry of config.labels) capability.add(entry.name)
  }
})
const config = configurationInput<Config>()
export const plan = build.elaboratePlan(
  { config, components: { host, pages } },
  { trust: 'execute-render-callbacks' },
)
`,
  )
  const input = [
    'compile',
    '--project',
    'tsconfig.json',
    '--entry',
    'module.ts',
    '--config',
    'settings.json',
  ]
  const missing = work.run(...input)
  assert.equal(missing.status, 1)
  assert.equal(JSON.parse(missing.stdout).diagnostics[0].code, 'CL5101')
  work.file('settings.json', { mode: 'single', labels: ['host'], enabled: true })
  const single = JSON.parse(success(work.run(...input)))
  assert.deepEqual(
    single.plan.components.pages.program.map(({ slot }) => slot),
    ['host'],
  )
  assert.equal(single.mode, 'core')
  assert.match(single.evidence.configSha256, /^[a-f0-9]{64}$/)

  const settings = { mode: 'many', labels: [{ name: 'help' }, { name: 'docs' }], enabled: false }
  work.file('settings.json', settings)
  const many = JSON.parse(success(work.run(...input)))
  assert.deepEqual(
    many.plan.components.pages.program.map(({ slot }) => slot),
    ['help', 'docs'],
  )
  assert.notEqual(many.evidence.configSha256, single.evidence.configSha256)

  work.file('settings.json', {
    mode: 'single',
    labels: ['host'],
    enabled: true,
    weights: { host: 'heavy' },
  })
  const checked = work.run(...input)
  assert.equal(checked.status, 1)
  const refused = JSON.parse(checked.stdout)
  assert.equal(refused.verdict, 'unknown')
  assert.deepEqual(refused.diagnostics[0].path, ['config', 'weights', 'host'])

  const protectsInput = work.run(...input, '--output', 'settings.json')
  assert.equal(protectsInput.status, 2)
  assert.match(protectsInput.stderr, /output cannot replace an input/)
})

test('Jelly inspection is explicit and reports an unavailable engine without a verdict', (context) => {
  const { file, run } = fixture(context)
  file('app.ts', 'export const example = 1')
  file('project.json', { files: ['app.ts'] })
  const missing = run('candidates', '--project', 'project.json', '--entry', 'app.ts')
  assert.equal(missing.status, 2)
  assert.match(missing.stderr, /requires --jelly, --project and --entry/)
  const unavailable = run(
    'candidates',
    '--jelly',
    './no-engine',
    '--project',
    'project.json',
    '--entry',
    'app.ts',
    '--format',
    'json',
  )
  assert.equal(unavailable.status, 2)
  assert.equal(unavailable.stdout, '')
  assert.match(unavailable.stderr, /no-engine/)
})

test('Jelly-backed checks require an explicit direct-effects entry', (context) => {
  const { file, run } = fixture(context)
  file('app.ts', 'export const example = 1')
  file('project.json', { files: ['app.ts'] })
  const project = ['--project', 'project.json']
  const noEngine = run('check', '--effects', '--publications', ...project)
  assert.equal(noEngine.status, 2)
  assert.match(noEngine.stderr, /--publications requires a Jelly-backed direct-effects check/)
  const reactionWithoutEngine = run('check', '--effects', '--reactions', ...project)
  assert.equal(reactionWithoutEngine.status, 2)
  assert.match(reactionWithoutEngine.stderr, /--reactions requires a Jelly-backed direct-effects check/)
  const startupWithoutEngine = run('check', '--effects', '--startups', ...project)
  assert.equal(startupWithoutEngine.status, 2)
  assert.match(startupWithoutEngine.stderr, /--startups requires a Jelly-backed direct-effects check/)
  const timerWithoutEngine = run('check', '--effects', '--timers', ...project)
  assert.equal(timerWithoutEngine.status, 2)
  assert.match(timerWithoutEngine.stderr, /--timers requires a Jelly-backed direct-effects check/)
  assert.match(run('explain', 'CL6016').stdout, /Incomplete Jelly coverage for a managed timer/)
  const middlewareWithoutEngine = run('check', '--effects', '--middleware', ...project)
  assert.equal(middlewareWithoutEngine.status, 2)
  assert.match(
    middlewareWithoutEngine.stderr,
    /--middleware requires a Jelly-backed direct-effects check/,
  )
  assert.match(
    run('explain', 'CL6021').stdout,
    /Incomplete Jelly coverage for an ordered middleware route/,
  )
  const missingEntry = run('check', '--effects', '--jelly', 'no-engine', ...project)
  assert.equal(missingEntry.status, 2)
  assert.match(
    missingEntry.stderr,
    /Jelly-backed checks require --effects, a TypeScript project and --entry/,
  )
  const unexpectedEntry = run('check', '--effects', '--entry', 'app.ts', ...project)
  assert.equal(unexpectedEntry.status, 2)
  assert.match(unexpectedEntry.stderr, /--entry and --base-dir require --jelly/)
  const unavailable = run(
    'check',
    '--effects',
    '--jelly',
    'no-engine',
    '--entry',
    'app.ts',
    ...project,
    '--strict',
    '--format',
    'json',
  )
  assert.equal(unavailable.status, 2)
  assert.equal(unavailable.stdout, '')
  assert.match(unavailable.stderr, /no-engine/)
})

test('Jelly budget arguments reject invalid values and preserve unavailable engine errors', (context) => {
  const { cwd, file, run } = fixture(context)
  file('app.ts', 'export const example = 1')
  file('project.json', { files: ['app.ts'] })
  const cli = ['candidates', '--jelly', './no-engine', '--project', 'project.json', '--entry', 'app.ts']
  for (const [flag, value] of [
    ['--jelly-timeout', '0'],
    ['--jelly-memory', '31'],
    ['--jelly-memory', '32.5'],
  ]) {
    const invalid = run(...cli, flag, value)
    assert.equal(invalid.status, 2)
    assert.equal(invalid.stdout, '')
    assert.match(invalid.stderr, new RegExp(flag))
  }
  for (const [flag, value] of [
    ['--jelly-timeout', '1'],
    ['--jelly-memory', '32'],
    ['--jelly-opaque-package', 'cordis'],
  ]) {
    const withoutEngine = run('check', '--effects', '--project', 'project.json', flag, value)
    assert.equal(withoutEngine.status, 2)
    assert.equal(withoutEngine.stdout, '')
    assert.match(withoutEngine.stderr, /requires?\b.*Jelly|requires?\b.*--jelly/i)
  }
  const unavailable = run(...cli, '--jelly-timeout', '0.001')
  assert.equal(unavailable.status, 2)
  assert.equal(unavailable.stdout, '')
  assert.match(unavailable.stderr, /no-engine/)

  mkdirSync(join(cwd, 'wrong-engine', 'lib'), { recursive: true })
  file('wrong-engine/package.json', { name: '@cs-au-dk/jelly', version: '0.0.0' })
  const unpinned = run(
    'candidates',
    '--jelly',
    'wrong-engine',
    '--project',
    'project.json',
    '--entry',
    'app.ts',
    '--jelly-timeout',
    '0.001',
  )
  assert.equal(unpinned.status, 2)
  assert.equal(unpinned.stdout, '')
  assert.match(unpinned.stderr, /pinned Jelly revision/)
})
