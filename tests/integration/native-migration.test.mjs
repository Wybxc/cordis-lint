import assert from 'node:assert/strict'
import { spawnSync } from 'node:child_process'
import {
  existsSync,
  mkdirSync,
  mkdtempSync,
  realpathSync,
  rmSync,
  symlinkSync,
  writeFileSync,
} from 'node:fs'
import { createRequire } from 'node:module'
import { tmpdir } from 'node:os'
import { dirname, join, resolve } from 'node:path'
import { test } from 'node:test'
import { fileURLToPath, pathToFileURL } from 'node:url'
import parser from '@typescript-eslint/parser'
import { ESLint } from 'eslint'
import ts from 'typescript'

const cli = fileURLToPath(
  new URL('../../packages/eslint-plugin-cordis/bin/cordis-lint.mjs', import.meta.url),
)
const fromExample = createRequire(
  new URL('../../examples/existing-cordis/package.json', import.meta.url),
)
const fromRoot = createRequire(import.meta.url)
const fromPlugin = createRequire(
  new URL('../../packages/eslint-plugin-cordis/package.json', import.meta.url),
)
const event = 'beforeExit'

const legacySource = `import { Context } from 'cordis'

export const host = new Context()
export const cacheReads: boolean[] = []
export const reportExit = () => {}
export const clock = host.use((ctx) => { ctx.provide('reportClock', true) })
export const reporter = host.use({
  inject: ['reportClock'],
  apply(ctx) {
    void ctx.get('reportClock')
    const cache: { touch(): void } | undefined = ctx.get('reportCache')
    cacheReads.push(cache !== undefined)
    cache?.touch()
    process.on('beforeExit', reportExit)
  },
})
`

const ownedSource = `import { Context } from 'cordis'

export const host = new Context()
export const reportExit = () => {}
export const clock = host.use((ctx) => { ctx.provide('reportClock', true) })
export const reporter = host.use({
  inject: ['reportClock'],
  apply(ctx) {
    void ctx.get('reportClock')
    ctx.effect(() => {
      process.on('beforeExit', reportExit)
      return () => { process.off('beforeExit', reportExit) }
    })
  },
})
`

const lookalikeSource = `const process = { on(_name: string, _callback: () => void) {} }
const host = {
  use(apply: (ctx: { get(name: string): unknown }) => void) {
    apply({ get: () => undefined })
  },
}

host.use((ctx) => {
  ctx.get('reportCache')
  process.on('beforeExit', () => {})
})

export {}
`

const compilerOptions = {
  module: 'NodeNext',
  moduleResolution: 'NodeNext',
  target: 'ES2022',
  strict: true,
  skipLibCheck: true,
  types: ['node'],
  outDir: 'compiled',
}

function fixture(context) {
  const root = mkdtempSync(join(tmpdir(), 'cordis-native-migration-'))
  context.after(() => rmSync(root, { recursive: true, force: true }))
  const write = (path, text) => writeFileSync(join(root, path), text)
  mkdirSync(join(root, 'node_modules', '@types'), { recursive: true })
  symlinkSync(
    dirname(dirname(fromExample.resolve('cordis'))),
    join(root, 'node_modules', 'cordis'),
    'junction',
  )
  symlinkSync(
    dirname(fromRoot.resolve('@types/node/package.json')),
    join(root, 'node_modules', '@types', 'node'),
    'junction',
  )
  write('package.json', JSON.stringify({ type: 'module' }))
  write('legacy.ts', legacySource)
  write('owned.ts', ownedSource)
  write('lookalike.ts', lookalikeSource)
  write(
    'tsconfig.json',
    JSON.stringify({ compilerOptions, files: ['legacy.ts', 'owned.ts', 'lookalike.ts'] }),
  )
  write('tsconfig.clean.json', JSON.stringify({ compilerOptions, files: ['owned.ts', 'lookalike.ts'] }))
  return root
}

function runCheck(root, config, ...options) {
  const result = spawnSync(
    process.execPath,
    [cli, 'check', '--project', config, '--format', 'json', ...options],
    {
      cwd: root,
      encoding: 'utf8',
    },
  )
  if (result.error) throw result.error
  assert.equal(result.stderr, '', result.stderr)
  return { status: result.status, report: JSON.parse(result.stdout) }
}

function checkLocation(diagnostics, code, marker) {
  const found = diagnostics.filter((diagnostic) => diagnostic.code === code)
  assert.equal(found.length, 1, JSON.stringify(diagnostics))
  const lines = legacySource.split('\n')
  const line = lines.findIndex((text) => text.includes(marker))
  const markerColumn = lines[line].indexOf(marker) + 1
  const [diagnostic] = found
  assert.equal(diagnostic.file, 'legacy.ts')
  assert.equal(diagnostic.category, 'finding')
  assert.equal(diagnostic.line, line + 1)
  assert.ok(diagnostic.column >= markerColumn && diagnostic.column < markerColumn + marker.length)
}

function compile(root) {
  const path = join(root, 'tsconfig.json')
  const config = ts.readConfigFile(path, ts.sys.readFile)
  assert.equal(config.error, undefined)
  const parsed = ts.parseJsonConfigFileContent(config.config, ts.sys, root)
  const program = ts.createProgram(parsed.fileNames, parsed.options)
  const issues = [...parsed.errors, ...ts.getPreEmitDiagnostics(program)]
  assert.deepEqual(
    issues.map((issue) => ts.flattenDiagnosticMessageText(issue.messageText, '\n')),
    [],
  )
  assert.equal(program.emit().emitSkipped, false)
}

const listenerCount = (handler) =>
  process.listeners(event).filter((listener) => listener === handler).length

function restoreListener(handler) {
  while (listenerCount(handler)) process.off(event, handler)
}

test('native audit locates the undeclared startup snapshot and unowned listener in a genuine Cordis project', (context) => {
  const root = fixture(context)
  const result = runCheck(root, 'tsconfig.json', '--native')
  assert.equal(result.status, 1)
  assert.equal(result.report.mode, 'native')
  assert.equal(result.report.verdict, 'unknown')
  assert.equal(result.report.coverage.verified, 0)
  assert.ok(result.report.obligations.every(({ verdict }) => verdict === 'unknown'))
  checkLocation(result.report.diagnostics, 'CL4001', "ctx.get('reportCache')")
  checkLocation(result.report.diagnostics, 'CL4002', "process.on('beforeExit', reportExit)")
  assert.ok(
    result.report.diagnostics.some(({ code, category }) => code === 'CL4000' && category === 'unknown'),
  )
  assert.equal(result.report.diagnostics.filter(({ category }) => category === 'finding').length, 2)

  const clean = runCheck(root, 'tsconfig.clean.json', '--native')
  assert.equal(clean.status, 0)
  assert.equal(clean.report.verdict, 'unknown')
  assert.ok(clean.report.diagnostics.every(({ category }) => category === 'unknown'))
  const strict = runCheck(root, 'tsconfig.clean.json', '--native', '--strict')
  assert.equal(strict.status, 1)
  assert.equal(strict.report.verdict, 'unknown')
  assert.ok(strict.report.diagnostics.some(({ code }) => code === 'CL4000'))

  const planMode = runCheck(root, 'tsconfig.json', '--strict')
  assert.equal(planMode.status, 1)
  assert.ok(planMode.report.diagnostics.every(({ code }) => !code.startsWith('CL4')))
})

test('the native ESLint preset reports typed migration findings as warnings', async (context) => {
  const root = fixture(context)
  const { default: plugin } = await import(
    pathToFileURL(fromPlugin.resolve('eslint-plugin-cordis')).href
  )
  const eslint = new ESLint({
    cwd: root,
    overrideConfigFile: true,
    overrideConfig: [
      {
        ...plugin.configs.native,
        files: ['*.ts'],
        languageOptions: {
          parser,
          parserOptions: { project: './tsconfig.json', tsconfigRootDir: root },
        },
      },
    ],
  })
  const [legacy, owned, lookalike] = await eslint.lintFiles(['legacy.ts', 'owned.ts', 'lookalike.ts'])
  assert.equal(legacy.errorCount, 0)
  const findings = legacy.messages.filter((message) => /^CL400[12] /.test(message.message))
  assert.deepEqual(findings.map((message) => message.message.slice(0, 6)).sort(), ['CL4001', 'CL4002'])
  assert.ok(
    findings.every((message) => message.ruleId === 'cordis/native-lifecycle' && message.severity === 1),
  )
  assert.ok(
    [...owned.messages, ...lookalike.messages].every((message) => !/^CL400[12] /.test(message.message)),
  )
})

test('the flagged native Cordis source misses late service arrival and accumulates an actual listener on reload', async (context) => {
  const root = fixture(context)
  compile(root)
  const original = process.listeners(event)
  const legacy = await import(pathToFileURL(join(root, 'compiled', 'legacy.js')).href)
  let cache
  let cacheTouches = 0
  try {
    await legacy.clock
    await legacy.reporter
    assert.deepEqual(legacy.cacheReads, [false])
    assert.equal(listenerCount(legacy.reportExit), 1)
    cache = legacy.host.use((ctx) => {
      ctx.provide('reportCache', {
        touch() {
          cacheTouches++
        },
      })
    })
    await cache
    await legacy.reporter.await()
    assert.deepEqual(legacy.cacheReads, [false])
    assert.equal(cacheTouches, 0)

    await legacy.clock.restart()
    await legacy.reporter.await()
    assert.deepEqual(legacy.cacheReads, [false, true])
    assert.equal(cacheTouches, 1)
    assert.equal(listenerCount(legacy.reportExit), 2)
    await legacy.reporter.dispose()
    assert.equal(listenerCount(legacy.reportExit), 2)
  } finally {
    restoreListener(legacy.reportExit)
    await legacy.reporter.dispose()
    await cache?.dispose()
    await legacy.clock.dispose()
  }

  const owned = await import(pathToFileURL(join(root, 'compiled', 'owned.js')).href)
  try {
    await owned.clock
    await owned.reporter
    assert.equal(listenerCount(owned.reportExit), 1)
    await owned.clock.restart()
    await owned.reporter.await()
    assert.equal(listenerCount(owned.reportExit), 1)
    await owned.reporter.dispose()
    assert.equal(listenerCount(owned.reportExit), 0)
  } finally {
    restoreListener(owned.reportExit)
    await owned.reporter.dispose()
    await owned.clock.dispose()
  }
  assert.deepEqual(process.listeners(event), original)
})

test('native recovery recognizes a typed Cordis apply entry in the CLI and ESLint', async (context) => {
  const root = fixture(context)
  const source = `import { Context } from 'cordis'
const seen = new WeakSet()
const host = new Context()
host.use({
  inject: ['reportClock'],
  apply(ctx) {
    if (seen.has(ctx)) return
    seen.add(ctx)
    ctx.effect(() => () => {})
  },
})
`
  writeFileSync(join(root, 'recovery.ts'), source)
  writeFileSync(
    join(root, 'tsconfig.recovery.json'),
    JSON.stringify({ compilerOptions, files: ['recovery.ts'] }),
  )
  const { status, report } = runCheck(root, 'tsconfig.recovery.json', '--native')
  assert.equal(status, 1)
  const scoped = report.obligations.find(({ kind }) => kind === 'native-recovery')
  assert.equal(scoped.verdict, 'unknown')
  assert.equal(scoped.evidence.entry, 'cordis-registration')
  const guardLine = source.split('\n').findIndex((line) => line.includes('if (seen.has(ctx))')) + 1
  assert.equal(scoped.line, guardLine)
  assert.deepEqual(
    scoped.evidence.skipped.map(({ operation }) => operation),
    ['effect'],
  )

  const { default: plugin } = await import(
    pathToFileURL(fromPlugin.resolve('eslint-plugin-cordis')).href
  )
  const eslint = new ESLint({
    cwd: root,
    overrideConfigFile: true,
    overrideConfig: [
      {
        ...plugin.configs.native,
        files: ['*.ts'],
        languageOptions: {
          parser,
          parserOptions: { project: './tsconfig.recovery.json', tsconfigRootDir: root },
        },
      },
    ],
  })
  const [linted] = await eslint.lintFiles(['recovery.ts'])
  assert.equal(linted.errorCount, 0)
  const warning = linted.messages.find(({ message }) => message.startsWith('CL4003 '))
  assert.equal(warning.ruleId, 'cordis/native-lifecycle')
  assert.equal(warning.severity, 1)
  assert.equal(warning.line, guardLine)
})

test('native recovery authenticates a finite Node loader and rejects rebound inputs', (context) => {
  const root = realpathSync(fixture(context))
  const started = join(root, 'source-executed')
  const source = `import { createRequire as makeRequire } from 'node:module'
import { pathToFileURL as fileURL } from 'node:url'
import { writeFileSync } from 'node:fs'
writeFileSync(${JSON.stringify(started)}, 'executed')
const loader = makeRequire(new URL('./package.json', import.meta.url))
const { Context: Root } = await import(fileURL(loader.resolve('cordis')).href)
const host = new Root()
const seen = new WeakSet()
const key = 'reportClock'
host.use({
  inject: [key],
  apply(ctx) {
    if (seen.has(ctx)) return
    seen.add(ctx)
    ctx.effect(() => () => {})
  },
})`

  const foreign = join(root, 'foreign')
  const foreignPackage = join(foreign, 'node_modules', 'cordis')
  mkdirSync(foreignPackage, { recursive: true })
  writeFileSync(join(foreign, 'package.json'), '{"type":"module"}')
  writeFileSync(
    join(foreignPackage, 'package.json'),
    JSON.stringify({
      type: 'module',
      name: 'cordis',
      version: '4.0.0-rc.13',
      exports: { types: './index.d.ts', default: './index.js' },
    }),
  )
  writeFileSync(join(foreignPackage, 'index.js'), 'export class Context {}\nexport function then() {}')
  writeFileSync(
    join(foreignPackage, 'index.d.ts'),
    'export declare class Context { use(component: object): void }',
  )

  const variants = {
    valid: source,
    wrongSpecifier: source.replace("loader.resolve('cordis')", "loader.resolve('./index.js')"),
    wrongBuiltin: source.replace("'node:module'", "'node:fs'"),
    url: source.replace('const loader =', 'const URL = class {}; const loader ='),
    metaAssignment: source.replace(
      'const loader =',
      "import.meta.url = 'file:///different/source.mjs'; const loader =",
    ),
    metaEscape: source.replace(
      'const loader =',
      "Object.assign(import.meta, { url: 'file:///different/source.mjs' }); const loader =",
    ),
    resolver: source.replace(
      'const { Context:',
      "Object.defineProperty(loader, 'resolve', {value: () => ''}); const { Context:",
    ),
    resolverExport: source.replace('const loader =', 'export const loader ='),
    constructor: source.replace('const host =', 'Object.getPrototypeOf(Root); const host ='),
    constructorExport: source.replace('const { Context:', 'export const { Context:'),
    host: source.replace('const seen =', "Reflect.set(host, 'use', () => {}); const seen ="),
    hostExport: source.replace('const host =', 'export const host ='),
    openKey: source.replace('const key =', 'let key ='),
    uninitializedKey: source.replace("const key = 'reportClock'\n", '') + "\nconst key = 'reportClock'",
    thenable: source.replace("new URL('./package.json'", "new URL('./foreign/package.json'"),
  }
  const files = Object.entries(variants).map(([name, text]) => {
    const file = name + '.mjs'
    writeFileSync(join(root, file), text)
    return file
  })

  writeFileSync(
    join(root, 'tsconfig.loader.json'),
    JSON.stringify({
      compilerOptions: { ...compilerOptions, allowJs: true, checkJs: false, noEmit: true },
      files: [...files, fileURLToPath(new URL('./report-routes.test.mjs', import.meta.url))],
    }),
  )
  const { status, report } = runCheck(root, 'tsconfig.loader.json', '--native')
  assert.equal(status, 1)
  assert.equal(report.verdict, 'unknown')
  assert.equal(report.coverage.refuted, 0)
  assert.equal(existsSync(started), false)

  const recoveries = report.obligations.filter(({ kind }) => kind === 'native-recovery')
  assert.equal(recoveries.length, 2)
  const synthetic = recoveries.find(({ file }) => file === 'valid.mjs')
  const c2 = recoveries.find(({ file }) => file.endsWith('/tests/integration/report-routes.test.mjs'))
  assert.deepEqual(synthetic.evidence.injected, ['reportClock'])
  assert.deepEqual(c2.evidence.injected, ['reportWeb'])
  for (const recovery of [synthetic, c2]) {
    const { loader, skipped, entry } = recovery.evidence
    assert.equal(entry, 'cordis-registration')
    assert.equal(recovery.verdict, 'unknown')
    assert.deepEqual(
      skipped.map(({ operation }) => operation),
      ['effect'],
    )
    assert.equal(loader.kind, 'node-cordis-resolution')
    assert.equal(loader.package, 'cordis')
    assert.match(loader.version, /^4\./)
    assert.equal(resolve(root, loader.entryFile), realpathSync(fromExample.resolve('cordis')))
    assert.match(loader.entrySha256, /^[a-f0-9]{64}$/)
    assert.ok(loader.premises.includes('same-node-module-resolution'))
  }
  assert.equal(report.diagnostics.filter(({ code }) => code === 'CL4003').length, 2)

  // A JavaScript write to a global can affect the TypeScript symbol for every
  // source file in the program. Analyze this control in its own project.
  writeFileSync(
    join(root, 'replaced-url.mjs'),
    source.replace('const loader =', "globalThis['URL'] = class {}; const loader ="),
  )
  writeFileSync(
    join(root, 'tsconfig.replaced-url.json'),
    JSON.stringify({
      compilerOptions: { ...compilerOptions, allowJs: true, checkJs: false, noEmit: true },
      files: ['replaced-url.mjs'],
    }),
  )
  const replacedUrl = runCheck(root, 'tsconfig.replaced-url.json', '--native')
  assert.equal(replacedUrl.status, 0)
  assert.equal(
    replacedUrl.report.obligations.some(({ kind }) => kind === 'native-recovery'),
    false,
  )
})
