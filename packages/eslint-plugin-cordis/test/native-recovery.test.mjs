import assert from 'node:assert/strict'
import { spawnSync } from 'node:child_process'
import { mkdtempSync, realpathSync, rmSync, writeFileSync } from 'node:fs'
import { tmpdir } from 'node:os'
import { join } from 'node:path'
import test from 'node:test'
import { fileURLToPath } from 'node:url'
import { analyzeNativeSource } from 'eslint-plugin-cordis/analyzer'
import ts from 'typescript'

const declaration = 'const seen = new WeakSet()'
const prefix = 'export const inject = ["provider"]'
const setup = 'ctx.inject(["webServer", "settings"], () => {})'

function plugin({
  top = declaration,
  guard = 'if (seen.has(ctx)) return',
  mark = 'seen.add(ctx)',
  body = '',
  work = setup,
} = {}) {
  return `${top}
${prefix}
export function apply(ctx) {
  ${body}
  ${guard}
  ${mark}
  ${work}
}`
}

test('native setup guards report exact source effects and leave deployment validity unknown', (context) => {
  const root = realpathSync(mkdtempSync(join(tmpdir(), 'cordis-native-recovery-')))
  context.after(() => rmSync(root, { recursive: true, force: true }))
  const cases = {
    sticky: plugin({ guard: 'if (seen.has(ctx)) { ctx.logger?.warn?.("already run"); return }' }),
    alias: plugin({
      body: 'const original = ctx',
      guard: 'if (seen.has(original)) return',
      work: 'original.effect(() => () => {})',
    }),
    repair: plugin({ guard: 'if (seen.has(ctx)) { ctx.effect(() => () => {}); return }' }),
    delete: plugin({ body: 'ctx.effect(() => () => seen.delete(ctx))' }),
    export: plugin({ top: declaration + '\nexport { seen }' }),
    passed: plugin({ body: 'ctx.retain(seen)' }),
    changedMethod: plugin({ body: 'Object.defineProperty(seen, "has", { value: () => false })' }),
    modifiedPrototype: plugin({
      top: declaration + '\nObject.defineProperty(WeakSet.prototype, "has", { value: () => false })',
    }),
    custom: plugin({
      top: 'const WeakSet = class { has() { return false } add() {} }; ' + declaration,
    }),
    local: plugin({ top: '', body: declaration }),
    differentKey: plugin({ body: 'const key = {}', mark: 'seen.add(key)' }),
    rebound: plugin({ body: 'ctx = ctx.parent' }),
    copied: plugin({ body: 'const alias = seen', guard: 'if (alias.has(ctx)) return' }),
    dynamicLexical: plugin({ body: 'eval("seen.delete(ctx)")' }),
    noReturn: plugin({ guard: 'if (seen.has(ctx)) ctx.logger?.warn?.("already run")' }),
    unused: plugin({ work: 'ctx.logger?.info?.("hello")' }),
    utility: plugin().replace(prefix, ''),
    reboundExport: plugin() + '\napply = () => {}',
    uninitializedKey: plugin({
      guard: 'if (seen.has(original)) return',
      mark: 'seen.add(original)',
      work: setup + '; const original = ctx',
    }),
  }
  const files = Object.fromEntries(Object.keys(cases).map((name) => [name, join(root, name + '.mjs')]))
  for (const [name, source] of Object.entries(cases)) writeFileSync(files[name], source)
  const options = {
    allowJs: true,
    checkJs: false,
    noEmit: true,
    module: ts.ModuleKind.NodeNext,
    target: ts.ScriptTarget.ES2022,
    types: [],
  }
  const program = ts.createProgram(Object.values(files), options)
  for (const [name, file] of Object.entries(files)) {
    const source = program.getSourceFile(file)
    const findings = analyzeNativeSource(program, source)
    const expected = name === 'sticky' || name === 'alias' ? 1 : 0
    assert.equal(findings.length, expected, name)
    if (!expected) continue
    const [finding] = findings
    assert.equal(finding.code, 'CL4003')
    assert.match(source.text.slice(finding.start, finding.end), /^if \(seen\.has\(/)
    assert.equal(finding.evidence.entry, 'plugin-exports')
    assert.deepEqual(finding.evidence.injected, ['provider'])
    assert.ok(finding.evidence.premises.includes('same-context-object'))
    assert.ok(finding.evidence.premises.includes('required-setup-retired'))
    assert.ok(Object.isFrozen(finding.evidence.skipped))
    assert.ok(Object.isFrozen(finding.evidence.cache))
    assert.deepEqual(
      finding.evidence.skipped.map(({ operation }) => operation),
      [name === 'alias' ? 'effect' : 'inject'],
    )
    if (name === 'sticky')
      assert.deepEqual(finding.evidence.skipped[0].dependencies, ['webServer', 'settings'])
  }

  const config = join(root, 'tsconfig.json')
  writeFileSync(
    config,
    JSON.stringify({
      compilerOptions: {
        allowJs: true,
        checkJs: false,
        module: 'NodeNext',
        target: 'ES2022',
        types: [],
      },
      files: ['sticky.mjs'],
    }),
  )
  const cli = fileURLToPath(new URL('../bin/cordis-lint.mjs', import.meta.url))
  const result = spawnSync(
    process.execPath,
    [cli, 'check', '--native', '--project', config, '--format', 'json'],
    {
      cwd: root,
      encoding: 'utf8',
      timeout: 5000,
    },
  )
  assert.ifError(result.error)
  assert.equal(result.status, 1, result.stderr)
  const report = JSON.parse(result.stdout)
  assert.equal(report.verdict, 'unknown')
  assert.equal(report.coverage.refuted, 0)
  assert.equal(report.diagnostics.find(({ code }) => code === 'CL4003').category, 'finding')
  const obligation = report.obligations.find(({ kind }) => kind === 'native-recovery')
  assert.equal(obligation.verdict, 'unknown')
  assert.equal(obligation.file, 'sticky.mjs')
  assert.equal(obligation.evidence.cache.file, 'sticky.mjs')
  assert.equal(obligation.evidence.insertion.file, 'sticky.mjs')
  assert.equal(obligation.evidence.skipped[0].site.file, 'sticky.mjs')
})
