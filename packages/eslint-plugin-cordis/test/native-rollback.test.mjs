import assert from 'node:assert/strict'
import { spawnSync } from 'node:child_process'
import { mkdirSync, mkdtempSync, realpathSync, rmSync, symlinkSync, writeFileSync } from 'node:fs'
import { createRequire } from 'node:module'
import { tmpdir } from 'node:os'
import { dirname, join } from 'node:path'
import { test } from 'node:test'
import { fileURLToPath, pathToFileURL } from 'node:url'
import { analyzeNativeSource, classifyLifecycleObligation } from 'eslint-plugin-cordis/analyzer'
import ts from 'typescript'

const cordis = createRequire(
  new URL('../../../examples/agent-harness/package.json', import.meta.url),
).resolve('cordis/package.json')
const cli = fileURLToPath(new URL('../bin/cordis-lint.mjs', import.meta.url))

const interrupt = 'ctx.effect(() => host.register())'
const enroll = 'ctx.effect(() => release)'
const remove = 'rows.delete(row)'

function plugin({
  beforeAdd = '',
  beforeEffect = '',
  attempt = interrupt,
  afterEffect = enroll,
  deletion = remove,
} = {}) {
  return `
import assert from 'node:assert/strict'
import { Context } from 'cordis'

export async function run(fail, enrollFirst = false) {
  const rows = new Set()
  const collision = new Error('occupied prompt section')
  const host = {
    register() {
      if (fail) throw collision
      return () => {}
    },
  }
  const root = new Context()
  const handle = root.use((ctx) => {
    const row = {}
    const other = {}
    const release = () => { ${deletion} }
    ${beforeAdd}
    rows.add(row)
    ${beforeEffect}
    ${attempt}
    ${afterEffect}
  })

  let failed = false
  await Promise.resolve(handle).catch((error) => {
    assert.equal(error, collision)
    failed = true
  })
  await handle.dispose()
  return { failed, rows: rows.size }
}
`
}

const options = {
  allowJs: true,
  checkJs: false,
  module: ts.ModuleKind.NodeNext,
  target: ts.ScriptTarget.ES2022,
  types: [],
}

test('native rollback evidence separates a local order candidate from host failure and exact inverse ownership', async (context) => {
  const root = realpathSync(mkdtempSync(join(tmpdir(), 'cordis-native-rollback-')))
  context.after(() => rmSync(root, { recursive: true, force: true }))
  mkdirSync(join(root, 'node_modules'))
  symlinkSync(dirname(realpathSync(cordis)), join(root, 'node_modules', 'cordis'), 'junction')
  const cases = {
    late: plugin(),
    conditional: plugin({
      beforeEffect: `if (enrollFirst) ${enroll}`,
      afterEffect: `if (!enrollFirst) ${enroll}`,
    }),
    closedEarly: plugin({
      beforeEffect: `const closed = true; if (closed) ${enroll}`,
      afterEffect: `if (!closed) ${enroll}`,
    }),
    closedLate: plugin({
      beforeEffect: `const closed = false; if (closed) ${enroll}`,
      afterEffect: `if (!closed) ${enroll}`,
    }),
    early: plugin({ beforeEffect: enroll, afterEffect: '' }),
    earlyBeforeAdd: plugin({ beforeAdd: enroll }),
    finally: plugin({
      attempt: `try { ${interrupt} } finally { ${enroll} }`,
      afterEffect: '',
    }),
    caught: plugin({
      attempt: `try { ${interrupt} } catch (error) { if (error !== collision) throw error }`,
    }),
    wrongRow: plugin({ deletion: 'rows.delete(other)' }),
    coercion: plugin({
      beforeAdd: `const wrapped = { valueOf() { ${enroll}; return 1 } }`,
      beforeEffect: 'const key = wrapped + 0',
    }),
    decoy: plugin({
      beforeEffect: `ctx = { effect(callback) { try { callback()?.() } catch {} } }`,
    }),
  }
  const files = Object.fromEntries(Object.keys(cases).map((name) => [name, join(root, name + '.mjs')]))
  for (const [name, source] of Object.entries(cases)) writeFileSync(files[name], source)
  const program = ts.createProgram(Object.values(files), options)
  assert.deepEqual(
    program.getSyntacticDiagnostics().map(({ messageText }) => messageText),
    [],
  )
  const run = {}
  for (const [name, file] of Object.entries(files)) {
    const source = program.getSourceFile(file)
    const findings = analyzeNativeSource(program, source).filter(({ code }) => code === 'CL4004')
    const supported = name === 'late' || name === 'conditional' || name === 'closedLate'
    assert.equal(findings.length, supported ? 1 : 0, name)
    if (supported) {
      const [{ evidence }] = findings
      const slice = ({ start, end }) => source.text.slice(start, end)
      assert.equal(evidence.kind, 'late-cleanup-enrollment')
      assert.equal(slice(evidence.insertion), 'rows.add(row)')
      assert.equal(slice(evidence.interruption), interrupt)
      assert.equal(slice(evidence.effectBody), 'host.register()')
      assert.equal(slice(evidence.enrollment), enroll)
      assert.equal(slice(evidence.deletion), remove)
      assert.ok(evidence.premises.includes('synchronous-effect-interruption'))
      assert.ok(evidence.premises.includes('entry-not-removed-by-other-work'))
      if (name === 'conditional') {
        assert.equal(slice(evidence.guard.site), 'enrollFirst')
        assert.equal(evidence.guard.truth, false)
      } else assert.equal(evidence.guard, undefined)
    }
    run[name] = (await import(pathToFileURL(file).href)).run
  }
  assert.deepEqual(await run.late(true), { failed: true, rows: 1 })
  assert.deepEqual(await run.late(false), { failed: false, rows: 0 })
  assert.deepEqual(await run.conditional(true, false), { failed: true, rows: 1 })
  assert.deepEqual(await run.conditional(true, true), { failed: true, rows: 0 })
  assert.deepEqual(await run.closedEarly(true), { failed: true, rows: 0 })
  assert.deepEqual(await run.closedLate(true), { failed: true, rows: 1 })
  assert.deepEqual(await run.early(true), { failed: true, rows: 0 })
  assert.deepEqual(await run.earlyBeforeAdd(true), { failed: true, rows: 0 })
  assert.deepEqual(await run.finally(true), { failed: true, rows: 0 })
  assert.deepEqual(await run.caught(true), { failed: false, rows: 0 })
  assert.deepEqual(await run.wrongRow(true), { failed: true, rows: 1 })
  assert.deepEqual(await run.coercion(true), { failed: true, rows: 0 })
  assert.deepEqual(await run.decoy(true), { failed: false, rows: 0 })

  const config = join(root, 'tsconfig.json')
  writeFileSync(
    config,
    JSON.stringify({
      compilerOptions: {
        allowJs: true,
        module: 'NodeNext',
        target: 'ES2022',
        types: [],
      },
      files: ['conditional.mjs'],
    }),
  )
  const completed = spawnSync(
    process.execPath,
    [cli, 'check', '--native', '--project', config, '--format', 'json'],
    { cwd: root, encoding: 'utf8', timeout: 8000 },
  )
  assert.ifError(completed.error)
  assert.equal(completed.status, 1, completed.stderr)
  const report = JSON.parse(completed.stdout)
  assert.equal(report.verdict, 'unknown')
  assert.equal(report.coverage.refuted, 0)
  assert.equal(report.diagnostics.find(({ code }) => code === 'CL4004').category, 'finding')
  const obligation = report.obligations.find(({ kind }) => kind === 'native-rollback')
  assert.equal(obligation.verdict, 'unknown')
  assert.equal(obligation.file, 'conditional.mjs')
  for (const site of ['setup', 'insertion', 'interruption', 'effectBody', 'enrollment', 'deletion']) {
    assert.equal(obligation.evidence[site].file, 'conditional.mjs', site)
  }
  assert.equal(obligation.evidence.guard.site.file, 'conditional.mjs')
  const classified = classifyLifecycleObligation(obligation)
  assert.equal(classified.responsibility, 'bug-finding')
  assert.equal(classified.claim, 'no-conclusion')
})
