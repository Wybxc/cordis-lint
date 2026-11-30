import assert from 'node:assert/strict'
import { mkdtempSync, readFileSync, rmSync, writeFileSync } from 'node:fs'
import { join } from 'node:path'
import { test } from 'node:test'
import { fileURLToPath } from 'node:url'
import { analyzeEffectsSource, classifyLifecycleObligation } from 'eslint-plugin-cordis/analyzer'
import ts from 'typescript'
import parser from '@typescript-eslint/parser'
import { Linter } from 'eslint'
import plugin from 'eslint-plugin-cordis'

const factory = `
import { open } from 'node:fs/promises'
export async function obtain(filePath: string, audit: (value: unknown) => void, signal: AbortSignal) {
  signal.throwIfAborted()
  const handle = await open(filePath, 'r')
  try {
    audit('opened')
  } catch (cause) {
    try {
      await handle.close()
    } catch (cleanup) {
      throw new AggregateError([cause, cleanup], 'setup and cleanup failed', { cause })
    }
    throw cause
  }
  return {
    async read() { return await handle.readFile('utf8') },
    async close() {
      await handle.close()
      audit('closed')
    },
  }
}
`

const throwing = `
import { open } from 'node:fs/promises'
export async function obtain(
  filePath: string,
  audit: (value: unknown) => void,
  signal: AbortSignal,
): Promise<{ read(): Promise<string>; close(): Promise<void> }> {
  signal.throwIfAborted()
  const handle = await open(filePath, 'r')
  throw 'setup failed'
}
`

const controls = {
  exact: factory,
  'literal-throw': throwing,
  'computed-throw': throwing.replace("throw 'setup failed'", "throw audit('setup failed')"),
  'intervening-work': throwing.replace("throw 'setup failed'", "audit(handle)\n  throw 'setup failed'"),
  'finally-closes': throwing.replace(
    "throw 'setup failed'",
    "try { throw 'setup failed' } finally { await handle.close() }",
  ),
  'dropped-compensation': factory.replace('      await handle.close()', '      void handle.close()'),
  'lost-cleanup-error': factory.replace('[cause, cleanup]', '[cause, cause]'),
  'shadowed-error': factory.replace(
    'export async function',
    "const AggregateError = class extends Error { constructor(..._args: unknown[]) { super('fake') } }\nexport async function",
  ),
  'setup-retains-file': factory.replace("audit('opened')", 'audit(handle)'),
  'release-other-kind': factory.replace(
    '    async close() {\n      await handle.close()',
    '    async close() {\n      void handle.close()',
  ),
  'borrow-escapes': factory.replace(
    "async read() { return await handle.readFile('utf8') }",
    "async read() { audit(() => handle.stat()); return await handle.readFile('utf8') }",
  ),
  'lease-receiver-escapes': factory.replace(
    "async read() { return await handle.readFile('utf8') }",
    "async read() { audit(this); return await handle.readFile('utf8') }",
  ),
}

test('managed file handoff requires same-handle compensation, a fresh lease and exact inverse', (context) => {
  const folder = mkdtempSync(join(fileURLToPath(new URL('.', import.meta.url)), '.handoff-'))
  context.after(() => rmSync(folder, { recursive: true, force: true }))
  const variants = Object.keys(controls)
  for (const name of variants) {
    writeFileSync(join(folder, name + '.ts'), controls[name])
  }
  writeFileSync(
    join(folder, 'main.ts'),
    `
import { callback, defineComponent, defineService, operation } from 'cordis-safe'
${variants.map((name, index) => `import { obtain as lease${index} } from './${name}.js'`).join('\n')}
const Input = defineService('input', { read: operation<() => Promise<string>>() })
const Routes = defineService('routes', { get: callback<[string], string, string>() })
const audit = (event: unknown) => event
defineComponent({ name: 'routes', requires: [Routes], resources: [Input] }, (ctx) => {
  const routes = ctx.use(Routes)
${variants
  .map(
    (name, index) => `  routes.get('${name}', async (path, scope) => {
    const file = await scope.acquire(Input, {
      acquire: signal => lease${index}(path, audit, signal),
      release: lease => lease.close(),
    })
    return file.read()
  })`,
  )
  .join('\n')}
  routes.get('detached inverse', async (path, scope) => {
    const file = await scope.acquire(Input, {
      acquire: signal => lease0(path, audit, signal),
      release: lease => { void lease.close() },
    })
    return file.read()
  })
})
`,
  )
  const filename = join(folder, 'main.ts')
  const program = ts.createProgram([filename], {
    module: ts.ModuleKind.NodeNext,
    target: ts.ScriptTarget.ES2022,
    strict: true,
    types: ['node'],
  })
  assert.deepEqual(
    ts.getPreEmitDiagnostics(program).map(({ messageText }) => messageText),
    [],
  )
  const report = analyzeEffectsSource(program, program.getSourceFile(filename))
  const handoffs = report.obligations.filter(({ check }) => check === 'native-file-handoff')
  assert.equal(handoffs.length, variants.length)
  for (const [index, handoff] of handoffs.entries()) {
    assert.equal(handoff.evidence.acquisition.file, join(folder, variants[index] + '.ts'))
    assert.equal(handoff.evidence.acquireCall.file, filename)
    assert.deepEqual(handoff.evidence.assumptions, [
      'standard-node-file-intrinsics',
      'standard-js-intrinsics',
    ])
    const expected =
      variants[index] === 'exact'
        ? 'verified'
        : variants[index] === 'literal-throw'
          ? 'refuted'
          : 'unknown'
    assert.equal(handoff.verdict, expected, variants[index])
  }
  const [checked] = handoffs
  assert.equal(checked.conditionalOn, 'native-file-opened')
  assert.equal(checked.evidence.disposition, 'protected-transfer')
  assert.equal(classifyLifecycleObligation(checked).claim, 'protected-file-handoff')
  assert.ok(checked.evidence.compensation.line < checked.evidence.transfer.line)
  assert.ok(checked.evidence.transfer.line < checked.evidence.release.line)
  const abandoned = handoffs[variants.indexOf('literal-throw')]
  assert.equal(abandoned.conditionalOn, 'native-file-opened')
  assert.equal(abandoned.evidence.disposition, 'abandoned-before-transfer')
  assert.equal(classifyLifecycleObligation(abandoned).claim, 'abandoned-file-handoff-witness')
  assert.equal(abandoned.evidence.boundary.line, abandoned.evidence.acquisition.line + 1)
  assert.equal(abandoned.evidence.thrown.line, abandoned.evidence.boundary.line)
  assert.equal(abandoned.evidence.thrown.column, abandoned.evidence.boundary.column + 'throw '.length)
  assert.equal(abandoned.evidence.boundary.file, abandoned.evidence.acquisition.file)
  assert.ok(Object.isFrozen(abandoned.evidence.thrown))
  const handoffDiagnostics = report.diagnostics.filter(({ stableCode }) => stableCode === 'CL6011')
  assert.equal(handoffDiagnostics.length, 1)
  assert.equal(handoffDiagnostics[0].category, 'refusal')
  assert.equal(handoffDiagnostics[0].file, filename)
  assert.equal(handoffDiagnostics[0].line, abandoned.evidence.scopeCall.line)

  const linter = new Linter({ cwd: fileURLToPath(new URL('..', import.meta.url)) })
  const eslint = linter.verify(
    readFileSync(filename, 'utf8'),
    [
      {
        ...plugin.configs.effects,
        files: ['**/*.ts'],
        languageOptions: { parser, parserOptions: { programs: [program] } },
      },
    ],
    filename,
  )
  const [finding, ...duplicates] = eslint.filter(({ message }) => message.startsWith('CL6011 '))
  assert.deepEqual(duplicates, [])
  assert.equal(finding.ruleId, 'cordis/direct-effects')
  assert.equal(finding.line, handoffDiagnostics[0].line)
  assert.equal(finding.column, handoffDiagnostics[0].column)

  for (const handoff of handoffs.filter(({ verdict }) => verdict === 'unknown')) {
    assert.equal(handoff.evidence.disposition, 'unresolved')
    assert.ok(handoff.evidence.boundary.line >= handoff.evidence.acquisition.line)
  }
})
