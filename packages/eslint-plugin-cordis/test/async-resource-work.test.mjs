import assert from 'node:assert/strict'
import { mkdtempSync, rmSync, writeFileSync } from 'node:fs'
import { join } from 'node:path'
import test from 'node:test'
import { fileURLToPath } from 'node:url'
import { analyzeEffectsSource } from 'eslint-plugin-cordis/analyzer'
import ts from 'typescript'

const files = {
  'join.ts': `
export async function join(work: () => Promise<number>): Promise<number> {
  try { return await work() }
  catch (cause) { if (cause instanceof Error) return 0; throw cause }
}

declare function retain(work: () => Promise<number>): void
export async function escape(work: () => Promise<number>): Promise<number> {
  try { return await work() }
  catch (cause) {
    class Holder extends (retain(work), Object) {}
    return 0
  }
}

export async function mutable(work: () => Promise<number>): Promise<number> {
  try { return await work() }
  catch { return 0 }
}
// @ts-expect-error The emitted binding is writable.
mutable = async (work) => { void work(); return 0 }
`,
  'forward.ts': "export { join as wrapped, escape, mutable } from './join.js'",
  'main.ts': `
import { callback, defineComponent, defineService, operation } from 'cordis-safe'
import { wrapped, escape, mutable } from './forward.js'

const File = defineService('owned file', { size: operation<() => number>() })
const Routes = defineService('routes', { go: callback<[string], string, number>() })
const driver = { acquire: () => ({ size: () => 3 }), release() {} }
const join = wrapped
defineComponent({ name: 'routes', requires: [Routes], resources: [File] }, ctx => {
  const routes = ctx.use(Routes)
  routes.go('direct', async (_request, scope) => {
    const { acquire } = scope
    const file = await acquire(File, driver)
    return file.size()
  })
  routes.go('joined', (_request, scope) =>
    join(async () => {
      const file = await scope.acquire(File, driver)
      return file.size()
    }),
  )
  routes.go('escape', (_request, scope) =>
    escape(async () => {
      const file = await scope.acquire(File, driver)
      return file.size()
    }),
  )
  routes.go('mutable', (_request, scope) =>
    mutable(async () => {
      const file = await scope.acquire(File, driver)
      return file.size()
    }),
  )
  routes.go('discarded', (_request, scope) => {
    void join(async () => (await scope.acquire(File, driver)).size())
    return 0
  })
  routes.go('lookalike', (_request, scope) => {
    const substituted = { acquire: () => ({ size: () => 0 }) } as unknown as typeof scope
    void substituted.acquire(File, driver)
    return 0
  })
})
`,
}

test('authentic resource work propagates through a joined callback in another module', (context) => {
  const root = mkdtempSync(join(fileURLToPath(new URL('.', import.meta.url)), '.cordis-test-resource-'))
  context.after(() => rmSync(root, { recursive: true, force: true }))
  for (const [name, text] of Object.entries(files)) writeFileSync(join(root, name), text)
  const main = join(root, 'main.ts')
  const program = ts.createProgram([main], {
    module: ts.ModuleKind.NodeNext,
    target: ts.ScriptTarget.ES2022,
    strict: true,
    types: ['node'],
  })
  assert.deepEqual(
    ts.getPreEmitDiagnostics(program).map((item) => item.messageText),
    [],
  )
  const report = analyzeEffectsSource(program, program.getSourceFile(main))
  const lines = files['main.ts'].split('\n')
  const facts = report.obligations.filter(({ check }) => check === 'async-work-ownership')
  assert.deepEqual(
    facts.map(({ verdict }) => verdict),
    ['verified', 'verified', 'unknown', 'unknown'],
  )
  const [direct, joined] = facts
  for (const obligation of [direct, joined]) {
    assert.equal(obligation.evidence.ownership, 'framework-resource')
    assert.equal(obligation.conditionalOn, 'admitted-invocation')
    assert.equal(obligation.evidence.admission, 'conditional-on-success')
  }
  assert.equal(direct.evidence.helpers.length, 0)
  assert.equal(joined.evidence.helpers.length, 1)
  assert.match(lines[joined.line - 1], /join\(async/)
  assert.match(lines[joined.evidence.site.line - 1], /scope\.acquire/)
  assert.match(lines[facts[2].line - 1], /void join/)
  assert.match(lines[facts[3].line - 1], /substituted\.acquire/)
})
