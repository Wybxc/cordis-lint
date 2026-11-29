import assert from 'node:assert/strict'
import { mkdtempSync, rmSync, writeFileSync } from 'node:fs'
import { join } from 'node:path'
import { test } from 'node:test'
import { fileURLToPath, pathToFileURL } from 'node:url'
import { analyzeEffectsSource } from 'eslint-plugin-cordis/analyzer'
import ts from 'typescript'

const directory = fileURLToPath(new URL('.', import.meta.url))

test('a sealed named ESM helper forwards owned work while mutable, TDZ and CommonJS paths stay open', async (context) => {
  const root = mkdtempSync(join(directory, '.cordis-test-esm-flow-'))
  context.after(() => rmSync(root, { recursive: true, force: true }))
  const helpers = `
type Work<T> = () => Promise<T>
type Begin<T> = (work: Work<T>) => Promise<T>

export async function launch<T>(begin: Begin<T>, work: Work<T>): Promise<T> {
  return await begin(work)
}

export async function mutable<T>(begin: Begin<T>, work: Work<T>): Promise<T> {
  return await begin(work)
}
// @ts-expect-error An ES module function declaration is a writable JS binding.
mutable = async () => { throw new Error('replaced') }

export const ordinaryConst = async <T>(begin: Begin<T>, work: Work<T>): Promise<T> => begin(work)

export async function selected<T>(this: unknown, begin: Begin<T>, work: Work<T>): Promise<T> {
  if (this) return await begin(work)
  return await work()
}
`
  const entries = {
    'helper.ts': helpers,
    'barrel.ts': `import { launch } from './helper.js'
export { launch as forward }
export { mutable, ordinaryConst, selected } from './helper.js'`,
    'bridge.cts': "export { launch as legacy } from './helper.js'",
    'star.ts': "export * from './bridge.cjs'",
    'main.ts': `
import { callback, createLifecycleRuntime, defineComponent, defineService } from 'cordis-safe'
import { forward, mutable, ordinaryConst } from './barrel.js'
import * as authored from './barrel.js'
import * as common from './bridge.cjs'
import type * as typeNamespace from './barrel.js'
import { legacy } from './bridge.cjs'
import { legacy as buried } from './star.js'
import { type forward as erased } from './barrel.js'
const Routes = defineService('routes', { get: callback<[string], string, string>() })
const Provider = defineComponent({ name: 'provider', exports: [Routes] }, ctx => ctx.provide(Routes))
const Handler = defineComponent({ name: 'handlers', requires: [Routes] }, ctx => {
  const routes = ctx.use(Routes)
  routes.get('known', (input, scope) => {
    const enter = forward
    return enter(scope.withScope, async () => input + '!')
  })
  routes.get('namespace', (input, scope) =>
    authored.forward(scope.withScope, async () => input + '?'))
  routes.get('namespace-alias', (input, scope) => {
    const enter = authored['forward']
    return enter(scope.withScope, async () => input + '.')
  })
  routes.get('namespace-receiver', (input, scope) =>
    authored.selected(scope.withScope, async () => input))
  routes.get('namespace-mutable', (input, scope) =>
    authored.mutable(scope.withScope, async () => input))
  routes.get('namespace-commonjs', (input, scope) =>
    common.legacy(scope.withScope, async () => input))
  routes.get('namespace-type-only', (input, scope) => {
    // @ts-expect-error The namespace import is erased.
    return typeNamespace.forward(scope.withScope, async () => input)
  })
  routes.get('namespace-impostor', (input, scope) => {
    const authored = { get forward() { return forward } }
    return authored.forward(scope.withScope, async () => input)
  })
  routes.get('stale', (input, scope) => {
    const tryBefore = () => later(scope.withScope, async () => input)
    const result = tryBefore()
    const later = forward
    return result
  })
  routes.get('mutable', (input, scope) => mutable(scope.withScope, async () => input))
  routes.get('const-module', (input, scope) => ordinaryConst(scope.withScope, async () => input))
  routes.get('commonjs', (input, scope) => legacy(scope.withScope, async () => input))
  routes.get('star-commonjs', (input, scope) => buried(scope.withScope, async () => input))
  routes.get('type-only', (input, scope) => {
    // @ts-expect-error A type-only import has no runtime binding.
    return erased(scope.withScope, async () => input)
  })
})
export function mount() {
  const runtime = createLifecycleRuntime({ roots: [Provider, Handler], traceLifecycle: true })
  const provider = runtime.install(Provider, undefined)
  const handler = runtime.install(Handler, undefined)
  return {
    runtime, routes: runtime.bind(Routes),
    async close() { await runtime.dispose(handler); await runtime.dispose(provider) },
  }
}
`,
  }
  const files = Object.keys(entries).map((name) => join(root, name))
  for (const [name, source] of Object.entries(entries)) writeFileSync(join(root, name), source)
  const program = ts.createProgram(files, {
    module: ts.ModuleKind.NodeNext,
    target: ts.ScriptTarget.ES2022,
    strict: true,
  })
  assert.deepEqual(
    ts.getPreEmitDiagnostics(program).map(({ messageText }) => messageText),
    [],
  )
  const source = program.getSourceFile(join(root, 'main.ts'))
  const report = analyzeEffectsSource(program, source)
  const facts = report.obligations.filter(
    ({ check, verdict }) => check === 'async-work-ownership' && verdict === 'verified',
  )
  assert.equal(facts.length, 3)
  for (const fact of facts) {
    assert.equal(fact.evidence.admission, 'conditional-on-success')
    assert.equal(fact.evidence.ownership, 'framework-child')
    assert.equal(fact.evidence.site.file, join(root, 'helper.ts'))
    assert.equal(fact.evidence.helpers[0].file, source.fileName)
    assert.match(
      source.text.split('\n')[fact.evidence.helpers[0].line - 1],
      /(?:enter|authored\.forward)\(scope\.withScope/,
    )
  }

  assert.equal(program.emit().emitSkipped, false)
  const { mount } = await import(pathToFileURL(join(root, 'main.js')).href)
  const live = mount()
  try {
    assert.deepEqual(await live.routes.get('known', 'hello'), { kind: 'value', value: 'hello!' })
    const trace = live.runtime.takeLifecycleTrace()
    assert.equal(trace.filter(({ kind }) => kind === 'local-scope').length, 1)
    for (const [key, value] of [
      ['namespace', 'hello?'],
      ['namespace-alias', 'hello.'],
    ]) {
      assert.deepEqual(await live.routes.get(key, 'hello'), { kind: 'value', value })
      assert.equal(
        live.runtime.takeLifecycleTrace().filter(({ kind }) => kind === 'local-scope').length,
        1,
      )
    }
    await assert.rejects(live.routes.get('stale', 'hello'), ReferenceError)
    assert.equal(
      live.runtime.takeLifecycleTrace().some(({ kind }) => kind === 'local-scope'),
      false,
    )
  } finally {
    await live.close()
  }
})
