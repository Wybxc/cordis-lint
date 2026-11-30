import assert from 'node:assert/strict'
import { mkdtempSync, rmSync, writeFileSync } from 'node:fs'
import { join } from 'node:path'
import { test } from 'node:test'
import { fileURLToPath } from 'node:url'
import { analyzeEffectsSource } from 'eslint-plugin-cordis/analyzer'
import ts from 'typescript'

const definition = `
import { open as hostOpen, type FileHandle } from 'node:fs/promises'
import { callback, defineComponent, defineService } from 'cordis-safe'
const Routes = defineService('native file probes', {
  read: callback<[string], string, string>(),
})
async function wait(opening: Promise<FileHandle>, _after: unknown) {
  const file = await opening
  try { return await file.readFile('utf8') } finally { await file.close() }
}
function fail(): never { throw new Error('abrupt argument') }
declare function observe(input: unknown): void

defineComponent({ name: 'native file owner', requires: [Routes] }, ctx => {
  const routes = ctx.use(Routes)
  routes.read('throw before helper entry', (path) => {
    const pending = hostOpen(path, 'r') // abrupt
    return wait(pending, fail())
  })
  routes.read('tracked future binding', (path, scope) => {
    void scope.withScope(async () => {
      await Promise.resolve()
      const file = await pending
      await file.close()
    })
    const pending = hostOpen(path, 'r') // earlier-owner
    return 'queued'
  })
  routes.read('child through a detached helper', (path, scope) => {
    const own = (body: () => Promise<void>) => scope.withScope(body)
    const launch = async (register: typeof own) => {
      void register(async () => {
        await Promise.resolve()
        const file = await pending
        await file.close()
      })
      const pending = hostOpen(path, 'r') // helper-owner
      return pending
    }
    void launch(own)
    return 'queued'
  })
  routes.read('same token through alias', async (path) => {
    const pending = hostOpen(path, 'r') // alias
    const promise = pending
    const file = await promise
    await file.close()
    return 'done'
  })
  routes.read('join after pending nested completion', async (path) => {
    const pending = hostOpen(path, 'r') // finally-join
    try {
      { if (true) return 'from try' }
    } finally {
      const file = await pending
      await file.close()
    }
    return 'done'
  })
  routes.read('join after a caught failure', async (path) => {
    const pending = hostOpen(path, 'r') // catch-join
    try {
      throw 0
    } catch (caught) {
      return 'handled'
    } finally {
      const file = await pending // catch-join-boundary
      await file.close()
    }
  })
  routes.read('unknown catch before finalizer', async (path) => {
    const pending = hostOpen(path, 'r') // catch-opaque
    try {
      throw 0
    } catch {
      observe(path)
      return 'handled'
    } finally {
      const file = await pending
      await file.close()
    }
  })
  routes.read('opaque prefix before finalizer', async (path) => {
    const pending = hostOpen(path, 'r') // finally-open
    try {
      observe(path)
      return 'from try'
    } finally {
      const file = await pending
      await file.close()
    }
  })
  routes.read('detached through alias', (path) => {
    const pending = hostOpen(path, 'r') // dropped
    const saved = pending
    return 'queued'
  })
  routes.read('overwritten own record', (path) => {
    const work = { pending: hostOpen(path, 'r') }
    work.pending = hostOpen(path, 'r')
    return wait(work.pending, 'preview')
  })
  routes.read('same-shaped ordinary method', (path) => {
    const open = (path: string, mode: string) => Promise.resolve(path + mode)
    void open(path, 'r')
    return 'different'
  })
  routes.read('unreachable', path => {
    if (false) void hostOpen(path, 'r')
    return 'done'
  })
})
`

test('native file completion follows its exact local job across only supported source evaluations', (context) => {
  const testDirectory = fileURLToPath(new URL('.', import.meta.url))
  const directory = mkdtempSync(join(testDirectory, '.cordis-file-boundary-'))
  context.after(() => rmSync(directory, { recursive: true, force: true }))
  const file = join(directory, 'main.ts')
  writeFileSync(file, definition)
  const program = ts.createProgram([file], {
    module: ts.ModuleKind.NodeNext,
    target: ts.ScriptTarget.ES2022,
    strict: true,
    types: ['node'],
  })
  assert.deepEqual(
    ts.getPreEmitDiagnostics(program).map(({ messageText }) => messageText),
    [],
  )
  const report = analyzeEffectsSource(program, program.getSourceFile(file))
  const native = report.obligations.filter(({ evidence }) => evidence.kind === 'native-file-work')
  const result = native.map(({ verdict, conditionalOn, evidence }) => [
    definition.split('\n')[evidence.site.line - 1].split('//').at(-1).trim(),
    verdict,
    conditionalOn,
    evidence.completion,
  ])
  assert.deepEqual(result, [
    ['abrupt', 'unknown', undefined, 'unresolved'],
    ['earlier-owner', 'unknown', undefined, 'unresolved'],
    ['helper-owner', 'unknown', undefined, 'unresolved'],
    ['alias', 'verified', 'native-file-start', 'joined'],
    ['finally-join', 'verified', 'native-file-start', 'joined'],
    ['catch-join', 'verified', 'native-file-start', 'joined'],
    ['catch-opaque', 'unknown', undefined, 'unresolved'],
    ['finally-open', 'unknown', undefined, 'unresolved'],
    ['dropped', 'refuted', 'native-file-start', 'detached'],
  ])
  const caught = native.find(({ evidence }) =>
    definition.split('\n')[evidence.site.line - 1].endsWith('// catch-join'),
  )
  assert.ok(
    definition.split('\n')[caught.evidence.boundary.line - 1].endsWith('// catch-join-boundary'),
  )
  const failures = report.diagnostics.filter(({ stableCode }) => stableCode === 'CL6009')
  assert.equal(failures.length, 1)
  assert.match(definition.split('\n')[failures[0].line - 1], /dropped/)
})
