import assert from 'node:assert/strict'
import { mkdtempSync, readFileSync, rmSync, writeFileSync } from 'node:fs'
import { join } from 'node:path'
import { test } from 'node:test'
import { fileURLToPath, pathToFileURL } from 'node:url'
import ts from 'typescript'
import { inspectFrameworkModel } from '../lib/analyzer/framework-model.js'

const source = fileURLToPath(new URL('./framework-authority.fixture.ts', import.meta.url))
const application = readFileSync(source, 'utf8')

test('a closed component grant uses the projection allocation before matching provider candidates', async (context) => {
  const directory = mkdtempSync(fileURLToPath(new URL('./.framework-authority-', import.meta.url)))
  context.after(() => rmSync(directory, { force: true, recursive: true }))
  const compilerOptions = {
    module: ts.ModuleKind.NodeNext,
    target: ts.ScriptTarget.ES2022,
    noEmit: true,
    skipLibCheck: true,
    strict: true,
  }
  const program = ts.createProgram([source], compilerOptions)
  assert.deepEqual(
    ts.getPreEmitDiagnostics(program).map(({ messageText }) => messageText),
    [],
  )
  const { calls, unresolved } = inspectFrameworkModel(program)
  const text = ({ start, end }) => application.slice(start, end)
  const sites = new Set(calls.map(({ site }) => text(site)))
  for (const site of [
    'scope.use(Alias).access()',
    'scope.self(Data).ping(1)',
    'scope.use(API).note(2)',
    'localScope.use(Allowed).access()',
    'opaqueScope.use(Allowed).access()',
  ]) {
    assert.ok(sites.has(site), site)
  }
  assert.ok(!sites.has('scope.use(Other).access()'))
  assert.deepEqual(
    unresolved.filter(({ reason }) => reason === 'open-authority').map(({ site }) => text(site)),
    ['scope.use(Other).access()', 'opaqueScope.use(Allowed).access()'],
  )

  const emitted = join(directory, 'app.mjs')
  writeFileSync(
    emitted,
    ts.transpileModule(application, { compilerOptions, fileName: join(directory, 'app.mts') })
      .outputText,
  )
  const { runtime, provider, consumer, host } = await import(pathToFileURL(emitted).href)
  context.after(async () => Promise.all([runtime.dispose(consumer), runtime.dispose(provider)]))
  assert.deepEqual(await host.read(true), { kind: 'value', value: 1 })
  await assert.rejects(host.read(false), /outside this invocation’s pinned bindings/)
})
