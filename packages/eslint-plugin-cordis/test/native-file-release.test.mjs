import assert from 'node:assert/strict'
import { mkdtempSync, rmSync, writeFileSync } from 'node:fs'
import { join } from 'node:path'
import { test } from 'node:test'
import { fileURLToPath, pathToFileURL } from 'node:url'
import { analyzeEffectsSource } from 'eslint-plugin-cordis/analyzer'
import ts from 'typescript'

const source = `
import { open, type FileHandle } from 'node:fs/promises'
import { callback, createLifecycleRuntime, defineComponent, defineService, operation } from 'cordis-safe'
const Routes = defineService('file boundary', { read: callback<[string], string, string>() })
const File = defineService('file operations', {
  stat: operation<() => ReturnType<FileHandle['stat']>>(),
})
declare function observe(value: unknown): void
declare function never(): Promise<never>
const noop = (value: string) => value

const Client = defineComponent({ name: 'file release boundary', requires: [Routes], resources: [File] }, ctx => {
  const routes = ctx.use(Routes)
  routes.read('closed finally', async (path) => {
    const file = await open(path, 'r') // finally
    const record = { lease: { file } }
    const alias = record
    const { file: same } = alias.lease
    try {
      return await same.readFile('utf8')
    } finally {
      await same.close()
    }
  })
  routes.read('literal throw', async (path) => {
    const file = await open(path, 'r') // missing
    throw 'report failed'
  })
  routes.read('finally throw', async (path) => {
    const file = await open(path, 'r') // finally-throw
    try { throw 'report failed' } finally { await file.close() }
  })
  routes.read('caught error and awaited close', async (path) => {
    const file = await open(path, 'r') // caught-finally-close
    try { throw 0 } catch { return 'handled' } finally {
      await file.close() // caught-close
    }
  })
  routes.read('caught error leaves close detached', async (path) => {
    const file = await open(path, 'r') // caught-finally-detached
    try { throw 0 } catch (caught) { return 'handled' } finally {
      void file.close() // detached-caught-close
    }
  })
  routes.read('close without waiting', async (path) => {
    const file = await open(path, 'r') // detached
    void file.close()
    return 'done'
  })
  routes.read('nested finally detached close', async (path) => {
    const file = await open(path, 'r') // nested-finally-detached
    try {
      { if (true) return 'done' }
    } finally {
      void file.close()
    }
    return 'done'
  })
  routes.read('promise alias', async (path) => {
    const file = await open(path, 'r') // saved-close
    const close = file.close()
    await close
    return 'done'
  })
  routes.read('wrong target', async (path) => {
    const file = await open(path, 'r') // wrong
    const other = await open(path, 'r') // other
    await other.close()
    return 'done'
  })
  routes.read('failure before try', async (path) => {
    const file = await open(path, 'r') // opaque-prefix
    observe(path)
    try { return 'done' } finally { await file.close() }
  })
  routes.read('closure retains the handle', async (path) => {
    const file = await open(path, 'r') // retained
    try { observe(() => file.stat()); return 'done' } finally { await file.close() }
  })
  routes.read('unproved finalizer reached', async (path) => {
    const file = await open(path, 'r') // no-known-exit
    try { return await never() } finally {}
  })
  routes.read('earlier capture', async (path) => {
    const delayed = () => file.close()
    const file = await open(path, 'r') // capture
    await file.close()
    return 'done'
  })
  routes.read('managed correct', async (path, scope) => {
    const file = await scope.acquire(File, {
      async acquire() {
        const handle = await open(path, 'r') // managed
        return { handle, stat: () => handle.stat() }
      },
      release: (lease) => lease.handle.close(),
    })
    await file.stat()
    if (false) {
      // @ts-expect-error The invocation facade omits the private inverse.
      void file.close()
      // @ts-expect-error Release receives the actual inferred lease type.
      void scope.acquire(File, {
        acquire: () => ({ stat: async () => undefined }),
        release: (raw: FileHandle) => raw.close(),
      })
    }
    return 'done'
  })
  routes.read('managed dropped inverse', async (path, scope) => {
    const file = await scope.acquire(File, {
      async acquire() {
        const handle = await open(path, 'r') // managed-detached
        return { handle, stat: () => handle.stat() }
      },
      release(lease) { void lease.handle.close() },
    })
    await file.stat()
    return 'done'
  })
  routes.read('regular function close decoy', async (path) => {
    const file = { close: () => Promise.resolve(noop(path)) }
    void file.close()
    return 'done'
  })
})
const Ingress = defineComponent({ name: 'ingress', exports: [Routes] }, ctx => ctx.provide(Routes))

export async function runChecked(route: string, file: string) {
  const runtime = createLifecycleRuntime({ roots: [Ingress, Client], traceLifecycle: true })
  const ingress = runtime.install(Ingress, undefined)
  const client = runtime.install(Client, undefined)
  try {
    await runtime.settle()
    const result = await runtime.bind(Routes).read(route, file)
    return { result, trace: runtime.takeLifecycleTrace() }
  } finally {
    await runtime.dispose(client)
    await runtime.dispose(ingress)
  }
}
`

test('exact file release checks source and authentic driver completion independently', async (context) => {
  const root = mkdtempSync(
    join(fileURLToPath(new URL('.', import.meta.url)), '.cordis-native-release-'),
  )
  context.after(() => rmSync(root, { recursive: true, force: true }))
  const filename = join(root, 'main.ts')
  writeFileSync(filename, source)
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
  const lines = source.split('\n')
  const site = ({ line }) => lines[line - 1].split('//').at(-1).trim()
  const releases = Object.fromEntries(
    report.obligations
      .filter(({ check }) => check === 'native-file-release')
      .map((item) => [site(item.evidence.acquisition), item]),
  )
  const expected = {
    finally: 'joined-close',
    missing: 'missing-close',
    'finally-throw': 'joined-close',
    'caught-finally-close': 'joined-close',
    'caught-finally-detached': 'detached-close',
    detached: 'detached-close',
    'nested-finally-detached': 'detached-close',
    'saved-close': 'joined-close',
    wrong: 'wrong-handle',
    other: 'joined-close',
    'opaque-prefix': 'unresolved',
    retained: 'unresolved',
    'no-known-exit': 'unresolved',
    capture: 'unresolved',
    managed: 'joined-close',
    'managed-detached': 'detached-close',
  }
  assert.deepEqual(
    Object.fromEntries(Object.entries(releases).map(([key, item]) => [key, item.evidence.disposition])),
    expected,
  )
  assert.equal(releases.finally.conditionalOn, 'native-file-opened')
  assert.equal(releases.finally.evidence.physicalClose, 'if-close-fulfills')
  assert.equal(site(releases['caught-finally-close'].evidence.close), 'caught-close')
  assert.equal(releases['caught-finally-detached'].verdict, 'refuted')
  assert.equal(site(releases['caught-finally-detached'].evidence.close), 'detached-caught-close')
  assert.equal(site(releases.wrong.evidence.otherAcquisition), 'other')
  assert.equal(releases.managed.conditionalOn, 'managed-file-admitted')
  assert.equal(releases.managed.evidence.ownership, 'managed-driver')
  assert.equal(releases['managed-detached'].evidence.physicalClose, undefined)
  const releaseRefusals = report.diagnostics.filter(({ stableCode }) => stableCode === 'CL6010')
  assert.equal(releaseRefusals.length, 6)
  assert.ok(releaseRefusals.some((diagnostic) => site(diagnostic) === 'detached-caught-close'))

  const payload = join(root, 'report.txt')
  writeFileSync(payload, 'real file')
  const { runChecked } = await import(pathToFileURL(filename))
  assert.deepEqual((await runChecked('closed finally', payload)).result, {
    kind: 'value',
    value: 'real file',
  })
  const managed = await runChecked('managed correct', payload)
  assert.deepEqual(managed.result, { kind: 'value', value: 'done' })
  const selected = managed.trace.find(({ kind }) => kind === 'call')
  assert.ok(selected)
  const actions = managed.trace.filter(
    ({ kind, call }) => kind === 'invocation' && call === selected.call,
  )
  const reservation = actions.find(({ action }) => action.kind === 'reserve')
  assert.ok(reservation)
  const position = (kind) =>
    managed.trace.findIndex(
      (receipt) =>
        receipt.kind === 'invocation' &&
        receipt.call === selected.call &&
        receipt.action.kind === kind &&
        receipt.action.ticket === reservation.action.ticket,
    )
  const acknowledged = managed.trace.findIndex(
    ({ kind, call }) => kind === 'ack' && call === selected.call,
  )
  assert.ok(position('reserve') > managed.trace.indexOf(selected))
  assert.ok(position('reserve') < position('acquired'))
  assert.ok(position('acquired') < position('claim'))
  assert.ok(position('claim') < position('released'))
  assert.ok(position('released') < acknowledged)
})
