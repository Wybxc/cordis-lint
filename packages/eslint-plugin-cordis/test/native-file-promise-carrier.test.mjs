import assert from 'node:assert/strict'
import { mkdtempSync, rmSync, writeFileSync } from 'node:fs'
import { open } from 'node:fs/promises'
import { join } from 'node:path'
import { test } from 'node:test'
import { fileURLToPath, pathToFileURL } from 'node:url'
import parser from '@typescript-eslint/parser'
import { Linter } from 'eslint'
import plugin from 'eslint-plugin-cordis'
import { analyzeEffectsSource } from 'eslint-plugin-cordis/analyzer'
import ts from 'typescript'

const packageDirectory = fileURLToPath(new URL('..', import.meta.url))
const source = `
import { open, type FileHandle } from 'node:fs/promises'
import { callback, defineComponent, defineService } from 'cordis-safe'

export async function joinedThenDropped(pending: Promise<FileHandle>) {
  try {
    return 'done'
  } finally {
    await pending
  }
}

export async function joinedAndReturned(pending: Promise<FileHandle>) {
  try {
    return await pending
  } finally {
    void 0
  }
}

export async function returnedValueOverridden(pending: Promise<FileHandle>) {
  try {
    return await pending
  } finally {
    return 'done'
  }
}

async function returnedThroughAlias(pending: Promise<FileHandle>) {
  const owned = await pending
  return owned
}

declare function opaqueCarrier(pending: Promise<FileHandle>): Promise<FileHandle>

let saved: FileHandle | undefined
async function joinedThenStored(pending: Promise<FileHandle>) {
  saved = await pending
  return 'stored'
}

function fail(): never {
  throw new Error('initializer failed')
}

// TypeScript includes both return expressions of the overriding helper.
const Routes = defineService('file carrier routes', {
  read: callback<[string], string, string | FileHandle>(),
})
defineComponent({ name: 'file carrier', requires: [Routes] }, (ctx) => {
  const routes = ctx.use(Routes)
  routes.read('dropped', async (path) => {
    const pending = open(path, 'r') // dropped-acquire
    return await joinedThenDropped(pending) // dropped-exit
  })
  routes.read('returned', async (path) => {
    const pending = open(path, 'r') // returned-acquire
    const owned = await joinedAndReturned(pending)
    try {
      await owned.stat()
      return 'done'
    } finally {
      await owned.close() // returned-close
    }
  })
  routes.read('recovered', async (path) => {
    const pending = open(path, 'r') // recovered-acquire
    await joinedThenDropped(pending)
    const owned = await pending
    await owned.close() // recovered-close
    return 'done'
  })
  routes.read('overridden', async (path) => {
    const pending = open(path, 'r') // overridden-acquire
    return await returnedValueOverridden(pending) // overridden-exit
  })
  routes.read('returned through alias', async (path) => {
    const pending = open(path, 'r') // alias-acquire
    const owned = await returnedThroughAlias(pending)
    await owned.close() // alias-close
    return 'done'
  })
  routes.read('same statement interrupted', async (path) => {
    const pending = open(path, 'r') // interrupted-acquire
    const owned = await joinedAndReturned(pending), interrupted = fail()
    await owned.close()
    return 'done'
  })
  routes.read('opaque', async (path) => {
    const pending = open(path, 'r') // opaque-acquire
    const owned = await opaqueCarrier(pending)
    await owned.close()
    return 'done'
  })
  routes.read('stored', async (path) => {
    const pending = open(path, 'r') // stored-acquire
    return await joinedThenStored(pending)
  })
})
`

function stage(context) {
  const directory = mkdtempSync(join(packageDirectory, 'test', '.cordis-file-carrier-'))
  context.after(() => rmSync(directory, { recursive: true, force: true }))
  const file = join(directory, 'routes.ts')
  writeFileSync(file, source)
  return { directory, file }
}

const lines = source.split('\n')
const marker = ({ line }) => lines[line - 1].split('//').at(-1).trim()

test('joining an open Promise and keeping its FileHandle supply separate evidence', (context) => {
  const { file } = stage(context)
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
  const work = Object.fromEntries(
    report.obligations
      .filter(({ evidence }) => evidence.kind === 'native-file-work')
      .map(({ verdict, conditionalOn, evidence }) => [
        marker(evidence.site),
        [verdict, conditionalOn, evidence.completion],
      ]),
  )
  for (const route of ['dropped', 'returned', 'recovered', 'overridden', 'alias']) {
    const acquisition = route + '-acquire'
    assert.deepEqual(work[acquisition], ['verified', 'native-file-start', 'joined'])
  }
  assert.deepEqual(work['opaque-acquire'], ['unknown', undefined, 'unresolved'])

  const release = Object.fromEntries(
    report.obligations
      .filter(({ evidence }) => evidence.kind === 'native-file-release')
      .map((item) => [marker(item.evidence.acquisition), item]),
  )
  for (const acquisition of ['opaque-acquire', 'stored-acquire', 'interrupted-acquire']) {
    assert.equal(release[acquisition]?.verdict, 'unknown')
    assert.equal(release[acquisition].evidence.disposition, 'unresolved')
    assert.equal(release[acquisition].conditionalOn, undefined)
  }

  for (const route of ['dropped', 'overridden']) {
    const dropped = release[route + '-acquire']
    assert.equal(dropped?.verdict, 'refuted', route)
    assert.equal(dropped.conditionalOn, 'native-file-opened')
    assert.equal(dropped.evidence.disposition, 'missing-close')
    assert.equal(dropped.evidence.promiseAssumption, 'standard-promise-intrinsics')
    assert.equal(marker(dropped.evidence.boundary), route + '-exit')
    assert.equal(dropped.evidence.close, undefined)
    assert.equal(dropped.evidence.physicalClose, undefined)
  }

  for (const route of ['returned', 'recovered', 'alias']) {
    const returned = release[route + '-acquire']
    assert.equal(returned?.verdict, 'verified', route)
    assert.equal(returned.conditionalOn, 'native-file-opened')
    assert.equal(returned.evidence.ownership, 'source')
    assert.equal(returned.evidence.disposition, 'joined-close')
    assert.equal(returned.evidence.promiseAssumption, 'standard-promise-intrinsics')
    assert.equal(returned.evidence.physicalClose, 'if-close-fulfills')
    assert.equal(marker(returned.evidence.close), route + '-close')
  }

  const issues = report.diagnostics.filter(({ stableCode }) => stableCode === 'CL6010')
  const missingClose = ['dropped-exit', 'overridden-exit']
  assert.deepEqual(issues.map(marker), missingClose)
  const linter = new Linter({ cwd: packageDirectory })
  const messages = linter.verify(
    source,
    [
      {
        ...plugin.configs.effects,
        files: ['**/*.ts'],
        languageOptions: { parser, parserOptions: { programs: [program] } },
      },
    ],
    file,
  )
  assert.deepEqual(
    messages.filter(({ message }) => message.startsWith('CL6010 ')).map(marker),
    missingClose,
  )
})

test('the exact authored Promise helpers can leave a real FileHandle open or return it', async (context) => {
  const { directory, file } = stage(context)
  const { joinedThenDropped, joinedAndReturned, returnedValueOverridden } = await import(
    pathToFileURL(file)
  )
  const path = join(directory, 'data.txt')
  writeFileSync(path, 'owned descriptor')

  for (const discard of [joinedThenDropped, returnedValueOverridden]) {
    const pending = open(path, 'r')
    try {
      assert.equal(await discard(pending), 'done')
      const recovered = await pending
      assert.equal(await recovered.readFile('utf8'), 'owned descriptor')
    } finally {
      await (await pending).close()
    }
  }

  const returned = open(path, 'r')
  try {
    const owner = await joinedAndReturned(returned)
    assert.equal(owner, await returned)
    assert.equal(await owner.readFile('utf8'), 'owned descriptor')
  } finally {
    await (await returned).close()
  }
  const released = await returned
  assert.equal(released.fd, -1)
  await assert.rejects(released.stat(), { code: 'EBADF' })
})
