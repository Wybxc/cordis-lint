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

export async function rejectAfterOpen(pending: Promise<FileHandle>) {
  try {
    return await pending
  } finally {
    throw 'reject after open'
  }
}

async function returnedThroughAlias(pending: Promise<FileHandle>) {
  const owned = await pending
  return owned
}

declare function opaqueCarrier(pending: Promise<FileHandle>): Promise<FileHandle>
const disabled = undefined as undefined | ((resource: FileHandle) => void)

let saved: FileHandle | undefined
async function joinedThenStored(pending: Promise<FileHandle>) {
  saved = await pending
  return 'stored'
}

function fail(): never {
  throw new Error('initializer failed')
}

function failBeforeEntry(): never {
  throw 'argument fails'
}

async function neverEntered(path: string, _argument: string) {
  const pending = open(path, 'r') // entry-helper-acquire
  try {
    return await rejectAfterOpen(pending)
  } catch {
    return 'handled' // entry-helper-exit
  }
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
  routes.read('caught rejection loses resource', async (path) => {
    const pending = open(path, 'r') // caught-loss-acquire
    try {
      return await rejectAfterOpen(pending)
    } catch {
      return 'handled' // caught-loss-exit
    }
  })
  routes.read('caught rejection preserves original carrier', async (path) => {
    const pending = open(path, 'r') // caught-recovery-acquire
    try {
      await rejectAfterOpen(pending)
    } catch {
      void 0
    }
    const owned = await pending
    await owned.close() // caught-recovery-close
    return 'recovered'
  })
  routes.read('initializer rejection preserves original carrier', async (path) => {
    const pending = open(path, 'r') // caught-initializer-acquire
    try {
      const discarded = await rejectAfterOpen(pending)
    } catch {
      void 0
    }
    const owned = await pending
    await owned.close() // caught-initializer-close
    return 'recovered'
  })
  routes.read('bare return adopts rejection outside catch', async (path) => {
    const pending = open(path, 'r') // bare-rejection-acquire
    try {
      return rejectAfterOpen(pending) // bare-rejection-exit
    } catch {
      return 'caught fallback' // bare-rejection-unreachable-catch
    }
  })
  routes.read('finally replaces return before adoption', async (path) => {
    const pending = open(path, 'r') // cancelled-adoption-acquire
    try {
      return rejectAfterOpen(pending)
    } finally {
      return 'overridden'
    }
  })
  routes.read('optional call skips rejecting argument', async (path) => {
    const pending = open(path, 'r') // skipped-argument-acquire
    try {
      disabled?.(await rejectAfterOpen(pending))
    } catch {
      return 'unreachable catch'
    }
    const owned = await pending
    await owned.close()
    return 'done'
  })
  routes.read('helper blocked by argument evaluation', async (path) =>
    neverEntered(path, failBeforeEntry()), // blocked-entry-call
  )
  routes.read('helper entered after argument evaluation', async (path) =>
    neverEntered(path, 'ordinary'), // feasible-entry-call
  )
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

  const releaseObligations = report.obligations.filter(
    ({ evidence }) => evidence.kind === 'native-file-release',
  )
  const release = Object.fromEntries(
    releaseObligations.map((item) => [marker(item.evidence.acquisition), item]),
  )
  for (const acquisition of [
    'opaque-acquire',
    'stored-acquire',
    'interrupted-acquire',
    'cancelled-adoption-acquire',
    'skipped-argument-acquire',
  ]) {
    assert.equal(release[acquisition]?.verdict, 'unknown')
    assert.equal(release[acquisition].evidence.disposition, 'unresolved')
    assert.equal(release[acquisition].conditionalOn, undefined)
  }

  for (const route of ['dropped', 'overridden', 'caught-loss', 'bare-rejection']) {
    const dropped = release[route + '-acquire']
    assert.equal(dropped?.verdict, 'refuted', route)
    assert.equal(dropped.conditionalOn, 'native-file-opened')
    assert.equal(dropped.evidence.disposition, 'missing-close')
    assert.equal(dropped.evidence.promiseAssumption, 'standard-promise-intrinsics')
    assert.equal(marker(dropped.evidence.boundary), route + '-exit')
    assert.equal(dropped.evidence.close, undefined)
    assert.equal(dropped.evidence.physicalClose, undefined)
  }

  for (const route of ['returned', 'recovered', 'alias', 'caught-recovery', 'caught-initializer']) {
    const returned = release[route + '-acquire']
    assert.equal(returned?.verdict, 'verified', route)
    assert.equal(returned.conditionalOn, 'native-file-opened')
    assert.equal(returned.evidence.ownership, 'source')
    assert.equal(returned.evidence.disposition, 'joined-close')
    assert.equal(returned.evidence.promiseAssumption, 'standard-promise-intrinsics')
    assert.equal(returned.evidence.physicalClose, 'if-close-fulfills')
    assert.equal(marker(returned.evidence.close), route + '-close')
  }

  const helperCalls = releaseObligations
    .filter(({ evidence }) => marker(evidence.acquisition) === 'entry-helper-acquire')
    .map(({ verdict, conditionalOn, evidence }) => [
      evidence.helpers.map(marker),
      verdict,
      conditionalOn,
      evidence.disposition,
    ])
  assert.deepEqual(helperCalls, [
    [['blocked-entry-call'], 'unknown', undefined, 'unresolved'],
    [['feasible-entry-call'], 'refuted', 'native-file-opened', 'missing-close'],
  ])

  const issues = report.diagnostics.filter(({ stableCode }) => stableCode === 'CL6010')
  const missingClose = [
    'entry-helper-exit',
    'dropped-exit',
    'overridden-exit',
    'caught-loss-exit',
    'bare-rejection-exit',
  ]
  assert.deepEqual(issues.map(marker).sort(), missingClose.toSorted())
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
    messages
      .filter(({ message }) => message.startsWith('CL6010 '))
      .map(marker)
      .sort(),
    missingClose.toSorted(),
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

test('an awaited rejection enters the local catch and preserves the original FileHandle Promise', async (context) => {
  const { directory, file } = stage(context)
  const { rejectAfterOpen } = await import(pathToFileURL(file))
  const path = join(directory, 'rejection-data.txt')
  writeFileSync(path, 'still owned')

  let caught = 0
  const catchAwaited = async (pending) => {
    try {
      return await rejectAfterOpen(pending)
    } catch (reason) {
      assert.equal(reason, 'reject after open')
      caught += 1
      return 'handled'
    }
  }
  const catchBareReturn = async (pending) => {
    try {
      return rejectAfterOpen(pending)
    } catch {
      caught += 1
      return 'caught fallback'
    }
  }

  const awaited = open(path, 'r')
  try {
    assert.equal(await catchAwaited(awaited), 'handled')
    const recovered = await awaited
    assert.equal(await recovered.readFile('utf8'), 'still owned')
  } finally {
    await (await awaited).close()
  }
  await assert.rejects((await awaited).stat(), { code: 'EBADF' })

  const bare = open(path, 'r')
  try {
    await assert.rejects(catchBareReturn(bare), (reason) => reason === 'reject after open')
    assert.equal(caught, 1)
    assert.equal(await (await bare).readFile('utf8'), 'still owned')
  } finally {
    await (await bare).close()
  }
  await assert.rejects((await bare).stat(), { code: 'EBADF' })

  const optional = open(path, 'r')
  const absent = undefined
  try {
    absent?.(await catchAwaited(optional))
    assert.equal(caught, 1)
    assert.equal(await (await optional).readFile('utf8'), 'still owned')
  } finally {
    await (await optional).close()
  }
  await assert.rejects((await optional).stat(), { code: 'EBADF' })
})
