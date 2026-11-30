import assert from 'node:assert/strict'
import fs, { copyFile, mkdir, mkdtemp, readFile, rm, stat, symlink, writeFile } from 'node:fs/promises'
import { syncBuiltinESMExports } from 'node:module'
import { tmpdir } from 'node:os'
import { basename, join } from 'node:path'
import { setImmediate as nextTurn, setTimeout as delay } from 'node:timers/promises'
import { fileURLToPath, pathToFileURL } from 'node:url'
import { analyzeProject } from '../../packages/eslint-plugin-cordis/lib/analyzer/index.js'

const filename = 'grouped-observation-evidence.ts'
const app = new URL('../../examples/agent-harness/', import.meta.url)
const authored = await readFile(new URL(filename, app), 'utf8')
const awaitedClose = '} finally {\n              await owned.close()'
const closeOffset = authored.indexOf(awaitedClose)
assert.ok(closeOffset >= 0 && closeOffset === authored.lastIndexOf(awaitedClose))
const closeLine = authored.slice(0, closeOffset).split('\n').length + 1
const detached = authored.replace(awaitedClose, awaitedClose.replace('await', 'void'))
const scratch = await mkdtemp(join(tmpdir(), 'cordis-grouped-cleanup-'))

async function stage(name, source) {
  const directory = join(scratch, name)
  await mkdir(directory)
  await symlink(
    fileURLToPath(new URL('../../node_modules', import.meta.url)),
    join(directory, 'node_modules'),
    'junction',
  )
  await writeFile(join(directory, 'package.json'), '{"type":"module"}')
  await writeFile(join(directory, filename), source)
  const domain = 'prompt-publication-domain.ts'
  await copyFile(new URL(domain, app), join(directory, domain))
  const project = join(directory, 'tsconfig.json')
  await writeFile(
    project,
    JSON.stringify({
      compilerOptions: {
        target: 'ES2022',
        module: 'NodeNext',
        moduleResolution: 'NodeNext',
        strict: true,
        noEmit: true,
        allowImportingTsExtensions: true,
      },
      include: ['*.ts'],
    }),
  )
  const path = join(directory, filename)
  const { obligations } = analyzeProject(project, { mode: 'effects' })
  const verdicts = obligations
    .filter(
      (row) => basename(row.file) === filename && row.line <= closeLine && row.endLine >= closeLine,
    )
    .map(({ phase, check, verdict }) => ({ phase, check, verdict }))
  assert.ok(verdicts.length > 0, 'The analyzer reports on the selected source region.')
  return { path, verdicts }
}

async function waitFor(promise, step) {
  const timer = new AbortController()
  try {
    return await Promise.race([
      promise,
      delay(10_000, undefined, { signal: timer.signal }).then(() => assert.fail(step + ' timed out')),
    ])
  } finally {
    timer.abort()
  }
}

async function observe(path, { rejectRead = false, detachClose = false } = {}) {
  const open = fs.open
  const unlink = fs.unlink
  const manifests = new Map()
  const readEntered = Promise.withResolvers()
  const readPermit = Promise.withResolvers()
  const unlinkEntered = Promise.withResolvers()
  const unlinkPermit = Promise.withResolvers()
  const removed = Promise.withResolvers()
  const readError = new Error('controlled rejection of the selected manifest read')
  let selected
  let indexPath
  let witness

  fs.open = async (file, ...args) => {
    const handle = await open(file, ...args)
    if (String(file).endsWith('-manifest.json')) {
      manifests.set(String(file), handle)
      const read = handle.read.bind(handle)
      handle.read = async (...params) => {
        if (handle === selected) {
          readEntered.resolve()
          await readPermit.promise
          if (rejectRead) throw readError
        }
        return read(...params)
      }
    }
    return handle
  }
  fs.unlink = async (file, ...args) => {
    if (String(file) !== indexPath) return unlink(file, ...args)
    unlinkEntered.resolve()
    await unlinkPermit.promise
    await unlink(file, ...args)
    removed.resolve()
  }
  syncBuiltinESMExports()

  try {
    const { withGroupedPrompt } = await import(pathToFileURL(path))
    // The authored harness runs HTTP on loopback and checks cleanup when it closes.
    await withGroupedPrompt(
      false,
      async (application) => {
        const { grouped, publisher, runtime, workspace } = application
        assert.equal((await grouped.get()).status, 200)
        const index = 'prompt-0'
        const manifest = index + '-manifest'
        const manifestPath = join(workspace.directory, manifest + '.json')
        selected = manifests.get(manifestPath)
        assert.ok(selected && selected.fd >= 0)
        const descriptor = selected.fd
        indexPath = join(workspace.directory, index + '.sqlite')
        const closes = () =>
          workspace.actions
            .filter(([action, label]) => action === 'close' && (label === index || label === manifest))
            .map(([, label]) => label)
        let retired = false
        const dispose = application.dispose(publisher).then(() => {
          retired = true
        })
        try {
          await waitFor(readEntered.promise, 'manifest read entry')
          assert.equal(retired, false)
          assert.equal(selected.fd, descriptor)
          assert.deepEqual(closes(), [])
          assert.deepEqual(await grouped.get(), { status: 404 })

          readPermit.resolve()
          await waitFor(unlinkEntered.promise, 'index unlink entry')
          if (detachClose) await waitFor(dispose, 'detached retirement')
          else await nextTurn()
          assert.ok((await stat(indexPath)).isFile())

          const beforeIndexUnlink = {
            retired,
            manifestClosed: selected.fd === -1,
            indexFilePresent: true,
            closeOrder: closes(),
          }
          assert.equal(retired, detachClose)
          assert.equal(selected.fd, detachClose ? -1 : descriptor)
          assert.deepEqual(beforeIndexUnlink.closeOrder, detachClose ? [manifest] : [])

          unlinkPermit.resolve()
          await waitFor(removed.promise, 'index unlink completion')
          await waitFor(dispose, 'retirement completion')
          await nextTurn()
          const closeOrder = closes()
          assert.deepEqual(closeOrder, detachClose ? [manifest, index] : [index, manifest])
          assert.equal(selected.fd, -1)
          await assert.rejects(stat(indexPath), { code: 'ENOENT' })
          await assert.rejects(stat(manifestPath), { code: 'ENOENT' })
          const failures = runtime.inspect().cleanupFailures
          assert.equal(failures.length, Number(rejectRead))
          if (rejectRead) assert.equal(failures[0].error, readError)
          witness = { beforeIndexUnlink, closeOrder, cleanupFailures: failures.length }
          return {}
        } finally {
          readPermit.resolve()
          unlinkPermit.resolve()
          await waitFor(dispose, 'retirement cleanup')
        }
      },
      { dependentManifest: true },
    )
    assert.equal(rejectRead, false)
  } catch (error) {
    if (
      !rejectRead ||
      !witness ||
      error.code !== 'ERR_ASSERTION' ||
      error.actual?.[0]?.error !== readError
    ) {
      throw error
    }
  } finally {
    fs.open = open
    fs.unlink = unlink
    syncBuiltinESMExports()
  }
  return witness
}

try {
  const original = await stage('original', authored)
  const control = await stage('detached', detached)
  console.log(
    JSON.stringify(
      {
        source: filename + ':' + closeLine,
        control: 'await owned.close() -> void owned.close()',
        runtime: {
          fulfilledRead: await observe(original.path),
          rejectedRead: await observe(original.path, { rejectRead: true }),
          detachedClose: await observe(control.path, { detachClose: true }),
        },
        staticVerdicts: { authored: original.verdicts, detachedClose: control.verdicts },
      },
      null,
      2,
    ),
  )
} finally {
  await rm(scratch, { recursive: true, force: true })
}
