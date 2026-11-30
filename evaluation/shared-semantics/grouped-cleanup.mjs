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

function sourceLine(marker, start = 0) {
  const offset = authored.indexOf(marker, start)
  assert.ok(offset >= 0, marker)
  return authored.slice(0, offset).split('\n').length
}

const closeLine = sourceLine('await owned.close()', closeOffset)
const acquireOffset = authored.lastIndexOf('const index = await attempt.acquire({', closeOffset)
const factoryOffset = authored.indexOf('async function openIndex(')
assert.ok(acquireOffset >= 0 && acquireOffset < closeOffset)
assert.ok(factoryOffset >= 0 && factoryOffset < acquireOffset)
const indexRelease = {
  scopeCall: sourceLine('attempt.acquire({', acquireOffset),
  acquireEntry: sourceLine('async acquire(signal)', acquireOffset),
  releaseEntry: sourceLine('async release(owned)', acquireOffset),
  operation: sourceLine('async close()', factoryOffset),
  factory: sourceLine('async function openIndex('),
}
const mutateClose = (replacement) =>
  authored.replace(awaitedClose, awaitedClose.replace('await owned.close()', replacement))

const scratch = await mkdtemp(join(tmpdir(), 'cordis-grouped-cleanup-'))

async function stage(name, source, verdict, disposition) {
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
  const { obligations, diagnostics } = analyzeProject(project, { mode: 'effects' })
  const verdicts = obligations
    .filter(
      (row) => basename(row.file) === filename && row.line <= closeLine && row.endLine >= closeLine,
    )
    .map(({ phase, check, verdict }) => ({ phase, check, verdict }))
  assert.ok(verdicts.length > 0, 'The analyzer reports on the selected source region.')
  const releaseRows = obligations.filter(
    (row) =>
      row.check === 'resource-release-completion' &&
      basename(row.file) === filename &&
      row.evidence?.scopeCall?.line === indexRelease.scopeCall,
  )
  assert.equal(releaseRows.length, 1, 'One managed release-completion check for ' + name)
  const [release] = releaseRows
  assert.equal(release.evidence.kind, 'resource-release-completion')
  assert.equal(release.line, indexRelease.releaseEntry)
  assert.ok(release.endLine > closeLine, 'The obligation spans the driver release callback.')
  assert.equal(release.verdict, verdict)
  assert.equal(release.evidence.disposition, disposition)
  const { site, operation, boundary, scopeCall, acquireEntry, releaseEntry, factory, assumptions } =
    release.evidence
  assert.equal(acquireEntry.line, indexRelease.acquireEntry)
  assert.equal(releaseEntry.line, indexRelease.releaseEntry)
  if (verdict !== 'unknown') {
    assert.equal(release.conditionalOn, 'managed-release-admitted')
    assert.equal(site.line, closeLine)
    assert.equal(basename(operation.file), filename)
    assert.equal(operation.line, indexRelease.operation)
    assert.equal(factory.line, indexRelease.factory)
  }
  const diagnostic = diagnostics.find(
    (row) => basename(row.file) === filename && row.line === closeLine && row.category === 'refusal',
  )
  assert.equal(Boolean(diagnostic), verdict === 'refuted')
  return {
    path,
    verdicts,
    release: {
      verdict,
      disposition,
      conditionalOn: release.conditionalOn,
      site: site?.line,
      operation: operation?.line,
      factory: factory?.line,
      boundary: boundary?.line,
      scopeCall: scopeCall.line,
      acquireEntry: acquireEntry.line,
      releaseEntry: releaseEntry.line,
      assumptions,
      diagnostic: diagnostic && { code: diagnostic.code, line: diagnostic.line },
    },
  }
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
  const original = await stage('original', authored, 'verified', 'joined')
  const control = await stage('detached', mutateClose('void owned.close()'), 'refuted', 'detached')
  // Both controls can skip the owned release, so only their source is analyzed.
  const wrongReceiver = await stage(
    'wrong-receiver',
    mutateClose('await manifest!.close()'),
    'unknown',
    'unresolved',
  )
  const conditional = await stage(
    'conditional',
    mutateClose('if (manifest) await owned.close()'),
    'unknown',
    'unresolved',
  )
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
        staticVerdicts: {
          authored: original.verdicts,
          detachedClose: control.verdicts,
          wrongReceiver: wrongReceiver.verdicts,
          conditionalClose: conditional.verdicts,
        },
        releaseCompletion: {
          authored: original.release,
          detachedClose: control.release,
          wrongReceiver: wrongReceiver.release,
          conditionalClose: conditional.release,
        },
      },
      null,
      2,
    ),
  )
} finally {
  await rm(scratch, { recursive: true, force: true })
}
