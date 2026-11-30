import assert from 'node:assert/strict'
import { execFileSync } from 'node:child_process'
import { createHash } from 'node:crypto'
import { once } from 'node:events'
import { readFileSync, realpathSync } from 'node:fs'
import { mkdtemp, rm, symlink, writeFile } from 'node:fs/promises'
import { tmpdir } from 'node:os'
import { join } from 'node:path'
import { DatabaseSync } from 'node:sqlite'
import { parseArgs } from 'node:util'
import { fileURLToPath, pathToFileURL } from 'node:url'
import { runAgentFileLifetimeEvidence, validateAgentFileLifetime } from './agent-file-lifetime.mjs'

const script = fileURLToPath(import.meta.url)
const root = new URL('../../', import.meta.url)
const notebookFile = 'examples/lifecycle-effects/app.ts'
const notebookSource = new URL(notebookFile, root)
const hash = (text) => createHash('sha256').update(text).digest('hex')
const schema =
  'CREATE TABLE IF NOT EXISTS notes (id INTEGER PRIMARY KEY, tenant TEXT NOT NULL, text TEXT NOT NULL)'
const mutations = [
  { name: 'unchanged' },
  { name: 'omitted-close', replacement: 'void lease' },
  {
    name: 'different-connection',
    replacement: 'release({ ...lease, connection: new DatabaseSync(config.filename) })',
  },
]

function one(rows, predicate, description) {
  const matches = rows.filter(predicate)
  assert.equal(matches.length, 1, description)
  return matches[0]
}

function live(connection) {
  try {
    assert.equal(connection.prepare('SELECT 1 AS alive').get().alive, 1)
    return true
  } catch (error) {
    assert.equal(error.code, 'ERR_INVALID_STATE')
    assert.match(error.message, /database is not open/)
    return false
  }
}

function summarizeStartup(trace, physical, generation, owner, mode) {
  const owned = trace.filter((row) => row.generation === owner)
  const reservation = one(owned, ({ kind }) => kind === 'startup-lease', 'exact reservation')
  const job = one(owned, ({ kind }) => kind === 'startup-job-end', 'job completion')
  assert.equal(job.job, reservation.job)
  const actions = owned.filter(({ kind }) => kind === 'startup')
  assert.ok(actions.every(({ ticket }) => ticket === reservation.ticket))
  const success = generation === 1
  assert.deepEqual(
    actions.map(({ action }) => action),
    success ? ['start', 'acquired', 'prepared', 'claim', 'released'] : ['start', 'refused'],
  )
  assert.equal(job.successful, success)
  assert.equal(owned.filter(({ kind }) => kind === 'publish').length, Number(success))
  assert.equal(owned.filter(({ kind }) => kind === 'startup-provide').length, Number(success))

  const opened = one(physical, (row) => row.kind === 'opened' && row.generation === generation)
  const checked = one(physical, (row) => row.kind === 'checked' && row.generation === generation)
  assert.equal(checked.connection, opened.connection)
  assert.ok(trace.indexOf(actions[0]) < opened.receipts)
  assert.ok(opened.receipts <= trace.indexOf(actions[1]))
  assert.ok(trace.indexOf(actions.at(-1)) < checked.receipts)
  const attemptedClose = physical.filter(
    (row) => row.kind === 'native-close' && row.generation === generation,
  )
  const closeReported = physical.some(
    (row) => row.kind === 'source-close' && row.generation === generation,
  )
  if (success) {
    const [closed] = attemptedClose
    assert.equal(attemptedClose.length, 1)
    assert.equal(closed.connection, opened.connection)
    assert.ok(trace.indexOf(actions[3]) < closed.receipts)
    assert.ok(closed.receipts <= trace.indexOf(actions[4]))
    assert.equal(closeReported, true)
    assert.equal(checked.open, false)
  } else {
    const failure = one(physical, (row) => row.kind === 'host-failure' && row.generation === generation)
    assert.equal(failure.connection, opened.connection)
    assert.equal(failure.open, true)
    assert.ok(opened.receipts <= failure.receipts)
    assert.ok(failure.receipts <= trace.indexOf(actions[1]))
    if (mode === 'omitted-close') {
      assert.deepEqual(attemptedClose, [])
      assert.equal(closeReported, false)
      assert.equal(checked.open, true)
    } else {
      const [closed] = attemptedClose
      assert.equal(attemptedClose.length, 1)
      assert.ok(failure.receipts <= closed.receipts)
      assert.ok(closed.receipts <= trace.indexOf(actions[1]))
      assert.equal(closeReported, true)
      assert.equal(closed.connection === opened.connection, mode === 'unchanged')
      assert.equal(checked.open, mode !== 'unchanged')
    }
  }
  return {
    generation,
    owner,
    ticket: reservation.ticket,
    token: reservation.token,
    actions: actions.map(({ action }) => action),
    connection: opened.connection,
    nativeClose: attemptedClose.map(({ connection }) => connection),
    sourceCloseReported: closeReported,
    stillOpenAfterSettlement: checked.open,
  }
}

async function runNotebookCase(workspace, source, { name, replacement }) {
  let input = notebookSource
  let text = source
  if (replacement) {
    const anchor = '            release(lease)\n            throw error'
    assert.equal(source.split(anchor).length, 2, 'Expected one authored compensation branch.')
    text = source.replace(anchor, '            ' + replacement + '\n            throw error')
    const path = join(workspace, name + '.ts')
    await writeFile(path, text)
    input = pathToFileURL(path)
  }
  const { createNotesApplication } = await import(input)
  const filename = join(workspace, name + '.sqlite')
  const { exec, close } = DatabaseSync.prototype
  const connections = new Map()
  const opened = new Map()
  const trace = []
  const physical = []
  let runtime
  let candidateGeneration = 1

  function collect() {
    if (runtime) trace.push(...runtime.takeLifecycleTrace())
  }
  function observe(kind, data) {
    collect()
    physical.push({ kind, receipts: trace.length, ...data })
  }
  function identity(connection) {
    let id = connections.get(connection)
    if (!id) {
      id = connections.size + 1
      connections.set(connection, id)
    }
    return id
  }
  function confirmFile(connection) {
    assert.equal(realpathSync(connection.location()), realpathSync(filename))
    assert.equal(live(connection), true)
  }
  DatabaseSync.prototype.exec = function (sql) {
    if (sql === schema) {
      assert.ok(!opened.has(candidateGeneration))
      confirmFile(this)
      opened.set(candidateGeneration, this)
      observe('opened', { generation: candidateGeneration, connection: identity(this) })
    }
    return Reflect.apply(exec, this, arguments)
  }
  DatabaseSync.prototype.close = function () {
    confirmFile(this)
    const connection = identity(this)
    const generation =
      [...opened].find(([, candidate]) => candidate === this)?.[0] ?? candidateGeneration
    const result = Reflect.apply(close, this, arguments)
    assert.equal(live(this), false)
    observe('native-close', { generation, connection })
    return result
  }

  const failures = [
    new Error('synchronous post-open refusal'),
    new Error('asynchronous readiness rejection'),
  ]
  function refuse(generation) {
    const connection = opened.get(generation)
    confirmFile(connection)
    observe('host-failure', { generation, connection: identity(connection), open: true })
    throw failures[generation - 2]
  }
  const notesPath = '/notes'
  let app
  try {
    app = createNotesApplication({
      filename,
      notebooks: [{ path: notesPath, tenant: 'resource-handoff' }],
      traceLifecycle: true,
      onOpen(generation) {
        assert.equal(generation, candidateGeneration)
        if (generation === 2) refuse(generation)
      },
      async beforeReady(generation) {
        await Promise.resolve()
        if (generation === 3) refuse(generation)
      },
      onClose(generation) {
        observe('source-close', { generation })
      },
    })
    runtime = app.runtime
    const { server, database } = app
    const state = () =>
      runtime.inspect().instances.find(({ component }) => component === 'SQLite notes')
    const listening = once(server, 'listening')
    server.listen(0, '127.0.0.1')
    await listening
    const url = 'http://127.0.0.1:' + server.address().port + notesPath
    const outcomes = []
    const owners = []
    await runtime.settle()
    owners.push(state().generation)
    const serving = await fetch(url)
    assert.equal(serving.status, 200)
    assert.equal((await serving.json()).generation, 1)
    for (const generation of [2, 3]) {
      candidateGeneration = generation
      await runtime.restart(database)
      const failed = state()
      assert.equal(failed.failure, failures[generation - 2])
      // Failed instances report the attempted generation via their exact startup reservation.
      collect()
      const jobs = trace.filter(({ kind }) => kind === 'startup-lease')
      assert.equal(jobs.length, generation)
      owners.push(jobs.at(-1).generation)
      if (generation === 2) {
        const first = opened.get(1)
        observe('checked', { generation: 1, connection: identity(first), open: live(first) })
      }
      const refused = await fetch(url)
      assert.equal(refused.status, 404)
      assert.deepEqual(await refused.json(), { error: 'route unavailable' })
      const connection = opened.get(generation)
      observe('checked', { generation, connection: identity(connection), open: live(connection) })
      outcomes.push(refused.status)
    }
    assert.equal(
      new Set(opened.values()).size,
      3,
      'One source site allocated three distinct connections.',
    )
    assert.equal(new Set(owners).size, 3)
    assert.deepEqual(runtime.inspect().cleanupFailures, [])
    await runtime.dispose(database)
    collect()
    const attempts = owners.map((owner, index) =>
      summarizeStartup(trace, physical, index + 1, owner, name),
    )
    return {
      name,
      sourceSha256: hash(text),
      ...(replacement ? { changedCompensation: replacement } : {}),
      attempts,
      statuses: [serving.status, ...outcomes],
      physical,
      startupReceipts: trace.flatMap((receipt, at) =>
        owners.includes(receipt.generation) ? [{ ...receipt, at }] : [],
      ),
    }
  } finally {
    try {
      if (app?.server.listening) {
        const closed = once(app.server, 'close')
        app.server.close()
        await closed
      }
      if (app) {
        for (const handle of [...app.notebooks, app.database, app.http]) {
          await runtime.dispose(handle)
        }
      }
    } finally {
      DatabaseSync.prototype.exec = exec
      DatabaseSync.prototype.close = close
      // Clean up failures caused by the scratch mutants after recording their actual outcome.
      for (const connection of connections.keys()) {
        if (live(connection)) Reflect.apply(close, connection, [])
      }
    }
  }
}

async function observeNotebookSqlite() {
  const workspace = await mkdtemp(join(tmpdir(), 'cordis-native-resource-handoff-'))
  try {
    const source = readFileSync(notebookSource, 'utf8')
    await writeFile(join(workspace, 'package.json'), '{"type":"module"}\n')
    await symlink(fileURLToPath(new URL('node_modules', root)), join(workspace, 'node_modules'), 'dir')
    const cases = []
    for (const variant of mutations) cases.push(await runNotebookCase(workspace, source, variant))
    return { source: notebookFile, sourceSha256: hash(source), cases }
  } finally {
    await rm(workspace, { recursive: true, force: true })
  }
}

function observeAgentFile() {
  const observed = runAgentFileLifetimeEvidence()
  const validated = validateAgentFileLifetime(observed)
  const failed = validated.targets.find(({ role }) => role === 'failed')
  const native = observed.events.filter(
    ({ kind, role }) => role === 'failed' && (kind === 'open' || kind === 'compensated'),
  )
  assert.deepEqual(
    native.map(({ fileObject, open }) => ({ fileObject, open })),
    [
      { fileObject: failed.fileObject, open: true },
      { fileObject: failed.fileObject, open: false },
    ],
  )
  return {
    source: validated.source,
    sourceDigests: validated.sourceDigests,
    profileDigest: validated.profileDigest,
    disposition: {
      call: failed.call.call,
      ticket: failed.ticket,
      fileObject: failed.fileObject,
      actions: failed.raw.map(({ action }) => action.kind),
      native,
    },
  }
}

function run(...args) {
  return JSON.parse(
    execFileSync(process.execPath, [script, ...args], {
      encoding: 'utf8',
      timeout: 60_000,
      maxBuffer: 4 * 1024 * 1024,
    }),
  )
}

/** Observe the real Notebook and two scratch variants in a dedicated process. */
export function runNotebookSqliteHandoffEvidence() {
  return run('--sqlite-only').notebook
}

/** Observe the native outcomes independently of any static analysis report. */
export function runNativeResourceHandoffEvidence() {
  return run()
}

if (process.argv[1] && realpathSync(process.argv[1]) === script) {
  const { values } = parseArgs({ options: { 'sqlite-only': { type: 'boolean' } } })
  const notebook = await observeNotebookSqlite()
  const agent = values['sqlite-only'] ? undefined : observeAgentFile()
  process.stdout.write(JSON.stringify({ schema: 1, node: process.version, notebook, agent }) + '\n')
}
