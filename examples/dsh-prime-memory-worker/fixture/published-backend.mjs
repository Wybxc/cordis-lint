import assert from 'node:assert/strict'
import { createHash } from 'node:crypto'
import { once } from 'node:events'
import { readFile, rename, rm, writeFile } from 'node:fs/promises'
import { join } from 'node:path'

const root = new URL('./node_modules/dsh-prime-memory/', import.meta.url)
const version = '0.26.72'
export const publishedSources = Object.freeze({
  'dist/index.js': '3b109ccb7fdf006eac38047bfd17534255572cc2e9181f4c29ca772c8b01be37',
  'dist/store/memory-backend-worker.js':
    'a44f27d60d5d85d40b32c5f20a1ca92b7150cc4f564be76ff9416a0b0138a272',
  'dist/store/memory-worker.js': '51804b51d55e50060bbfa84e6e771d3172369d0f6cd715ebf34522fc05023359',
  'dist/store/rooms-registry.js': '61f33c2743c069b2a864c5449c6afccd02a92717a97d1f21ab12f250ed02400a',
  'dist/store/sqlite.js': 'da02e632655c452403b75c1ece6d644ced562c1ea533d21bead905569ba6d0de',
})
export const recordId = 'seed-memory'

export async function loadPublishedBackend() {
  const manifest = JSON.parse(await readFile(new URL('package.json', root), 'utf8'))
  assert.equal(manifest.version, version)
  for (const [name, expected] of Object.entries(publishedSources)) {
    const source = await readFile(new URL(name, root))
    assert.equal(createHash('sha256').update(source).digest('hex'), expected, name)
  }
  const [{ createMemoryBackend, WorkerMemoryBackend }, { MemoryDb }, { RoomRegistryStore }] =
    await Promise.all([
      import(new URL('dist/store/memory-backend-worker.js', root)),
      import(new URL('dist/store/sqlite.js', root)),
      import(new URL('dist/store/rooms-registry.js', root)),
    ])
  return {
    script: new URL('dist/store/memory-worker.js', root),
    createMemoryBackend,
    WorkerMemoryBackend,
    MemoryDb,
    RoomRegistryStore,
  }
}

export function seedMemory({ MemoryDb }, dataDir) {
  const dbPath = join(dataDir, 'memory.db')
  const db = new MemoryDb(dbPath, 0)
  try {
    db.init()
    assert.equal(db.isDegraded(), false)
    assert.equal(
      db.upsertL1({
        id: recordId,
        content: 'retains the offline context',
        family: 'chat',
        metadata: { cue: 'before' },
      }),
      true,
    )
  } finally {
    db.close()
  }
  return dbPath
}

/** Exercise the real backend and make time-dependent timestamps irrelevant to comparison. */
export async function readAndPatch(backend) {
  const size = await backend.size()
  const [before] = await backend.getByIds([recordId])
  const patched = await backend.patchMetadata(recordId, { cue: 'after' })
  const [after] = await backend.getByIds([recordId])
  const project = ({ id, content, metadata }) => ({ id, content, metadata })
  return { size, before: project(before), patched, after: project(after) }
}

/** Force the published RoomRegistryStore.init() to fail on its own data directory. */
export async function obstructDirectory(dataDir) {
  const saved = dataDir + '-saved'
  await rename(dataDir, saved)
  await writeFile(dataDir, 'fixture file in place of the directory', { flag: 'wx' })
  return async () => {
    await rm(dataDir)
    await rename(saved, dataDir)
  }
}

async function openPublishedWorker(published, dataDir) {
  const dbPath = seedMemory(published, dataDir)
  const backend = await published.createMemoryBackend(
    { dbPath, dimensions: 0, timeoutMs: 5_000 },
    undefined,
  )
  assert.ok(
    backend instanceof published.WorkerMemoryBackend,
    'The published Worker must handle the workload.',
  )
  return backend
}

export async function runPublishedBusiness(published, dataDir) {
  const backend = await openPublishedWorker(published, dataDir)
  try {
    await new published.RoomRegistryStore(dataDir).init()
    return await readAndPatch(backend)
  } finally {
    await backend.dispose()
  }
}

export async function runPublishedStartupSlice(published, dataDir) {
  const backend = await openPublishedWorker(published, dataDir)
  let restore
  let disposed = false
  try {
    restore = await obstructDirectory(dataDir)
    let failure
    try {
      // dist/index.js awaits this same initializer before enrolling worker cleanup.
      await new published.RoomRegistryStore(dataDir).init()
    } catch (error) {
      failure = error
    }
    assert.equal(failure?.code, 'EEXIST')
    const liveAfterFailure = backend.worker.threadId
    assert.ok(liveAfterFailure > 0, 'The worker is still live after the next startup await fails.')
    const exit = once(backend.worker, 'exit')
    await backend.dispose()
    disposed = true
    const [code] = await exit
    assert.equal(typeof code, 'number')
    assert.equal(backend.worker.threadId, -1)
    return { code: failure.code, liveAfterFailure, exit: code }
  } finally {
    if (!disposed) await backend.dispose()
    await restore?.()
  }
}
