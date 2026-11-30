import assert from 'node:assert/strict'
import { mkdtemp, rm } from 'node:fs/promises'
import { tmpdir } from 'node:os'
import { join } from 'node:path'
import { createLifecycleRuntime } from 'cordis-safe'
import { workerDriver } from 'cordis-safe/worker'
import { MemoryQueries, PrimeMemory, QueryGateway, QueryProvider } from './managed-backend.ts'
import {
  loadPublishedBackend,
  obstructDirectory,
  readAndPatch,
  runPublishedBusiness,
  runPublishedStartupSlice,
  seedMemory,
} from './published-backend.mjs'

const value = (value) => ({ kind: 'value', value })
const absent = { kind: 'absent' }

async function runManagedBackend(published, dataDir) {
  const dbPath = seedMemory(published, dataDir)
  const runtime = createLifecycleRuntime({
    roots: [PrimeMemory, QueryProvider, QueryGateway],
    traceLifecycle: true,
  })
  const queries = runtime.install(QueryProvider)
  const gateway = runtime.install(QueryGateway)
  const trace = []
  function checkpoint() {
    trace.push(...runtime.takeLifecycleTrace())
    return trace.length
  }
  const acquisitions = []
  const exits = []
  const driver = workerDriver(published.script, { data: { dbPath, dimensions: 0 } })
  const neverAbort = new AbortController().signal
  const tracked = {
    acquire(signal) {
      const worker = driver.acquire(signal)
      acquisitions.push({ worker, thread: worker.threadId(), before: checkpoint() })
      return worker
    },
    async release(worker) {
      const beforeRelease = checkpoint()
      await driver.release(worker)
      const exitStatus = await worker.wait(neverAbort)
      exits.push({ worker, exitStatus, beforeRelease, physicalExit: checkpoint() })
    },
  }
  const { request } = runtime.bind(MemoryQueries)
  const size = () => request({ kind: 'size' })
  const unwrap = (result) => {
    assert.equal(result.kind, 'value')
    return result.value
  }
  const backend = {
    size: async () => unwrap(await size()),
    getByIds: async (ids) => unwrap(await request({ kind: 'get', ids })),
    patchMetadata: async (id, metadata) => unwrap(await request({ kind: 'patch', id, metadata })),
  }
  let restore
  let obstruct = true
  let fault
  const component = runtime.install(PrimeMemory, {
    driver: tracked,
    async prepare() {
      if (obstruct) restore = await obstructDirectory(dataDir)
      try {
        await new published.RoomRegistryStore(dataDir).init()
      } catch (error) {
        fault = error
        throw error
      }
    },
  })
  try {
    await runtime.settle()
    checkpoint()
    const failed = runtime.inspect().instances.filter(({ phase }) => phase === 'failed')
    assert.equal(failed.length, 1)
    assert.equal(failed[0].failure, fault)
    assert.equal(fault?.code, 'EEXIST')
    assert.deepEqual(await size(), absent)
    assert.equal(acquisitions.length, 1)
    assert.equal(exits.length, 1)
    const [acquisition] = acquisitions
    const [exit] = exits
    assert.equal(exit.worker, acquisition.worker)
    assert.ok(acquisition.thread > 0)
    assert.equal(typeof exit.exitStatus.code, 'number')

    const acquired = trace.findIndex(({ kind, action }) => kind === 'startup' && action === 'acquired')
    assert.ok(acquired >= acquisition.before)
    const { generation, ticket } = trace[acquired]
    const receipt = (expected) =>
      trace.findIndex(
        (event) =>
          event.kind === 'startup' &&
          event.generation === generation &&
          event.ticket === ticket &&
          event.action === expected,
      )
    const claimed = receipt('claim')
    const released = receipt('released')
    assert.ok(acquired < claimed)
    assert.ok(claimed < exit.beforeRelease)
    assert.ok(exit.beforeRelease <= exit.physicalExit)
    assert.ok(exit.physicalExit <= released)
    assert.throws(() => acquisition.worker.postMessage({ id: 1, method: 'size', args: [] }), /closed/)
    await assert.rejects(acquisition.worker.receive(neverAbort), /closed/)
    const failure = {
      code: fault.code,
      acquiredWorker: acquisition.worker,
      exitedWorker: exit.worker,
      thread: acquisition.thread,
      exitStatus: exit.exitStatus,
      generation,
      ticket,
      acquired,
      claimed,
      physicalExit: exit.physicalExit,
      released,
    }

    await restore()
    restore = undefined
    obstruct = false
    await runtime.restart(component)
    assert.equal(acquisitions.length, 2)
    assert.notEqual(acquisitions[1].worker, acquisition.worker)
    assert.equal(exits.length, 1)
    const business = await readAndPatch(backend)
    assert.deepEqual(await size(), value(1))
    await runtime.dispose(component)
    assert.deepEqual(await size(), absent)
    assert.equal(exits.length, 2)
    assert.equal(exits[1].worker, acquisitions[1].worker)
    assert.deepEqual(runtime.inspect().cleanupFailures, [])
    await runtime.dispose(gateway)
    await runtime.dispose(queries)
    checkpoint()
    return { business, failure, trace }
  } finally {
    await runtime.dispose(component)
    await runtime.dispose(gateway)
    await runtime.dispose(queries)
    await restore?.()
  }
}

export async function runPrimeMemoryWorkerEvidence() {
  const published = await loadPublishedBackend()
  const directory = await mkdtemp(join(tmpdir(), 'cordis-prime-memory-worker-'))
  try {
    const native = await runPublishedBusiness(published, join(directory, 'healthy-native'))
    const nativeFailure = await runPublishedStartupSlice(published, join(directory, 'failed-native'))
    const {
      business,
      failure: managedFailure,
      trace,
    } = await runManagedBackend(published, join(directory, 'managed'))
    assert.deepEqual(business, native)
    return { business, nativeFailure, managedFailure, trace }
  } finally {
    await rm(directory, { recursive: true, force: true })
  }
}
