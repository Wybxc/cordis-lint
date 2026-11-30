import assert from 'node:assert/strict'
import { fstatSync, realpathSync, statSync } from 'node:fs'
import fs, { mkdtemp, rm, writeFile } from 'node:fs/promises'
import { syncBuiltinESMExports } from 'node:module'
import { tmpdir } from 'node:os'
import { join } from 'node:path'

const folder = realpathSync(await mkdtemp(join(tmpdir(), 'cordis-agent-handoff-fault-')))
const path = join(folder, 'work.txt')
const originalOpen = fs.open
const opened = []
let result
try {
  await writeFile(path, 'real file for the pre-handoff failure')
  const identity = statSync(path, { bigint: true })
  fs.open = async (filename, ...args) => {
    const handle = await originalOpen(filename, ...args)
    if (filename === path) opened.push(handle)
    return handle
  }
  syncBuiltinESMExports()

  const { createManagedHarness } = await import('../../examples/agent-harness/app.ts')
  const { reader } = await import('../../examples/agent-harness/domain.ts')
  const harness = await createManagedHarness(
    { filesystem: folder, database: ':memory:', actions: [] },
    { traceLifecycle: true },
  )
  const undoRule = await harness.rule('read', { allow: true, byteLimit: 1024 }, 1)
  const unmount = await harness.mount(reader)
  try {
    await assert.rejects(
      harness.run('source-failure', 'read work.txt'),
      (reason) => reason === 'post-open setup failed',
    )
  } finally {
    await unmount()
    await undoRule()
    await harness.close()
  }

  const trace = harness.trace()
  const reservations = trace.filter(
    ({ kind, action }) => kind === 'invocation' && action.kind === 'reserve',
  )
  assert.equal(reservations.length, 1)
  const [
    {
      call,
      action: { ticket },
    },
  ] = reservations
  const word = trace
    .filter((row) => row.kind === 'invocation' && row.call === call && row.action.ticket === ticket)
    .map(({ action }) => action.kind)
  assert.deepEqual(word, ['reserve', 'refused'])
  assert.ok(trace.some((row) => row.kind === 'ack' && row.call === call))

  assert.equal(opened.length, 1)
  const observed = fstatSync(opened[0].fd, { bigint: true })
  assert.equal(observed.dev, identity.dev)
  assert.equal(observed.ino, identity.ino)
  result = { call, ticket, word, physicalHandleOpenAfterTeardown: true }
} finally {
  fs.open = originalOpen
  syncBuiltinESMExports()
  await Promise.all(opened.map((handle) => handle.close()))
  await rm(folder, { recursive: true, force: true })
}
process.stdout.write(JSON.stringify(result) + '\n')
