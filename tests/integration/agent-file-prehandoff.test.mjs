import assert from 'node:assert/strict'
import { fstatSync, readdirSync } from 'node:fs'
import { mkdtemp, realpath, rm, stat, writeFile } from 'node:fs/promises'
import { tmpdir } from 'node:os'
import { join } from 'node:path'
import { test } from 'node:test'
import { createManagedHarness } from '../../examples/agent-harness/app.ts'
import { reader } from '../../examples/agent-harness/domain.ts'

function openFileDescriptors({ dev, ino }) {
  return readdirSync('/dev/fd')
    .filter((entry) => /^\d+$/.test(entry))
    .map(Number)
    .filter((descriptor) => {
      try {
        const actual = fstatSync(descriptor, { bigint: true })
        return actual.dev === dev && actual.ino === ino
      } catch (error) {
        // The directory descriptor used by readdir is closed before fstat runs.
        if (error?.code === 'EBADF') return false
        throw error
      }
    })
}

test(
  'a refused workspace acquisition leaves no native FileHandle after acknowledgment',
  { skip: process.platform === 'win32', timeout: 20_000 },
  async () => {
    const filesystem = await realpath(await mkdtemp(join(tmpdir(), 'cordis-agent-file-refusal-')))
    const filename = 'report.txt'
    const path = join(filesystem, filename)
    const content = 'workspace report\n'
    const openingError = new Error('opening audit write failed')
    const actions = []
    let failOpening = true
    actions.push = (...events) => {
      if (failOpening && events.some((event) => event.startsWith('open:'))) throw openingError
      return Array.prototype.push.apply(actions, events)
    }

    let harness
    try {
      await writeFile(path, content)
      const identity = await stat(path, { bigint: true })
      harness = await createManagedHarness(
        { filesystem, database: ':memory:', actions },
        { traceLifecycle: true },
      )
      await harness.rule(reader.name, { allow: true, byteLimit: 1024 }, 1)
      await harness.mount(reader)
      harness.trace()

      const prompt = reader.name + ' ' + filename
      await assert.rejects(harness.run('failed', prompt), (error) => error === openingError)
      const trace = harness.trace()
      const refusals = trace.filter(
        (event) => event.kind === 'invocation' && event.action.kind === 'refused',
      )
      assert.equal(refusals.length, 1)
      const [refusal] = refusals
      const acknowledged = trace.find((event) => event.kind === 'ack' && event.call === refusal.call)
      assert.ok(acknowledged && trace.indexOf(refusal) < trace.indexOf(acknowledged))
      assert.ok(
        !trace.some(
          (event) =>
            event.kind === 'invocation' &&
            event.call === refusal.call &&
            ['acquired', 'released'].includes(event.action.kind),
        ),
      )
      assert.deepEqual(openFileDescriptors(identity), [])

      failOpening = false
      assert.deepEqual(await harness.run('retry', prompt), {
        kind: 'done',
        module: reader.module,
        output: content,
      })
      assert.deepEqual(
        actions.filter((event) => /^(open|close):/.test(event)),
        ['open:retry:' + reader.module, 'close:retry:' + reader.module],
      )
      assert.deepEqual(openFileDescriptors(identity), [])
    } finally {
      try {
        await harness?.close()
      } finally {
        await rm(filesystem, { recursive: true, force: true })
      }
    }
  },
)
