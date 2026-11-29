import assert from 'node:assert/strict'
import { realpathSync } from 'node:fs'
import { mkdtemp, rm, writeFile } from 'node:fs/promises'
import { tmpdir } from 'node:os'
import { join } from 'node:path'
import { createManagedHarness } from '../../examples/agent-harness/app.ts'
import { reader } from '../../examples/agent-harness/domain.ts'

const directory = await mkdtemp(join(tmpdir(), 'cordis-jelly-agent-'))
try {
  await writeFile(join(directory, 'work.txt'), 'actual Agent workspace')
  const actions = []
  const harness = await createManagedHarness(
    { filesystem: realpathSync(directory), database: ':memory:', actions },
    { traceLifecycle: true },
  )
  const rule = await harness.rule('read', { allow: true, byteLimit: 1024 }, 1)
  const unmount = await harness.mount(reader)
  try {
    assert.deepEqual(await harness.run('probe', 'read work.txt'), {
      kind: 'done',
      module: reader.module,
      output: 'actual Agent workspace',
    })
    assert.deepEqual(
      actions.filter((action) => /^(open|close):/.test(action)),
      ['open:probe:' + reader.module, 'close:probe:' + reader.module],
    )
  } finally {
    await unmount()
    await rule()
    await harness.close()
  }
  process.stdout.write(JSON.stringify(harness.trace()) + '\n')
} finally {
  await rm(directory, { recursive: true, force: true })
}
