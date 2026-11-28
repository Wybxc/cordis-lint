import assert from 'node:assert/strict'
import { createHash } from 'node:crypto'
import { mkdir, mkdtemp, realpath, rm, symlink, writeFile } from 'node:fs/promises'
import { tmpdir } from 'node:os'
import { join } from 'node:path'
import type { LifecycleTraceEvent } from 'cordis-safe'
import { createManagedHarness } from './app.ts'
import { createCatalogAuthorityAudit, projectionProbes, UndeclaredCatalogRead } from './authority.ts'
import { createNativeHarness } from './native.ts'
import {
  denied,
  digester as digest,
  missing,
  reader as blue,
  type Agent,
  type AgentConfig,
  type Outcome,
  type Tool,
  type Transcript,
} from './domain.ts'

const green: Tool = { ...blue, module: 'reader-green', priority: 2 }

async function runAgent(openAgent: (config: AgentConfig) => Promise<Agent>) {
  const workspace = await mkdtemp(join(tmpdir(), 'cordis-agent-harness-'))
  const temporary = await realpath(workspace)
  const filesystem = join(temporary, 'workspace')
  const database = join(temporary, 'sessions.sqlite')
  await mkdir(filesystem)
  const content = 'work order 31 has passed review\n'
  await writeFile(join(filesystem, 'review.txt'), content)
  await symlink(database, join(filesystem, 'session-link'))
  const actions: string[] = []
  const trace: LifecycleTraceEvent[] = []
  let fresh: readonly [number, number] = [0, 0]
  const notices: Transcript[] = []
  const agent = await openAgent({ filesystem, database, actions, notices })
  const entered = Promise.withResolvers<string>()
  const release = Promise.withResolvers<void>()
  const teardown: (() => Promise<void>)[] = []
  let held: Promise<Outcome> | undefined
  let retireBlue: Promise<void> | undefined
  try {
    assert.deepEqual(await agent.run('no-plugins', 'read review.txt'), missing('tool directory'))
    const unmountBlue = await agent.mount(blue)
    teardown.push(unmountBlue)
    const unmountDigest = await agent.mount(digest)
    teardown.push(unmountDigest)
    assert.deepEqual(
      await agent.run('denied-before-policy', 'read review.txt'),
      denied('tool permission'),
    )
    assert.equal(actions.length, 0)
    teardown.push(await agent.rule('read', { allow: true, byteLimit: 1024 }, 1))
    teardown.push(await agent.rule('digest', { allow: true, byteLimit: 1024 }, 1))
    const allowDigest = {
      kind: 'done',
      module: 'sha256',
      output: createHash('sha256').update(content).digest('hex'),
    }
    assert.deepEqual(await agent.run('review', 'digest review.txt'), allowDigest)
    const accessBefore = actions.filter((action) => action.startsWith('open:')).length
    assert.deepEqual(
      await agent.run('escape', 'read ../sessions.sqlite'),
      denied('tool path escapes workspace'),
    )
    assert.deepEqual(
      await agent.run('escape', 'read session-link'),
      denied('tool path escapes workspace'),
    )
    assert.equal(actions.filter((action) => action.startsWith('open:')).length, accessBefore)
    const restrictive = await agent.rule('read', { allow: true, byteLimit: 1 }, 2)
    teardown.push(restrictive)
    assert.deepEqual(
      await agent.run('small-budget', 'read review.txt'),
      denied('file exceeds byte policy'),
    )
    assert.equal(actions.filter((action) => action === 'close:small-budget:reader-blue').length, 1)
    await restrictive()

    const conflictingRule = await agent.rule('read', { allow: false, byteLimit: 1 }, 1)
    teardown.push(conflictingRule)
    assert.deepEqual(await agent.run('conflict', 'read review.txt'), {
      kind: 'conflict',
      detail: 'tool permission',
    })
    await conflictingRule()
    const duplicate = await agent.mount({
      ...blue,
      module: 'duplicate-reader',
    })
    teardown.push(duplicate)
    assert.deepEqual(await agent.run('collision', 'read review.txt'), {
      kind: 'conflict',
      detail: 'tool callback',
    })
    await duplicate()
    assert.deepEqual((await agent.catalog()).map(({ value, count }) => [value.name, count]).sort(), [
      ['digest', 1],
      ['read', 1],
    ])

    held = agent.run('review', 'read review.txt', {
      entered,
      resume: release.promise,
    })
    assert.equal(await Promise.race([entered.promise, held]), 'reader-blue')
    const unmountGreen = await agent.mount(green)
    teardown.push(unmountGreen)
    assert.deepEqual((await agent.catalog()).map(({ value, count }) => [value.name, count]).sort(), [
      ['digest', 1],
      ['read', 2],
    ])
    let blueRetired = false
    retireBlue = unmountBlue().then(() => {
      blueRetired = true
    })
    const greenResult = {
      kind: 'done',
      module: 'reader-green',
      output: content,
    }
    trace.push(...agent.trace())
    const beforeFresh = trace.length
    assert.deepEqual(await agent.run('fresh', 'read review.txt'), greenResult)
    trace.push(...agent.trace())
    fresh = [beforeFresh, trace.length]
    assert.equal(actions.includes('close:review:reader-blue'), false)
    assert.equal(blueRetired, false, 'unloading joins the held tool request')
    assert.deepEqual((await agent.catalog()).map(({ value, count }) => [value.name, count]).sort(), [
      ['digest', 1],
      ['read', 1],
    ])
    release.resolve()
    const oldResult = { kind: 'done', module: 'reader-blue', output: content }
    assert.deepEqual(await held, oldResult)
    await retireBlue
    assert.equal(actions.filter((action) => action === 'close:review:reader-blue').length, 1)
    assert.deepEqual(
      (await agent.history('review')).map(({ result }) => result),
      [allowDigest, oldResult],
    )
    assert.deepEqual(
      (await agent.history('fresh')).map(({ result }) => result),
      [greenResult],
    )
    await unmountGreen()
    assert.deepEqual(await agent.run('unloaded', 'read review.txt'), missing('tool directory'))
    assert.deepEqual(await agent.run('survivor', 'digest review.txt'), allowDigest)
    assert.deepEqual(actions.slice(0, 4), [
      'audit-start:review:digest',
      'open:review:sha256',
      'close:review:sha256',
      'audit-end:review:digest',
    ])
  } finally {
    release.resolve()
    await Promise.allSettled([held, retireBlue])
    try {
      for (const dispose of teardown.reverse()) await dispose()
      await agent.close()
    } finally {
      await rm(temporary, { recursive: true, force: true })
    }
  }
  trace.push(...agent.trace())
  return { actions, notices, trace, checkpoints: { fresh } }
}

export async function runAgentHarnessEvidence() {
  const observed: string[] = []
  const authorityAudit = createCatalogAuthorityAudit(observed)
  const managed = await runAgent(async (config) => {
    const harness = await createManagedHarness(config, {
      extensions: [authorityAudit],
      traceLifecycle: true,
    })
    await harness.runtime.bind(UndeclaredCatalogRead).directory('tools')
    const audit = harness.runtime.install(authorityAudit, undefined)
    await harness.runtime.settle()
    return {
      ...harness,
      async close() {
        try {
          await harness.runtime.dispose(audit)
        } finally {
          await harness.close()
        }
      },
    }
  })
  const native = await runAgent(createNativeHarness)
  assert.deepEqual(managed.actions, native.actions)
  assert.deepEqual(managed.notices, native.notices)
  assert.equal(managed.notices.length, 12)
  assert.deepEqual(observed, ['digest', 'read'])
  return {
    trace: managed.trace,
    probes: projectionProbes(managed.trace, managed.checkpoints.fresh),
    checkpoints: managed.checkpoints,
    managedActions: managed.actions,
    nativeActions: native.actions,
  }
}
