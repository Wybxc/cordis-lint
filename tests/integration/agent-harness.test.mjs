import assert from 'node:assert/strict'
import { createHash } from 'node:crypto'
import { mkdir, mkdtemp, realpath, rm, writeFile } from 'node:fs/promises'
import { tmpdir } from 'node:os'
import { join } from 'node:path'
import { test } from 'node:test'
import {
  catalogedCallback,
  createLifecycleRuntime,
  defineComponent,
  defineService,
  operation,
} from 'cordis-safe'
import { runAgentHarnessEvidence } from '../../examples/agent-harness/acceptance.ts'
import { createManagedHarness } from '../../examples/agent-harness/app.ts'
import { reader } from '../../examples/agent-harness/domain.ts'

test(
  'managed and native Agent Harnesses complete the same SQLite, policy, tool and reload workflow',
  { timeout: 20_000 },
  async () => {
    const evidence = await runAgentHarnessEvidence()
    assert.ok(evidence.trace.length > 0)
    assert.deepEqual(evidence.managedActions, evidence.nativeActions)
  },
)

function mountedTool(trace) {
  const roots = trace.filter((event) => event.kind === 'root')
  assert.equal(roots.length, 1)
  const begin = trace.find((event) => event.kind === 'begin' && event.instance === roots[0].instance)
  assert.ok(begin)
  const owned = trace.filter((event) => event.kind === 'own' && event.generation === begin.generation)
  assert.deepEqual(
    owned.map(({ resource }) => resource),
    ['registry'],
  )
  return owned[0]
}

function assertAdmittedTool(trace, owner) {
  const call = trace.find(
    (event) =>
      event.kind === 'call' && event.registration === owner.token && event.owner === owner.generation,
  )
  assert.ok(call, 'the handler is admitted against its mounted ownership token')
  assert.ok(call.pins.includes(owner.generation))
  return call
}

test(
  'a single owned workspace tool drives discovery, selection and retirement',
  { timeout: 20_000 },
  async () => {
    const directory = await realpath(await mkdtemp(join(tmpdir(), 'cordis-agent-tool-catalog-')))
    const filesystem = join(directory, 'workspace')
    const database = join(directory, 'turns.sqlite')
    const filename = 'review.txt'
    const content = 'the old and new handlers read the same workspace file\n'
    const prompt = reader.name + ' ' + filename
    const actions = []
    const checksummedReader = {
      ...reader,
      module: 'reader-checksum',
      description: 'checksum a workspace review',
      kind: 'digest',
    }
    const oldResult = { kind: 'done', module: reader.module, output: content }
    const newResult = {
      kind: 'done',
      module: checksummedReader.module,
      output: createHash('sha256').update(content).digest('hex'),
    }
    const entered = Promise.withResolvers()
    const resume = Promise.withResolvers()
    let agent
    let held
    let retireOld
    let unmountOld
    let unmountPeer
    let unmountRule
    let oldRetired = false

    try {
      await mkdir(filesystem)
      await writeFile(join(filesystem, filename), content)
      agent = await createManagedHarness({ filesystem, database, actions }, { traceLifecycle: true })
      unmountRule = await agent.rule(reader.name, { allow: true, byteLimit: 1024 }, 1)
      agent.trace()
      async function catalog() {
        return (await agent.catalog())
          .map(({ value, count }) => [value.name, value.description, count])
          .sort()
      }

      assert.deepEqual(await catalog(), [])
      unmountOld = await agent.mount(reader)
      const oldOwner = mountedTool(agent.trace())
      assert.deepEqual(await catalog(), [[reader.name, reader.description, 1]])

      held = agent.run('held', prompt, { entered, resume: resume.promise })
      assert.equal(await Promise.race([entered.promise, held]), reader.module)
      const oldCall = assertAdmittedTool(agent.trace(), oldOwner)

      unmountPeer = await agent.mount(checksummedReader)
      const peerOwner = mountedTool(agent.trace())
      assert.notEqual(peerOwner.token, oldOwner.token)
      assert.equal(peerOwner.position, oldOwner.position)
      assert.deepEqual(await catalog(), [
        [reader.name, checksummedReader.description, 1],
        [reader.name, reader.description, 1],
      ])
      assert.deepEqual(await agent.run('tied', prompt), {
        kind: 'conflict',
        detail: 'tool callback',
      })
      assert.equal(
        actions.some((action) => action.startsWith('open:tied:')),
        false,
      )

      retireOld = unmountOld().then(() => {
        oldRetired = true
      })
      unmountOld = undefined
      assert.deepEqual(await catalog(), [[reader.name, checksummedReader.description, 1]])
      assert.deepEqual(await agent.run('fresh', prompt), newResult)
      const duringDrain = agent.trace()
      assertAdmittedTool(duringDrain, peerOwner)
      assert.ok(
        duringDrain.some(
          (event) => event.kind === 'close' && event.generations.includes(oldOwner.generation),
        ),
      )
      assert.equal(
        duringDrain.some(({ kind, call }) => kind === 'ack' && call === oldCall.call),
        false,
      )
      assert.equal(oldRetired, false)
      assert.equal(actions.includes('close:held:' + reader.module), false)

      resume.resolve()
      assert.deepEqual(await held, oldResult)
      await retireOld
      assert.equal(actions.filter((action) => action === 'close:held:' + reader.module).length, 1)
      assert.deepEqual(
        (await agent.history('held')).map(({ result }) => result),
        [oldResult],
      )
      assert.deepEqual(
        (await agent.history('fresh')).map(({ result }) => result),
        [newResult],
      )

      await unmountPeer()
      unmountPeer = undefined
      assert.deepEqual(await catalog(), [])
      assert.deepEqual(await agent.run('unmounted', prompt), {
        kind: 'missing',
        detail: 'tool directory',
      })
    } finally {
      resume.resolve()
      await Promise.allSettled([held, retireOld])
      try {
        await unmountPeer?.()
        await unmountOld?.()
        await unmountRule?.()
        await agent?.close()
      } finally {
        await rm(directory, { recursive: true, force: true })
      }
    }
  },
)

test('tool discovery excludes a still-active registration with a draining dependency', async () => {
  const tools = catalogedCallback({ key: (name, priority) => ({ key: name, priority }) })
  const Directory = defineService('tool lookup', { tool: tools.callback, entries: tools.entries })
  const Clock = defineService('tool dependency', { epoch: operation() })
  const Host = defineComponent({ name: 'tool registry', exports: [Directory] }, (ctx) => {
    ctx.provide(Directory)
  })
  let duringAbort
  const Dependency = defineComponent({ name: 'tool clock', exports: [Clock] }, (ctx) => {
    ctx.provide(Clock, { epoch: () => 'clock tool' })
    const signal = ctx.signal
    ctx.acquire({
      acquire() {
        const observe = () => {
          const activeTool = runtime
            .inspect()
            .instances.find(({ component }) => component === 'clock-dependent tool')
          duringAbort = {
            phase: activeTool?.phase,
            directory: host.entries(),
            result: host.tool('run', 0, undefined),
          }
        }
        signal.addEventListener('abort', observe, { once: true })
        return observe
      },
      release: (observe) => signal.removeEventListener('abort', observe),
    })
  })
  const Fallback = defineComponent({ name: 'fallback tool', requires: [Directory] }, (ctx) => {
    ctx.use(Directory).tool('run', 0, {
      value: { description: 'fallback' },
      handle: () => 'fallback tool',
    })
  })
  const Dependent = defineComponent(
    { name: 'clock-dependent tool', requires: [Directory, Clock] },
    (ctx) => {
      ctx.use(Directory).tool('run', 1, {
        value: { description: 'clock dependent' },
        handle: (_, scope) => scope.use(Clock).epoch(),
      })
    },
  )

  const runtime = createLifecycleRuntime({ roots: [Host, Dependency, Fallback, Dependent] })
  const host = runtime.bind(Directory)
  const registry = runtime.install(Host, undefined)
  const clock = runtime.install(Dependency, undefined)
  const fallback = runtime.install(Fallback, undefined)
  const dependent = runtime.install(Dependent, undefined)
  async function descriptions(observation) {
    const entries = await observation
    assert.equal(entries.kind, 'value')
    return entries.value.map(({ value, count }) => [value.description, count]).sort()
  }

  try {
    await runtime.settle()
    assert.deepEqual(await descriptions(host.entries()), [
      ['clock dependent', 1],
      ['fallback', 1],
    ])
    assert.deepEqual(await host.tool('run', 0, undefined), { kind: 'value', value: 'clock tool' })
    const retirement = runtime.dispose(clock)
    assert.ok(duringAbort)
    assert.equal(duringAbort.phase, 'active')
    assert.deepEqual(await duringAbort.result, { kind: 'value', value: 'fallback tool' })
    assert.deepEqual(await descriptions(duringAbort.directory), [['fallback', 1]])
    await retirement
  } finally {
    for (const handle of [dependent, fallback, clock, registry]) await runtime.dispose(handle)
  }
  assert.deepEqual(runtime.inspect().cleanupFailures, [])
})
