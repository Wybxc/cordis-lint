import assert from 'node:assert/strict'
import { test } from 'node:test'
import { fileURLToPath } from 'node:url'
import ts from 'typescript'
import {
  callback,
  createLifecycleRuntime,
  defineComponent,
  defineRealm,
  defineService,
  local,
  priorityRegister,
  select,
} from '../lib/index.js'

const Tools = defineService('tools', { rule: priorityRegister(), hidden: priorityRegister() })
const Subject = select(Tools, { activate: ['rule'] })
const Equivalent = select(Tools, { activate: ['rule'] })
const pluginWith = (component, subject = Subject) =>
  defineComponent({ name: 'plugin', reactions: [{ component, subject }] }, () => {})

for (const [name, alternate] of [
  ['the base service', Tools],
  ['a same-shape projection', Equivalent],
]) {
  test(`the exact subject grant excludes ${name} on the reaction and its descendants`, () => {
    const Ambiguous = defineComponent({ name: 'ambiguous', requires: [Subject, alternate] }, () => {})
    assert.throws(() => pluginWith(Ambiguous), /alternate grant for its subject service/)
    const Child = defineComponent({ name: 'unsafe descendant', requires: [alternate] }, () => {})
    const Middle = defineComponent({ name: 'middle', optional: [Subject], children: [Child] }, () => {})
    const Attachment = defineComponent(
      { name: 'attachment', requires: [Subject], children: [Middle] },
      () => {},
    )
    const Unsafe = pluginWith(Attachment)
    assert.throws(
      () => createLifecycleRuntime({ roots: [Unsafe] }),
      /must inherit the exact reaction subject grant/,
    )
    const realm = defineRealm('late reaction')
    const host = createLifecycleRuntime({ roots: [] })
    assert.throws(
      () => host.admit({ realm, roots: [Unsafe] }),
      /must inherit the exact reaction subject grant/,
    )
    assert.throws(() => host.install(Unsafe, undefined, { realm }), /was not admitted/)

    // This ordinary spawn graph has no attached subject to protect.
    const Ordinary = defineComponent(
      { name: 'ordinary parent', requires: [Subject], children: [Middle] },
      () => {},
    )
    assert.doesNotThrow(() => createLifecycleRuntime({ roots: [Ordinary] }))
  })
}

test('a protected subject lane cannot also have a local provision in the same component', () => {
  const SelfShadow = defineComponent(
    { name: 'direct shadow', requires: [Subject], provides: [Tools] },
    () => {},
  )
  assert.throws(
    () => createLifecycleRuntime({ roots: [pluginWith(SelfShadow)] }),
    /cannot provide its captured reaction subject lane/,
  )

  const OptionalShadow = defineComponent(
    { name: 'optional descendant shadow', optional: [Subject], provides: [Tools] },
    () => {},
  )
  const Attachment = defineComponent(
    { name: 'attachment', requires: [Subject], children: [OptionalShadow] },
    () => {},
  )
  assert.throws(
    () => createLifecycleRuntime({ roots: [pluginWith(Attachment)] }),
    /optional descendant shadow cannot provide its captured reaction subject lane/,
  )
  assert.doesNotThrow(() => createLifecycleRuntime({ roots: [Attachment] }))
})

test('a descendant can still resolve an independent private provision of the same service', async () => {
  const Agent = defineComponent({ name: 'agent', exports: [Tools] }, (ctx) => ctx.provide(Tools))
  let usedPrivate = false
  const LocalChild = defineComponent({ name: 'local descendant', requires: [local(Tools)] }, (ctx) => {
    ctx.use(Tools).hidden('files', { value: 'local' })
    usedPrivate = true
  })
  const Independent = defineComponent(
    { name: 'independent private provision', provides: [Tools], children: [LocalChild] },
    (ctx) => {
      ctx.provide(Tools)
      ctx.spawn(LocalChild, undefined)
    },
  )
  const Attachment = defineComponent(
    { name: 'attachment', requires: [Subject], children: [Independent] },
    (ctx) => ctx.spawn(Independent, undefined),
  )
  const Plugin = pluginWith(Attachment)
  const runtime = createLifecycleRuntime({ roots: [Agent, Plugin] })
  const agent = runtime.install(Agent, undefined)
  const plugin = runtime.install(Plugin, undefined)
  runtime.react(plugin, Attachment, agent, undefined)
  assert.equal(usedPrivate, true)
  assert.deepEqual(await runtime.bind(Tools).hidden('files'), { kind: 'absent' })
  await runtime.dispose(plugin)
  await runtime.dispose(agent)
  assert.deepEqual(runtime.inspect(), { instances: [], cleanupFailures: [] })
})

test('reaction edges participate in the same dependency rank admission', () => {
  const Added = defineService('attachment export', {})
  const Effect = defineComponent(
    { name: 'attachment', requires: [Subject], exports: [Added] },
    () => {},
  )
  const Plugin = defineComponent(
    { name: 'cyclic plugin', requires: [Added], reactions: [{ component: Effect, subject: Subject }] },
    () => {},
  )
  assert.throws(() => createLifecycleRuntime({ roots: [Plugin] }), /dependency cycle/)
})

test('only host code can attach a reaction to two active endpoints', async () => {
  const Agent = defineComponent({ name: 'agent', exports: [Tools] }, (ctx) => ctx.provide(Tools))
  let started = false
  const Effect = defineComponent({ name: 'effect', requires: [Subject] }, () => {
    started = true
  })
  const Plugin = pluginWith(Effect)
  const Port = defineService('probe', { attach: callback() })
  let runtime, plugin, agent, notificationError
  const Probe = defineComponent({ name: 'probe', exports: [Port] }, (ctx) => {
    ctx.provide(Port)
    ctx.use(Port).attach(() => {
      assert.throws(() => runtime.react(plugin, Effect, agent, undefined), /from a business callback/)
      return true
    })
    ctx.signal.addEventListener('abort', () => {
      try {
        runtime.react(plugin, Effect, agent, undefined)
      } catch (error) {
        notificationError = error
      }
    })
  })
  runtime = createLifecycleRuntime({ roots: [Agent, Plugin, Probe] })
  plugin = runtime.install(Plugin, undefined)
  agent = runtime.install(Agent, undefined)
  const probe = runtime.install(Probe, undefined)
  try {
    assert.deepEqual(await runtime.bind(Port).attach(null), { kind: 'value', value: true })
    await runtime.dispose(probe)
    assert.match(notificationError?.message ?? '', /Invoke intersection reactions from the host/)
    assert.equal(started, false)
  } finally {
    await runtime.dispose(probe)
    await runtime.dispose(plugin)
    await runtime.dispose(agent)
  }
})

test('reaction declarations retain normal component config and scoped capability types', () => {
  const source = fileURLToPath(new URL('./reaction.types.ts', import.meta.url))
  const program = ts.createProgram([source], {
    module: ts.ModuleKind.NodeNext,
    target: ts.ScriptTarget.ES2022,
    noEmit: true,
    strict: true,
    skipLibCheck: true,
  })
  assert.deepEqual(
    ts
      .getPreEmitDiagnostics(program)
      .map(({ messageText }) => ts.flattenDiagnosticMessageText(messageText, '\n')),
    [],
  )
})
