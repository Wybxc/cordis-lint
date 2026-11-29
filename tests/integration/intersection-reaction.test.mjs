import assert from 'node:assert/strict'
import { createHook } from 'node:async_hooks'
import { DatabaseSync } from 'node:sqlite'
import { test } from 'node:test'
import * as cordisSafe from 'cordis-safe'
import { runRealmReactionEvidence } from '../../verification/conformance/reaction-replay-evidence.mjs'
import {
  callback,
  createLifecycleRuntime,
  defineComponent,
  defineService,
  priorityRegister,
  select,
} from 'cordis-safe'

const Tools = defineService('agent-scoped tool policy', { restriction: priorityRegister() })
const Subject = select(Tools, { activate: ['restriction'] })
const Lost = defineService('optional plugin configuration', {})
const AppA = defineService('agent A', { inspect: callback() })
const AppB = defineService('agent B', { inspect: callback() })
const empty = { kind: 'value', value: { kind: 'absent' } }
const hidden = { kind: 'value', value: { kind: 'value', value: 'deny' } }
const gate = () => ({ entered: Promise.withResolvers(), finish: Promise.withResolvers() })

function installedAgents() {
  const audit = []
  const databases = new Map()
  const readDatabase = (label) => {
    assert.equal(databases.get(label).prepare('SELECT label FROM owner').get().label, label)
  }
  function agent(name, ingress) {
    return defineComponent({ name, exports: [Tools, ingress] }, (ctx, label) => {
      ctx.acquire({
        acquire() {
          const db = new DatabaseSync(':memory:')
          db.exec('CREATE TABLE owner (label TEXT)')
          db.prepare('INSERT INTO owner VALUES (?)').run(label)
          databases.set(label, db)
          audit.push('agent open ' + label)
          return db
        },
        release(db) {
          db.close()
          audit.push('agent close ' + label)
        },
      })
      ctx.provide(Tools)
      ctx.provide(ingress)
      ctx.use(ingress).inspect((key, scope) => scope.use(Tools).restriction(key))
    })
  }
  const AgentA = agent('agent A', AppA)
  const AgentB = agent('agent B', AppB)
  const Descendant = defineComponent(
    { name: 'exact subject descendant', requires: [Subject] },
    (ctx) => {
      ctx.use(Subject).restriction('nested', { value: 'deny' })
    },
  )
  const Restrict = defineComponent(
    { name: 'restrict attached agent', requires: [Subject], children: [Descendant] },
    (ctx, config) => {
      ctx.acquire({
        acquire() {
          audit.push('effect open ' + config.label)
        },
        async release() {
          readDatabase(config.label)
          audit.push('effect cleanup ' + config.label)
          config.gate.entered.resolve()
          await config.gate.finish.promise
          readDatabase(config.label)
          audit.push('effect release ' + config.label)
        },
      })
      ctx.use(Subject).restriction('files', { value: 'deny' })
      ctx.spawn(Descendant, undefined)
    },
  )
  const Missing = defineComponent(
    { name: 'requires missing setting', requires: [Subject, Lost] },
    () => {
      audit.push('invalid effect committed')
    },
  )
  const Plugin = defineComponent(
    {
      name: 'independent plugin',
      optional: [Lost],
      reactions: [
        { component: Restrict, subject: Subject },
        { component: Missing, subject: Subject },
      ],
    },
    (ctx) => {
      ctx.acquire({
        acquire: () => audit.push('plugin open'),
        release: () => audit.push('plugin close'),
      })
    },
  )
  const runtime = createLifecycleRuntime({ roots: [Plugin, AgentA, AgentB], traceLifecycle: true })
  return { runtime, AgentA, AgentB, Plugin, Restrict, Missing, audit, readDatabase }
}

test('effects target one exact agent generation and hold both endpoints through their one inverse', async () => {
  const { runtime, AgentA, AgentB, Plugin, Restrict, Missing, audit } = installedAgents()
  const plugin = runtime.install(Plugin, undefined)
  const a = runtime.install(AgentA, 'A')
  const b = runtime.install(AgentB, 'B')
  const aGate = gate()
  const bGate = gate()
  const aRead = runtime.bind(AppA).inspect
  const bRead = runtime.bind(AppB).inspect
  let replacement, closeA, closeB, closePlugin
  try {
    assert.deepEqual(await runtime.bind(Tools).restriction('files'), { kind: 'conflict' })
    assert.deepEqual(await aRead('files'), empty)
    assert.deepEqual(await bRead('files'), empty)
    let reservations = 0
    const allocationProbe = createHook({
      init(_id, kind) {
        if (kind === 'PROMISE') reservations++
      },
    })
    allocationProbe.enable()
    try {
      assert.throws(() => runtime.react(plugin, Missing, a, undefined), /required captures/)
    } finally {
      allocationProbe.disable()
    }
    assert.equal(reservations, 0)
    assert.ok(!audit.includes('invalid effect committed'))
    assert.throws(() => runtime.react(plugin, Restrict, {}, { label: 'x' }), /component handle/)
    assert.throws(() => runtime.react(a, Restrict, b, { label: 'x' }), /declared edge/)
    assert.throws(
      () => runtime.react(plugin, Restrict, plugin, { label: 'x' }),
      /exact declared reaction lane/,
    )
    runtime.react(plugin, Restrict, a, { label: 'A', gate: aGate })
    assert.deepEqual(await aRead('files'), hidden)
    assert.deepEqual(await aRead('nested'), hidden)
    assert.deepEqual(await bRead('nested'), empty)
    runtime.react(plugin, Restrict, b, { label: 'B', gate: bGate })
    assert.deepEqual(await bRead('files'), hidden)
    assert.deepEqual(await bRead('nested'), hidden)

    closeA = runtime.dispose(a)
    await aGate.entered.promise
    assert.ok(!audit.includes('agent close A') && !audit.includes('plugin close'))
    assert.throws(() => runtime.react(plugin, Restrict, a, { label: 'A' }), /live endpoint/)
    replacement = runtime.install(AgentA, 'replacement A')
    assert.deepEqual(await aRead('files'), empty)
    assert.deepEqual(await bRead('files'), hidden)
    aGate.finish.resolve()
    await closeA
    assert.ok(audit.indexOf('effect release A') < audit.indexOf('agent close A'))

    closePlugin = runtime.dispose(plugin)
    assert.deepEqual(await bRead('files'), empty)
    assert.deepEqual(await bRead('nested'), empty)
    closeB = runtime.dispose(b)
    await bGate.entered.promise
    assert.ok(!audit.includes('agent close B') && !audit.includes('plugin close'))
    bGate.finish.resolve()
    await Promise.all([closePlugin, closeB])
    for (const endpoint of ['agent close B', 'plugin close']) {
      assert.ok(audit.indexOf('effect release B') < audit.indexOf(endpoint))
    }
  } finally {
    aGate.finish.resolve()
    bGate.finish.resolve()
    await Promise.allSettled([closeA, closeB, closePlugin])
    for (const handle of [replacement, a, b, plugin].filter(Boolean)) await runtime.dispose(handle)
  }
  assert.deepEqual(runtime.inspect(), { instances: [], cleanupFailures: [] })
  for (const label of ['A', 'B'])
    assert.equal(audit.filter((entry) => entry === 'effect release ' + label).length, 1)

  const tape = runtime.takeLifecycleTrace()
  const attachments = tape.filter(({ kind }) => kind === 'attach-reaction')
  assert.equal(attachments.length, 2)
  const [first, second] = attachments
  assert.equal(first.owner, second.owner)
  assert.equal(first.service, second.service)
  assert.notEqual(first.subject, second.subject)
  const ownerDeclaration = tape.find(({ kind, reactions }) => kind === 'declare' && reactions)
  assert.equal(ownerDeclaration.reactions[first.edge].component, first.component)
  const projection = ownerDeclaration.reactions[first.edge].projection
  assert.ok(Number.isSafeInteger(projection))
  for (const [attachment, endpoint] of [
    [first, first.subject],
    [second, second.owner],
  ]) {
    const begin = tape.find(
      ({ kind, instance }) => kind === 'begin' && instance === attachment.instance,
    )
    const spawn = tape.find(
      ({ kind, generation }) => kind === 'spawn' && generation === begin.generation,
    )
    const child = tape.find(({ kind, instance }) => kind === 'begin' && instance === spawn.instance)
    for (const started of [begin, child]) {
      assert.deepEqual(started.view, [[attachment.service, attachment.subject]])
      const data = tape.find(
        ({ kind, generation, resource }) =>
          kind === 'own' && generation === started.generation && resource === 'data',
      )
      assert.deepEqual(data.binding, [attachment.service, attachment.subject])
      assert.equal(data.authority.projection, projection)
    }
    const close = tape.find(({ kind, generation }) => kind === 'close' && generation === endpoint)
    assert.deepEqual(
      new Set(close.generations),
      new Set([endpoint, begin.generation, child.generation]),
    )
    assert.equal(
      tape.filter(({ kind, generation }) => kind === 'clean' && generation === begin.generation).length,
      1,
    )
  }
})

test('fully retiring the plugin leaves its previously attached subject serving', async () => {
  const { runtime, AgentB, Plugin, Restrict, audit, readDatabase } = installedAgents()
  const plugin = runtime.install(Plugin, undefined)
  const agent = runtime.install(AgentB, 'independent B')
  const held = gate()
  const read = runtime.bind(AppB).inspect
  try {
    runtime.react(plugin, Restrict, agent, { label: 'independent B', gate: held })
    assert.deepEqual(await read('nested'), hidden)
    const closing = runtime.dispose(plugin)
    await held.entered.promise
    assert.deepEqual(await read('nested'), empty)
    held.finish.resolve()
    await closing
    assert.deepEqual(await read('files'), empty)
    readDatabase('independent B')
    assert.equal(audit.filter((entry) => entry === 'effect release independent B').length, 1)
    assert.ok(!audit.includes('agent close independent B'))
  } finally {
    held.finish.resolve()
    await runtime.dispose(plugin)
    await runtime.dispose(agent)
  }
  assert.deepEqual(runtime.inspect(), { instances: [], cleanupFailures: [] })
})

test('subject retirement during native promise allocation revalidates before effect insertion', async () => {
  const { runtime, AgentA, Plugin, Restrict, audit } = installedAgents()
  const plugin = runtime.install(Plugin, undefined)
  const target = runtime.install(AgentA, 'race target')
  const config = { label: 'race target', gate: gate() }
  let armed = true
  const hook = createHook({
    init(_id, kind) {
      if (armed && kind === 'PROMISE') {
        armed = false
        runtime.requestDispose(target)
      }
    },
  })
  try {
    hook.enable()
    assert.throws(
      () => runtime.react(plugin, Restrict, target, config),
      /no longer has two live endpoints and all required captures/,
    )
  } finally {
    hook.disable()
    await runtime.dispose(target)
    await runtime.dispose(plugin)
  }
  assert.ok(!audit.includes('effect open race target'))
  assert.ok(!runtime.takeLifecycleTrace().some(({ kind }) => kind === 'attach-reaction'))
  assert.deepEqual(runtime.inspect(), { instances: [], cleanupFailures: [] })
})

test('a subject close removes an unbegun attachment before cleaning the endpoint', async () => {
  const Trigger = defineComponent({ name: 'independent cleanup trigger' }, () => {})
  const Provider = defineComponent({ name: 'subject', exports: [Tools] }, (ctx) => ctx.provide(Tools))
  let began = false
  const Effect = defineComponent({ name: 'unbegun attachment', requires: [Subject] }, () => {
    began = true
  })
  const Plugin = defineComponent(
    { name: 'attachment owner', reactions: [{ component: Effect, subject: Subject }] },
    () => {},
  )
  const runtime = createLifecycleRuntime({ roots: [Plugin, Provider, Trigger], traceLifecycle: true })
  const plugin = runtime.install(Plugin, undefined)
  const subject = runtime.install(Provider, undefined)
  const trigger = runtime.install(Trigger, undefined)
  let armed = true
  let effect
  let hookError
  const hook = createHook({
    init(_id, kind) {
      if (!armed || kind !== 'PROMISE') return
      armed = false
      try {
        effect = runtime.react(plugin, Effect, subject, undefined)
        runtime.requestDispose(subject)
      } catch (error) {
        hookError = error
      }
    },
  })
  try {
    hook.enable()
    // The trigger schedules a cleanup promise during the pump. The nested
    // attachment cannot begin until the active pump resumes.
    runtime.requestDispose(trigger)
  } finally {
    hook.disable()
    await runtime.dispose(trigger)
    await runtime.dispose(subject)
    await runtime.dispose(plugin)
  }
  assert.ifError(hookError)
  assert.ok(effect)
  await runtime.dispose(effect)
  assert.equal(began, false)
  const tape = runtime.takeLifecycleTrace()
  const attach = tape.find(({ kind }) => kind === 'attach-reaction')
  assert.ok(attach)
  assert.ok(!tape.some(({ kind, instance }) => kind === 'begin' && instance === attach.instance))
  const removed = tape.findIndex(
    ({ kind, instance }) => kind === 'remove' && instance === attach.instance,
  )
  const clean = tape.findIndex(
    ({ kind, generation }) => kind === 'clean' && generation === attach.subject,
  )
  assert.ok(removed >= 0 && removed < clean)
  assert.deepEqual(runtime.inspect(), { instances: [], cleanupFailures: [] })
})

test('a reaction keeps the imported subject separate from its own and other Realm lanes', async () => {
  await runRealmReactionEvidence(cordisSafe)
})
