import assert from 'node:assert/strict'
import { existsSync, realpathSync } from 'node:fs'
import { mkdir, mkdtemp, realpath, rm, writeFile } from 'node:fs/promises'
import { tmpdir } from 'node:os'
import { join } from 'node:path'
import { DatabaseSync } from 'node:sqlite'
import { setTimeout as delay } from 'node:timers/promises'
import { fileURLToPath } from 'node:url'
import { defineComponent, select } from 'cordis-safe'
import {
  CatalogRead,
  createManagedHarness,
  SessionSubscribe,
  Tools,
} from '../../examples/agent-harness/app.ts'
import { reader } from '../../examples/agent-harness/domain.ts'

const prompt = 'read work.txt'
const body = 'Agent projected multicast workspace data\n'
const journalObserver = 'session completion observer'
const heldSubscriber = 'retiring session completion observer'

function only(trace, predicate, subject) {
  const rows = trace.filter(predicate)
  assert.equal(rows.length, 1, subject)
  return rows[0]
}

function eventOf(kind, fields) {
  return (event) =>
    event.kind === kind && Object.entries(fields).every(([key, value]) => event[key] === value)
}

function operation(trace, call, kind, ticket) {
  return only(
    trace,
    (event) =>
      event.kind === 'invocation' &&
      event.call === call &&
      event.action.kind === kind &&
      (ticket === undefined || event.action.ticket === ticket),
    kind + ' for call ' + call,
  )
}

function precedes(trace, ...events) {
  const indices = events.map((event) => trace.indexOf(event))
  assert.ok(indices.every((index, i) => index >= 0 && (i === 0 || index > indices[i - 1])))
}

function checkRoute(trace, window, registry, subscriber, audience) {
  const prefix = trace.slice(window.start, window.admitted)
  const route = only(
    prefix,
    (event) => event.kind === 'route' && event.mode === 'broadcast',
    'one broadcast for the selected transcript',
  )
  assert.equal(route.generation, registry)
  assert.equal(route.result, 'value')
  assert.ok(route.authority && route.caller !== null && route.work !== null)
  const publisher = only(
    trace,
    eventOf('projection', { projection: route.authority.projection }),
    'publisher declaration',
  )
  assert.equal(publisher.service, route.service)
  assert.deepEqual(publisher.invoke, [route.authority.member])
  assert.deepEqual(publisher.activate, [])
  assert.notEqual(publisher.projection, subscriber.projection)
  assert.deepEqual(subscriber.activate, [route.authority.member])
  assert.deepEqual(subscriber.invoke, [])
  assert.equal(subscriber.service, route.service)

  const turn = only(trace, eventOf('local-scope', { call: route.caller }), 'turn scope')
  const parent = only(trace, eventOf('call', { call: turn.parent }), 'host run call')
  const begin = only(trace, eventOf('begin', { generation: parent.owner }), 'driver generation')
  const root = only(trace, eventOf('root', { instance: begin.instance }), 'driver root')
  const declaration = only(
    trace,
    eventOf('declare', { component: root.component }),
    'driver declaration',
  )
  assert.ok(declaration.projectionGrants.projections.includes(publisher.projection))
  assert.ok(!declaration.projectionGrants.projections.includes(subscriber.projection))

  const start = operation(trace, turn.call, 'call-start', route.work)
  assert.deepEqual(start.action.provider, [route.service, route.generation])
  assert.deepEqual(start.action.authority, route.authority)

  const selection = only(trace, eventOf('select', { request: route.request }), 'listener snapshot')
  const calls = trace.filter(eventOf('call', { request: route.request }))
  const committed = only(trace, eventOf('route-end', { request: route.request }), 'admitted batch')
  assert.equal(selection.result, 'value')
  assert.equal(committed.successful, true)
  assert.deepEqual(
    calls.map(({ registration }) => registration),
    selection.registrations,
  )
  assert.deepEqual(calls.map(({ owner }) => owner).toSorted(), audience.toSorted())
  assert.equal(new Set(selection.registrations).size, audience.length)
  const listenerAcks = calls.map((call) => {
    assert.equal(call.registry, registry)
    assert.ok(call.pins.includes(registry) && call.pins.includes(call.owner))
    const owned = only(trace, eventOf('own', { token: call.registration }), 'exact owned registration')
    assert.deepEqual(owned.binding, [route.service, registry])
    assert.equal(owned.generation, call.owner)
    assert.equal(owned.position, selection.position)
    assert.deepEqual(owned.authority, {
      projection: subscriber.projection,
      member: route.authority.member,
    })
    return only(trace, eventOf('ack', { call: call.call }), 'listener acknowledgment')
  })

  const finish = operation(trace, turn.call, 'operation-finish', route.work)
  const turnAck = only(trace, eventOf('ack', { call: turn.call }), 'turn scope acknowledgment')
  const parentAck = only(trace, eventOf('ack', { call: turn.parent }), 'host run acknowledgment')
  precedes(trace, parent, turn, start, route, selection, ...calls, committed)
  for (const ack of listenerAcks) precedes(trace, committed, ack, finish, turnAck, parentAck)
  const resource = only(
    prefix,
    (event) => event.kind === 'invocation' && event.action.kind === 'reserve',
    'file lease reservation',
  )
  const { ticket } = resource.action
  precedes(
    trace,
    resource,
    operation(trace, resource.call, 'acquired', ticket),
    operation(trace, resource.call, 'claim', ticket),
    operation(trace, resource.call, 'released', ticket),
    route,
  )

  return {
    index: trace.indexOf(route),
    parent: parent.call,
    turn: turn.call,
    provider: registry,
    publisher: publisher.projection,
    subscriber: subscriber.projection,
    selected: selection.registrations,
    admissions: calls.map(({ call, owner, pins }) => ({ call, owner, pins })),
  }
}

export async function runAgentMulticastEvidence() {
  const temporary = await mkdtemp(join(tmpdir(), 'cordis-agent-multicast-'))
  try {
    const database = join(temporary, 'journal.sqlite')
    const workspace = join(temporary, 'workspace')
    await mkdir(workspace)
    const filesystem = await realpath(workspace)
    await writeFile(join(filesystem, 'work.txt'), body)
    const actions = []
    const notices = []
    const audited = []
    const refused = []
    const directoryReads = []
    const ready = Promise.withResolvers()
    const resume = Promise.withResolvers()
    const sameMask = select(Tools, { activate: ['completed'] })
    const suspect = new Error('The retiring audit destination refused this transcript.')
    const RetiringAudit = defineComponent(
      { name: heldSubscriber, requires: [CatalogRead, SessionSubscribe] },
      (ctx) => {
        ctx.use(SessionSubscribe).completed(async (record, scope) => {
          audited.push(record)
          assert.throws(() => scope.use(SessionSubscribe).completed(record), TypeError)
          refused.push('subscriber emission')
          assert.throws(() => scope.use(Tools), TypeError)
          refused.push('full protocol acquisition')
          assert.throws(() => scope.use(sameMask), TypeError)
          refused.push('unguarded equal-mask acquisition')
          ready.resolve()
          await resume.promise
          const directory = await scope.use(CatalogRead).directory()
          assert.equal(directory.kind, 'value')
          directoryReads.push(directory.value.map(({ value }) => value.name))
          throw suspect
        })
      },
    )
    const agent = await createManagedHarness(
      { filesystem, database, actions, notices },
      { extensions: [RetiringAudit], traceLifecycle: true },
    )
    const { runtime } = agent
    const trace = []
    const capture = () => {
      trace.push(...agent.trace())
      return trace.length
    }
    const audit = runtime.install(RetiringAudit, undefined)
    const disposers = [() => runtime.dispose(audit)]
    let held
    let retirement
    let closed = false
    try {
      disposers.push(await agent.mount(reader))
      disposers.push(await agent.rule('read', { allow: true, byteLimit: 1024 }, 1))
      const generations = new Map(
        runtime.inspect().instances.map(({ component, generation }) => [component, generation]),
      )
      const originalOwner = generations.get(journalObserver)
      const retiredOwner = generations.get(heldSubscriber)
      const registry = generations.get('tool environment')
      assert.ok([originalOwner, retiredOwner, registry].every(Number.isSafeInteger))

      const result = { kind: 'done', module: reader.module, output: body }
      const transcript = ['held', 'fresh'].map((session) => ({ session, prompt, tool: 'read', result }))
      const before = { start: capture() }
      held = agent.run('held', prompt)
      const timer = new AbortController()
      try {
        await Promise.race([
          ready.promise,
          held.then(() => assert.fail('The held subscriber failed to reach the retirement barrier.')),
          delay(10_000, undefined, { signal: timer.signal }).then(() => {
            assert.fail('The held subscriber did not receive a transcript.')
          }),
        ])
      } finally {
        timer.abort()
      }
      before.admitted = capture()
      assert.deepEqual(await agent.history('held'), [transcript[0]])
      let retired = false
      retirement = runtime.dispose(audit).then(() => {
        retired = true
      })
      const after = { start: capture() }
      assert.deepEqual(await agent.run('fresh', prompt), result)
      after.admitted = capture()
      assert.equal(retired, false)
      assert.deepEqual(notices, transcript)
      assert.deepEqual(audited, [transcript[0]])
      assert.deepEqual(refused, [
        'subscriber emission',
        'full protocol acquisition',
        'unguarded equal-mask acquisition',
      ])

      resume.resolve()
      assert.deepEqual(await held, result)
      await retirement
      assert.deepEqual(directoryReads, [['read']])
      assert.deepEqual(await agent.history('fresh'), [transcript[1]])
      for (const dispose of disposers.reverse()) await dispose()
      await agent.close()
      closed = true
      capture()

      assert.deepEqual(runtime.inspect(), { instances: [], cleanupFailures: [] })
      assert.deepEqual(
        actions,
        ['held', 'fresh'].flatMap((session) => [
          'audit-start:' + session + ':read',
          'open:' + session + ':' + reader.module,
          'close:' + session + ':' + reader.module,
          'audit-end:' + session + ':read',
        ]),
      )
      const saved = new DatabaseSync(database, { readOnly: true })
      try {
        assert.deepEqual(
          saved
            .prepare('SELECT session, prompt, tool, result FROM turns ORDER BY id')
            .all()
            .map(({ session, prompt, tool, result }) => ({
              session,
              prompt,
              tool,
              result: JSON.parse(result),
            })),
          transcript,
        )
      } finally {
        saved.close()
      }

      const originalRegistration = only(
        trace,
        eventOf('own', { generation: originalOwner, resource: 'registry' }),
        'production observer registration',
      )
      const subscriber = only(
        trace,
        eventOf('projection', { projection: originalRegistration.authority.projection }),
        'subscriber declaration',
      )
      const joined = checkRoute(trace, before, registry, subscriber, [originalOwner, retiredOwner])
      const survivor = checkRoute(trace, after, registry, subscriber, [originalOwner])
      assert.deepEqual(survivor.selected, [originalRegistration.token])
      const oldDelivery = joined.admissions.find(({ owner }) => owner === retiredOwner)
      const close = only(trace, eventOf('close', { generation: retiredOwner }), 'subscriber close')
      const ack = only(
        trace,
        eventOf('ack', { call: oldDelivery.call }),
        'held subscriber acknowledgment',
      )
      const finish = only(trace, eventOf('finish', { generation: retiredOwner }), 'subscriber finish')
      precedes(trace, trace[joined.index], close, trace[survivor.index], ack, finish)
      return {
        trace,
        summary: {
          transcript,
          notices,
          audited,
          refused,
          directoryReads,
          actions,
          routes: [joined, survivor],
          retirement: {
            owner: retiredOwner,
            close: trace.indexOf(close),
            ack: trace.indexOf(ack),
            finish: trace.indexOf(finish),
          },
        },
      }
    } finally {
      resume.resolve()
      await Promise.allSettled([held, retirement])
      if (!closed) {
        for (const dispose of disposers) await dispose()
        await agent.close()
      }
    }
  } finally {
    await rm(temporary, { recursive: true, force: true })
  }
}

const script = fileURLToPath(import.meta.url)
if (process.argv[1] && existsSync(process.argv[1]) && realpathSync(process.argv[1]) === script) {
  const { summary } = await runAgentMulticastEvidence()
  console.log(JSON.stringify(summary))
}
