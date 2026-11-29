import assert from 'node:assert/strict'
import { mkdtempSync, rmSync } from 'node:fs'
import { tmpdir } from 'node:os'
import { join } from 'node:path'
import { DatabaseSync } from 'node:sqlite'
import { wireChronological } from './chronological-managed.mjs'

function openPublication(directory, revision, title, citation, actions) {
  const filename = join(directory, revision + '.sqlite')
  const db = new DatabaseSync(filename)
  try {
    db.exec('CREATE TABLE publication(revision INTEGER, title TEXT, citation TEXT)')
    db.prepare('INSERT INTO publication VALUES (?, ?, ?)').run(revision, title, citation)
    const summary = db.prepare('SELECT revision, title FROM publication')
    const details = db.prepare('SELECT revision, citation FROM publication')
    actions.push('open:' + revision)
    return {
      summary() {
        const row = summary.get()
        return [row.revision, row.title]
      },
      details() {
        const row = details.get()
        return [row.revision, row.citation]
      },
      close() {
        db.close()
        rmSync(filename)
        actions.push('close:' + revision)
      },
    }
  } catch (error) {
    db.close()
    throw error
  }
}

function components(api) {
  const { callback, defineComponent, defineService, operation, priorityRegister, select } = api
  const Document = defineService('prompt document', { part: priorityRegister() })
  const Policy = defineService('disclosure rule', { rule: priorityRegister() })
  const Published = defineService('grouped SQLite publication', {
    summary: operation(),
    details: operation(),
    internal: operation(),
  })
  const Plain = defineService('ordinary operations', { summary: operation() })
  const Client = defineService('publication client', { run: callback() })
  const DocumentRead = select(Document, { invoke: ['part'] })
  const PolicyRead = select(Policy, { invoke: ['rule'] })
  const Visible = select(Published, { invoke: ['summary', 'details'] })
  const Lookalike = select(Published, { invoke: ['summary', 'details'] })
  const NoInvoke = select(Published, { invoke: [] })

  const Source = defineComponent({ name: 'inputs', exports: [Document, Policy, Plain] }, (ctx) => {
    ctx.provide(Document)
    ctx.provide(Policy)
    ctx.provide(Plain, {
      async summary() {
        return 'ordinary'
      },
    })
    ctx.use(Document).part('current', { value: 'old overview' })
    ctx.use(Policy).rule('current', { value: 'old private citation' })
  })

  const Update = defineComponent(
    { name: 'publication update', requires: [Document, Policy] },
    (ctx) => {
      ctx.use(Document).part('current', { value: 'new overview', priority: 1 })
      ctx.use(Policy).rule('current', { value: 'new public citation', priority: 1 })
    },
  )

  const Publisher = defineComponent(
    { name: 'publisher', requires: [DocumentRead, PolicyRead], exports: [Published] },
    (ctx, { directory, actions, initial, late }) => {
      ctx.derive(
        [
          { service: DocumentRead, member: 'part', keys: ['current'] },
          { service: PolicyRead, member: 'rule', keys: ['current'] },
        ],
        Published,
        async ({ revision, observations: [document, policy] }, attempt) => {
          if (revision === 0 && initial) {
            initial.entered.resolve()
            await initial.resume.promise
          }
          assert.equal(document.kind, 'value')
          assert.equal(policy.kind, 'value')
          const open = () => openPublication(directory, revision, document.value, policy.value, actions)
          const delay = revision === 1 && late
          const db = await attempt.acquire({
            acquire: delay
              ? async (signal) => {
                  delay.acquire.entered.resolve(signal)
                  await delay.acquire.resume.promise
                  return open()
                }
              : open,
            release: delay
              ? async (lease) => {
                  delay.release.entered.resolve()
                  await delay.release.resume.promise
                  lease.close()
                  if (delay.failure !== undefined) throw delay.failure
                }
              : (lease) => lease.close(),
          })
          if (delay) delay.prepared = true
          return {
            async summary(gate) {
              if (gate) {
                gate.entered.resolve()
                await gate.resume.promise
              }
              return db.summary()
            },
            async details() {
              return db.details()
            },
            async internal() {
              return 'not granted'
            },
          }
        },
      )
    },
  )

  const PublisherOwner = defineComponent(
    {
      name: 'publisher owner',
      requires: [PolicyRead],
      reactions: [{ component: Publisher, subject: DocumentRead }],
    },
    () => {},
  )

  const Reader = defineComponent(
    { name: 'reader', requires: [Visible, NoInvoke, Plain], exports: [Client] },
    (ctx) => {
      ctx.provide(Client)
      ctx.use(Client).run((job, scope) => {
        if (job.mode === 'borrow') return job.methods.details()
        if (job.mode === 'try-reference') return scope.withPublication(job.ref, job.body)
        if (job.mode === 'detach') {
          return scope.withPublication(Visible, (methods) => {
            void methods.summary(job.gate)
            const late = Promise.resolve().then(() => methods.details())
            void late.catch(() => {})
            job.late.resolve(
              late.then(
                () => true,
                () => false,
              ),
            )
            throw job.failure
          })
        }
        const read = async (methods) => {
          const summary = await methods.summary()
          if (job.pause) {
            job.pause.entered.resolve({ methods, summary })
            await job.pause.resume.promise
          }
          return { summary, details: await methods.details() }
        }
        if (job.mode === 'discard-publication') {
          void scope.withPublication(Visible, read)
          return 'dispatched'
        }
        return job.mode === 'use' ? read(scope.use(Visible)) : scope.withPublication(Visible, read)
      })
    },
  )
  return {
    Source,
    Publisher,
    PublisherOwner,
    Reader,
    Update,
    Client,
    Plain,
    Published,
    Visible,
    Lookalike,
    NoInvoke,
  }
}

export function createPublicationFixture(
  api,
  {
    holdInitial = false,
    holdNextAcquisition = false,
    lateReleaseFailure,
    traceRetirementScheduling = false,
    attached = false,
  } = {},
) {
  const references = components(api)
  const { Source, Publisher, PublisherOwner, Reader, Update, Client } = references
  const runtime = api.createLifecycleRuntime({
    roots: [Source, attached ? PublisherOwner : Publisher, Reader, Update],
    traceReactive: true,
    traceLifecycle: true,
    traceChronological: true,
    traceRetirementScheduling,
  })
  const directory = mkdtempSync(join(tmpdir(), 'cordis-publication-lease-'))
  const actions = []
  const pauses = []
  function pause() {
    const gate = { entered: Promise.withResolvers(), resume: Promise.withResolvers() }
    pauses.push(gate)
    return gate
  }
  const initial = holdInitial ? pause() : undefined
  assert.ok(holdNextAcquisition || lateReleaseFailure === undefined)
  const late = holdNextAcquisition
    ? { acquire: pause(), release: pause(), prepared: false, failure: lateReleaseFailure }
    : undefined
  const source = runtime.install(Source, undefined)
  const handles = [source]
  const config = { directory, actions, initial, late }
  let publisher
  if (attached) {
    const owner = runtime.install(PublisherOwner, undefined)
    handles.push(owner)
    publisher = runtime.react(owner, Publisher, source, config)
  } else {
    publisher = runtime.install(Publisher, config)
  }
  const reader = runtime.install(Reader, undefined)
  handles.push(publisher, reader)
  return {
    runtime,
    actions,
    pause,
    initial,
    late,
    references,
    run: runtime.bind(Client).run,
    update: () => handles.push(runtime.install(Update, undefined)),
    retirePublisher: () => runtime.dispose(attached ? source : publisher),
    retireReader: () => runtime.dispose(reader),
    async close() {
      for (const gate of pauses) gate.resume.resolve()
      try {
        for (const handle of handles.reverse()) await runtime.dispose(handle)
        const errors = runtime.inspect().cleanupFailures.map(({ error }) => error)
        assert.equal(errors.length, lateReleaseFailure === undefined ? 0 : 1)
        if (lateReleaseFailure !== undefined) assert.equal(errors[0], lateReleaseFailure)
      } finally {
        rmSync(directory, { recursive: true, force: true })
      }
    },
  }
}

export const oldPublication = { summary: [0, 'old overview'], details: [0, 'old private citation'] }
export const newPublication = { summary: [1, 'new overview'], details: [1, 'new public citation'] }
const value = (result) => ({ kind: 'value', value: result })

export async function runPublicationLeaseEvidence(api, { attached = false } = {}) {
  const rig = createPublicationFixture(api, { attached, traceRetirementScheduling: attached })
  const { runtime, run, pause, actions } = rig
  const leased = pause()
  const pending = pause()
  const late = Promise.withResolvers()
  const failure = new Error('detached SQLite operation outlives its publication body')
  let retained, detached, retired
  try {
    await runtime.settle()
    retained = run({ mode: 'publication', pause: leased })
    assert.deepEqual(
      (await Promise.race([leased.entered.promise, retained])).summary,
      oldPublication.summary,
    )

    detached = run({ mode: 'detach', gate: pending, late, failure })
    void detached.catch(() => {})
    await Promise.race([pending.entered.promise, detached])
    assert.equal(await late.promise, false)
    if (attached) await runtime.drainRetired()

    rig.update()
    await runtime.settle()
    assert.deepEqual(await run({ mode: 'publication' }), value(newPublication))
    retired = rig.retirePublisher()

    leased.resume.resolve()
    assert.deepEqual(await retained, value(oldPublication))
    assert.equal(actions.includes('close:0'), false)
    pending.resume.resolve()
    await assert.rejects(detached, (error) => error === failure)
    await retired
    assert.equal(actions.filter((action) => action === 'close:0').length, 1)
  } finally {
    leased.resume.resolve()
    pending.resume.resolve()
    await Promise.allSettled([retained, detached, retired])
    await rig.close()
  }

  return { chronology: runtime.takeChronologicalTrace() }
}

function isOperationFinish(receipt, scope) {
  return (
    receipt.kind === 'lifecycle' &&
    receipt.event.kind === 'invocation' &&
    receipt.event.call === scope &&
    receipt.event.action.kind === 'operation-finish'
  )
}

export function verifyPublicationLeaseEvidence(replay, { chronology }) {
  const opens = chronology.filter(({ kind }) => kind === 'publication-open')
  assert.deepEqual(
    opens.map(({ draft }) => draft),
    [0, 0, 1],
  )
  const [held, detached, later] = opens
  const heldOpenAt = chronology.indexOf(held)
  const heldMembers = chronology.filter(
    ({ kind, scope }) => kind === 'publication-member-start' && scope === held.scope,
  )
  assert.equal(heldMembers.length, 2)
  const lateMember = heldMembers[1]
  const lateMemberAt = chronology.indexOf(lateMember)
  const providerCloseAt = chronology.findIndex(
    ({ kind, event }) =>
      kind === 'lifecycle' && event.kind === 'close' && event.generations.includes(held.provider),
  )
  assert.ok(providerCloseAt >= 0 && providerCloseAt < lateMemberAt)
  const detachedFinishAt = chronology.findIndex((receipt) => isOperationFinish(receipt, detached.scope))
  const detachedBodyEndAt = chronology.findIndex(
    ({ kind, event }) =>
      kind === 'lifecycle' &&
      event.kind === 'invocation' &&
      event.call === detached.scope &&
      event.action.kind === 'body-end',
  )
  assert.ok(detachedBodyEndAt >= 0 && detachedBodyEndAt < detachedFinishAt)
  const detachedClose = chronology.find(
    ({ kind, scope }) => kind === 'publication-close' && scope === detached.scope,
  )
  assert.ok(detachedClose)
  const detachedCloseAt = chronology.indexOf(detachedClose)
  assert.ok(detachedFinishAt < detachedCloseAt)
  const declaration = chronology.find(
    ({ kind, watch }) => kind === 'publication-declare' && watch === held.watch,
  )
  const projected = chronology.find(
    ({ kind, event }) =>
      kind === 'lifecycle' && event.kind === 'projection' && event.projection === held.projection,
  )?.event
  assert.ok(declaration && projected)
  const otherProjection = chronology.find(
    ({ kind, event }) =>
      kind === 'lifecycle' &&
      event.kind === 'projection' &&
      event.service === held.lane &&
      event.projection !== held.projection &&
      event.invoke.length === 0,
  )?.event
  assert.ok(otherProjection, 'The fixture declares an actual projection without invocation rights.')
  const denied = declaration.members.find((member) => !projected.invoke.includes(member))
  assert.notEqual(denied, undefined)

  const invalid = [
    [heldOpenAt, { ...held, draft: later.draft }, 'admit a draft before it is published'],
    [heldOpenAt, { ...held, parent: Number.MAX_SAFE_INTEGER }, 'admit without a live parent call'],
    [
      heldOpenAt,
      { ...held, projection: otherProjection.projection },
      'admit with a genuine empty invoke projection',
    ],
    [lateMemberAt, { ...lateMember, draft: later.draft }, 'switch a held operation to the later draft'],
    [
      lateMemberAt,
      { ...lateMember, scope: detached.scope },
      'transfer a live lease member to a different actor',
    ],
    [
      lateMemberAt,
      { ...lateMember, member: Number.MAX_SAFE_INTEGER },
      'invoke an undeclared operation',
    ],
    [
      lateMemberAt,
      { ...lateMember, member: denied },
      'invoke a declared operation outside the projection',
    ],
    [detachedFinishAt, detachedClose, 'close while detached work is pending after body-end'],
    [detachedCloseAt + 1, detachedClose, 'acknowledge the same lease twice'],
    [
      detachedFinishAt,
      {
        kind: 'reactive',
        event: { kind: 'ack', watch: detached.watch, draft: detached.draft, call: detached.lease },
      },
      'bypass the joined child drain with a raw reactive acknowledgment',
    ],
  ]
  const commands = [...chronology.map(wireChronological), 'joint-complete']
  function check(tape, refused, note) {
    const replies = replay(tape.join('\n') + '\n')
      .trimEnd()
      .split('\n')
      .map(JSON.parse)
    assert.equal(replies.length, tape.length, note)
    for (const [index, command] of tape.entries()) {
      assert.equal(replies[index].accepted, index !== refused, note + ' at ' + index + ' ' + command)
    }
  }
  check(commands, -1, 'publication lease evidence')
  for (const [index, receipt, reason] of invalid) {
    check(
      [...commands.slice(0, index), wireChronological(receipt), ...commands.slice(index)],
      index,
      reason,
    )
  }
  console.log(
    `Rocq publication lease replay: ${chronology.length} receipts and ${invalid.length} refused mutations.`,
  )
}
