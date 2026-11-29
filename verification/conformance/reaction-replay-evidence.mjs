import assert from 'node:assert/strict'
import { setImmediate as nextTurn } from 'node:timers/promises'
import { wireDirectLifecycle } from './direct-lifecycle.mjs'
import { wireChronological } from './chronological-managed.mjs'

export async function runReactionReplayEvidence(api) {
  const Policy = api.defineService('agent policy', { view: api.priorityRegister() })
  const Subject = api.select(Policy, { activate: ['view'] })
  const rank = { value: 'deny', priority: 1 }
  const release = Promise.withResolvers()
  const audit = []
  const Agent = api.defineComponent({ name: 'agent', exports: [Policy] }, (ctx, name) => {
    ctx.acquire({ acquire: () => name, release: (label) => void audit.push(label) })
    ctx.provide(Policy)
  })
  const PolicyChild = api.defineComponent({ name: 'policy child', requires: [Subject] }, (ctx) => {
    ctx.use(Subject).view('nested', rank)
  })
  const Effect = api.defineComponent(
    { name: 'restriction', requires: [Subject], children: [PolicyChild] },
    (ctx) => {
      ctx.use(Subject).view('main', rank)
      ctx.acquire({
        acquire: () => undefined,
        async release() {
          audit.push('reaction release starts')
          await release.promise
          audit.push('reaction release finishes')
        },
      })
      ctx.spawn(PolicyChild, undefined)
    },
  )
  const Plugin = api.defineComponent(
    { name: 'plugin', reactions: [{ component: Effect, subject: Subject }] },
    (ctx) => {
      ctx.acquire({ acquire: () => undefined, release: () => void audit.push('plugin') })
    },
  )
  const runtime = api.createLifecycleRuntime({ roots: [Agent, Plugin], traceLifecycle: true })
  const plugin = runtime.install(Plugin, undefined)
  const subject = runtime.install(Agent, 'subject')
  const alternate = runtime.install(Agent, 'alternate')
  const [ownerRow, subjectRow, alternateRow] = runtime.inspect().instances
  try {
    assert.deepEqual(await runtime.bind(Policy).view('main'), { kind: 'conflict' })
    runtime.react(plugin, Effect, subject, undefined)
    const retireSubject = runtime.dispose(subject)
    const retireOwner = runtime.dispose(plugin)
    await nextTurn()
    assert.deepEqual(audit, ['reaction release starts'])
    release.resolve()
    await Promise.all([retireSubject, retireOwner])
    assert.equal(audit[1], 'reaction release finishes')
    assert.deepEqual(new Set(audit.slice(2)), new Set(['plugin', 'subject']))
  } finally {
    release.resolve()
    await Promise.all([runtime.dispose(plugin), runtime.dispose(subject), runtime.dispose(alternate)])
  }
  assert.deepEqual(runtime.inspect(), { instances: [], cleanupFailures: [] })
  return { trace: runtime.takeLifecycleTrace(), ownerRow, subjectRow, alternateRow }
}

export async function runRealmReactionEvidence(api) {
  const {
    callback,
    createLifecycleRuntime,
    defineComponent,
    defineRealm,
    defineService,
    priorityRegister,
    select,
  } = api
  const Tools = defineService('tools', { rule: priorityRegister() })
  const providerRealm = defineRealm('subject source')
  const otherRealm = defineRealm('another subject source')
  const ReadSubject = select(Tools, { activate: ['rule'], invoke: ['rule'] })
  const pluginRealm = defineRealm('plugin', {
    imports: [{ service: Tools, from: providerRealm, allow: [ReadSubject] }],
  })
  const Ingress = defineService('plugin view', { read: callback() })
  const Agent = defineComponent({ name: 'agent', exports: [Tools] }, (ctx) => ctx.provide(Tools))
  const Effect = defineComponent(
    { name: 'effect', requires: [ReadSubject], provides: [Tools], exports: [Ingress] },
    (ctx) => {
      ctx.provide(Tools)
      ctx.use(Tools).rule('files', { value: 'private' })
      ctx.use(ReadSubject).rule('files', { value: 'deny' })
      ctx.provide(Ingress)
      ctx.use(Ingress).read((_, scope) => scope.use(ReadSubject).rule('files'))
    },
  )
  const Plugin = defineComponent(
    { name: 'plugin', reactions: [{ component: Effect, subject: ReadSubject }] },
    () => {},
  )
  const runtime = createLifecycleRuntime({
    traceLifecycle: true,
    roots: [
      { component: Plugin, realm: pluginRealm },
      { component: Agent, realm: providerRealm },
      { component: Agent, realm: otherRealm },
    ],
  })
  const plugin = runtime.install(Plugin, undefined, { realm: pluginRealm })
  const agent = runtime.install(Agent, undefined, { realm: providerRealm })
  const other = runtime.install(Agent, undefined, { realm: otherRealm })
  try {
    assert.throws(() => runtime.react(plugin, Effect, other, undefined), /exact declared reaction lane/)
    runtime.react(plugin, Effect, agent, undefined)
    assert.deepEqual(await runtime.bind(Tools, { realm: providerRealm }).rule('files'), {
      kind: 'value',
      value: 'deny',
    })
    assert.deepEqual(await runtime.bind(Tools, { realm: otherRealm }).rule('files'), { kind: 'absent' })
    assert.deepEqual(await runtime.bind(Ingress, { realm: pluginRealm }).read(null), {
      kind: 'value',
      value: { kind: 'value', value: 'deny' },
    })
  } finally {
    await runtime.dispose(plugin)
    await runtime.dispose(agent)
    await runtime.dispose(other)
  }

  const trace = runtime.takeLifecycleTrace()
  const expected = runtime.lifecycleTraceIdentity({
    kind: 'lane',
    realm: providerRealm,
    service: Tools,
  })
  const attempts = trace.filter(({ kind }) => kind === 'attach-reaction')
  assert.equal(attempts.length, 1)
  assert.equal(attempts[0].service, expected)
  return trace
}

function replayLines(replay, commands) {
  const rows = replay(commands.join('\n') + '\n')
    .trimEnd()
    .split('\n')
    .map(JSON.parse)
  assert.equal(rows.length, commands.length)
  return rows.map(({ accepted }) => accepted)
}

function verifyTrace(replay, trace, wire, refusedAt) {
  const commands = [...trace.map(wire), 'joint-complete']
  const accepted = replayLines(replay, commands)
  for (const [index, command] of commands.entries()) {
    assert.equal(accepted[index], index !== refusedAt, `Reaction receipt ${index + 1}: ${command}`)
  }
  return trace.length
}

export function verifyReactionTrace(replay, trace, refusedAt = -1) {
  return verifyTrace(replay, trace, wireDirectLifecycle, refusedAt)
}

export function verifyReactionChronology(replay, trace, refusedAt = -1) {
  return verifyTrace(replay, trace, wireChronological, refusedAt)
}

export function verifyReactionReceiptPair(
  replay,
  chronologicalReplay,
  { trace, chronology, probes, chronologicalProbes = [] },
) {
  const direct = verifyReactionTrace(replay, trace)
  const chronological = verifyReactionChronology(chronologicalReplay, chronology)
  const lifecyclePositions = chronology
    .map(({ kind }, index) => (kind === 'lifecycle' ? index : -1))
    .filter((index) => index >= 0)
  for (const { index, event } of probes) {
    const position = lifecyclePositions[index]
    assert.ok(position !== undefined)
    verifyReactionTrace(replay, trace.toSpliced(index, 0, event), index)
    verifyReactionChronology(
      chronologicalReplay,
      chronology.toSpliced(position, 0, { kind: 'lifecycle', event }),
      position,
    )
  }
  for (const { index, event } of chronologicalProbes) {
    verifyReactionChronology(chronologicalReplay, chronology.toSpliced(index, 0, event), index)
  }
  return { direct, chronological }
}

export function verifyReactionReplay(replay, { trace, ownerRow, subjectRow, alternateRow }) {
  verifyReactionTrace(replay, trace)
  const tape = trace.map(wireDirectLifecycle)
  const attachmentAt = trace.findIndex(({ kind }) => kind === 'attach-reaction')
  const receipt = trace[attachmentAt]
  const beginAt = trace.findIndex(
    ({ kind, instance }) => kind === 'begin' && instance === receipt.instance,
  )
  assert.ok(attachmentAt >= 0 && beginAt > attachmentAt)
  const begin = trace[beginAt]
  assert.deepEqual(begin.view, [[receipt.service, subjectRow.generation]])
  const changed = (index, commands, expected) => {
    const result = replayLines(replay, [...tape.slice(0, index), ...commands])
    assert.ok(result.slice(0, index).every(Boolean))
    assert.deepEqual(result.slice(index), expected, commands.join('\n'))
  }
  const attach = (updates) => wireDirectLifecycle({ ...receipt, ...updates })
  changed(attachmentAt, [attach({ edge: receipt.edge + 1 }), tape[attachmentAt]], [false, true])
  changed(attachmentAt, [attach({ owner: alternateRow.generation }), tape[attachmentAt]], [false, true])
  changed(attachmentAt, [attach({ service: receipt.service + 1 }), tape[attachmentAt]], [false, true])
  changed(
    attachmentAt,
    [attach({ subject: alternateRow.generation }), ...tape.slice(attachmentAt + 1, beginAt + 1)],
    [...Array(beginAt - attachmentAt).fill(true), false],
  )
  const wider = wireDirectLifecycle({ ...begin, view: [[receipt.service, alternateRow.generation]] })
  changed(beginAt, [wider, tape[beginAt]], [false, true])

  const spawned = trace.find(
    ({ kind, generation }) => kind === 'spawn' && generation === begin.generation,
  )
  assert.ok(spawned)
  const nestedBegin = trace.findIndex(
    ({ kind, instance }) => kind === 'begin' && instance === spawned.instance,
  )
  const nestedDeclaration = trace.findIndex(
    ({ kind, component }) => kind === 'declare' && component === spawned.component,
  )
  assert.ok(nestedDeclaration >= 0 && nestedBegin > beginAt)
  const declarationAt = trace.findIndex(
    ({ kind, component }) => kind === 'declare' && component === receipt.component,
  )
  assert.ok(declarationAt >= 0 && declarationAt < attachmentAt)
  const withConflictingProvision = (index) =>
    wireDirectLifecycle({
      ...trace[index],
      provisions: [...trace[index].provisions, [receipt.service, undefined]],
    })
  changed(
    declarationAt,
    [withConflictingProvision(declarationAt), ...tape.slice(declarationAt + 1, attachmentAt + 1)],
    [...Array(attachmentAt - declarationAt).fill(true), false],
  )
  changed(
    nestedDeclaration,
    [
      withConflictingProvision(nestedDeclaration),
      ...tape.slice(nestedDeclaration + 1, nestedBegin + 1),
    ],
    [...Array(nestedBegin - nestedDeclaration).fill(true), false],
  )
  const widerDeclaration = wireDirectLifecycle({
    ...trace[nestedDeclaration],
    projectionGrants: undefined,
  })
  changed(
    nestedDeclaration,
    [widerDeclaration, ...tape.slice(nestedDeclaration + 1, nestedBegin + 1)],
    [...Array(nestedBegin - nestedDeclaration).fill(true), false],
  )

  const subjectCloseAt = trace.findIndex(
    ({ kind, generation }) => kind === 'close' && generation === subjectRow.generation,
  )
  const ownerCloseAt = trace.findIndex(
    ({ kind, generation }) => kind === 'close' && generation === ownerRow.generation,
  )
  assert.ok(subjectCloseAt >= 0 && ownerCloseAt > subjectCloseAt)
  const subjectClose = trace[subjectCloseAt]
  const omitted = wireDirectLifecycle({
    ...subjectClose,
    generations: subjectClose.generations.filter((id) => id !== begin.generation),
  })
  changed(subjectCloseAt, [omitted, tape[subjectCloseAt]], [false, true])
  changed(ownerCloseAt + 1, [`clean ${receipt.owner}`, `clean ${receipt.subject}`], [false, false])

  // Close immediately after attachment without starting its activation. Both
  // endpoints still owe the waiting instance a physical removal boundary.
  changed(
    attachmentAt + 1,
    [
      `request ${subjectRow.instance} dispose`,
      `close ${receipt.subject} ${receipt.subject}`,
      `clean ${receipt.subject}`,
      `remove ${receipt.instance}`,
      `clean ${receipt.subject}`,
    ],
    [true, true, false, true, true],
  )
  return { receipts: trace.length, refusals: 12 }
}
