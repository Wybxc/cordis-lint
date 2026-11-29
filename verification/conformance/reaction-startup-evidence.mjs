import assert from 'node:assert/strict'
import { DatabaseSync } from 'node:sqlite'
import { setImmediate as nextTurn } from 'node:timers/promises'
import { verifyReactionChronology, verifyReactionTrace } from './reaction-replay-evidence.mjs'

const gate = () => Promise.withResolvers()
const absent = { kind: 'absent' }
const position = (trace, kind, fields = {}) => {
  const index = trace.findIndex(
    (row) => row.kind === kind && Object.entries(fields).every(([key, value]) => row[key] === value),
  )
  assert.ok(index >= 0, `Missing ${kind} ${JSON.stringify(fields)}`)
  return index
}

function ordered(...positions) {
  for (let index = 1; index < positions.length; index++) {
    assert.ok(positions[index - 1] < positions[index], `Out of order: ${positions.join(', ')}`)
  }
}

function openGraph(api, mode) {
  const {
    callback,
    createLifecycleRuntime,
    defineComponent,
    defineService,
    operation,
    published,
    select,
  } = api
  const Catalog = defineService('agent identity', { name: published() })
  const Subject = select(Catalog, { startup: ['name'] })
  const Index = defineService('reaction index', { read: operation() })
  const Completion = defineService('reaction artifact', { read: operation() })
  const Ingress = defineService('reaction output', { inspect: callback() })
  const trace = []
  const chronology = []
  const audit = []
  const databases = new Map()
  const acquireEntered = gate()
  const acquireFinishes = gate()
  const releaseEntered = gate()
  const releaseFinishes = gate()
  const fault = new Error('verify artifact projection after its SQLite lease opens')
  let attempts = 0
  let resumedBuilds = 0
  let withdrawalObserved = false

  function open(tag, contents, handle) {
    const db = new DatabaseSync(':memory:')
    db.exec('CREATE TABLE content (name TEXT NOT NULL)')
    db.prepare('INSERT INTO content VALUES (?)').run(contents)
    databases.set(tag, db)
    audit.push(['open', tag])
    return { db, handle }
  }

  function read(tag) {
    return databases.get(tag).prepare('SELECT name FROM content').get().name
  }

  function close(tag, lease) {
    lease.db.close()
    audit.push(['close', tag])
  }

  function endpoint(tag) {
    return { acquire: () => open(tag, tag), release: (lease) => close(tag, lease) }
  }

  const Agent = defineComponent({ name: 'agent', exports: [Catalog] }, (ctx, label) => {
    ctx.acquire(endpoint(label))
    ctx.provide(Catalog, { name: label })
  })
  const Effect = defineComponent(
    { name: 'indexed attachment', requires: [Subject], exports: [Index, Completion, Ingress] },
    (ctx) => {
      const attempt = ++attempts
      const indexTag = `index-${attempt}`
      const artifactTag = `artifact-${attempt}`
      ctx.provide(Ingress)
      ctx.use(Ingress).inspect((_, scope) => ({
        index: scope.use(Index).read(),
        artifact: scope.use(Completion).read(),
      }))
      ctx.start(async (startup) => {
        const selected = startup.read(Subject).name
        assert.equal(selected, 'chosen agent')
        startup.signal.addEventListener(
          'abort',
          () => {
            withdrawalObserved = true
          },
          { once: true },
        )
        const lease = await startup.acquire({
          async acquire(signal) {
            acquireEntered.resolve(signal)
            if (mode === 'late') {
              await acquireFinishes.promise
              assert.equal(signal.aborted, true)
            }
            assert.equal(read('chosen agent'), selected)
            assert.equal(read('plugin'), 'plugin')
            return open(indexTag, selected, attempt)
          },
          async release(lease) {
            if (mode === 'late') {
              releaseEntered.resolve(lease)
              await releaseFinishes.promise
              assert.equal(read('plugin'), 'plugin')
              assert.equal(read('chosen agent'), selected)
              assert.equal(read(indexTag), selected)
            }
            close(indexTag, lease)
          },
        })
        resumedBuilds++
        startup.provide(Index, { read: () => `${read(indexTag)}:${lease.handle}` })
      })
      ctx.provideAsync(Completion, {
        acquire() {
          return open(artifactTag, read(indexTag), attempt)
        },
        operations(lease) {
          if (mode === 'retry' && attempt === 1) throw fault
          return { read: () => `${read(artifactTag)}:${lease.handle}` }
        },
        release(lease) {
          assert.equal(read(indexTag), 'chosen agent')
          close(artifactTag, lease)
        },
      })
    },
  )
  const Plugin = defineComponent(
    { name: 'plugin', reactions: [{ component: Effect, subject: Subject }] },
    (ctx) => {
      ctx.acquire(endpoint('plugin'))
    },
  )
  const runtime = createLifecycleRuntime({ roots: [Plugin, Agent], traceRetirementScheduling: true })
  const plugin = runtime.install(Plugin, undefined)
  const subject = runtime.install(Agent, 'chosen agent')
  const alternate = runtime.install(Agent, 'same-priority other agent')
  const [pluginRow, subjectRow, alternateRow] = runtime.inspect().instances
  const output = runtime.bind(Ingress).inspect
  const effect = runtime.react(plugin, Effect, subject, undefined)
  const effectRow = () =>
    runtime.inspect().instances.find(({ component }) => component === 'indexed attachment')
  const initial = effectRow()

  function capture() {
    trace.push(...runtime.takeLifecycleTrace())
    chronology.push(...runtime.takeChronologicalTrace())
    return trace.length
  }

  async function finish() {
    acquireFinishes.resolve()
    releaseFinishes.resolve()
    await Promise.all([
      runtime.dispose(effect),
      runtime.dispose(plugin),
      runtime.dispose(subject),
      runtime.dispose(alternate),
    ])
    assert.deepEqual(runtime.inspect(), { instances: [], cleanupFailures: [] })
    for (const [tag, db] of databases) assert.throws(() => db.prepare('SELECT 1'), /not open/, tag)
    capture()
  }

  function evidence() {
    return {
      trace,
      chronology,
      audit,
      plugin: pluginRow,
      subject: subjectRow,
      alternate: alternateRow,
      effect: initial,
    }
  }

  function verifyCapture() {
    const attachAt = position(trace, 'attach-reaction', {
      instance: initial.instance,
      owner: pluginRow.generation,
      subject: subjectRow.generation,
    })
    const [attachment] = trace.slice(attachAt)
    const beginAt = position(trace, 'begin', {
      instance: initial.instance,
      generation: initial.generation,
    })
    const snapshotAt = position(trace, 'snapshot-read', {
      generation: initial.generation,
      provider: subjectRow.generation,
      job: 0,
    })
    assert.deepEqual(trace[beginAt].view, [[attachment.service, subjectRow.generation]])
    assert.equal(trace[snapshotAt].service, attachment.service)
    assert.ok(trace[snapshotAt].authority)
    ordered(attachAt, beginAt, snapshotAt)
  }

  return {
    runtime,
    plugin,
    subject,
    effect,
    output,
    fault,
    effectRow,
    initial,
    pluginRow,
    subjectRow,
    read,
    acquireEntered,
    acquireFinishes,
    releaseEntered,
    releaseFinishes,
    finish,
    capture,
    evidence,
    verifyCapture,
    attempts: () => attempts,
    resumedBuilds: () => resumedBuilds,
    withdrawalObserved: () => withdrawalObserved,
  }
}

async function runReactionStartupSuccess(api) {
  const graph = openGraph(api, 'success')
  const { runtime, initial, output } = graph
  const g = initial.generation
  try {
    assert.equal(initial.phase, 'starting')
    assert.deepEqual(await output(null), absent)
    await runtime.settle()
    assert.deepEqual(await output(null), {
      kind: 'value',
      value: { index: 'chosen agent:1', artifact: 'chosen agent:1' },
    })
  } finally {
    await graph.finish()
  }
  graph.verifyCapture()
  const result = graph.evidence()
  const { trace, audit } = result
  const at = (kind, fields = {}) => position(trace, kind, { generation: g, ...fields })
  ordered(
    at('starting'),
    at('startup-job-start', { job: 0 }),
    at('snapshot-read'),
    at('startup-lease', { job: 0, ticket: 0 }),
    at('startup', { ticket: 0, action: 'prepared' }),
    at('startup-provide', { job: 0 }),
    at('startup-job-end', { job: 0, successful: true }),
    at('startup-job-start', { job: 1 }),
    at('startup-lease', { job: 1, ticket: 1 }),
    at('startup', { ticket: 1, action: 'prepared' }),
    at('startup-job-end', { job: 1, successful: true }),
    at('startup-done'),
    at('publish'),
  )
  assert.deepEqual(
    audit.filter(([, tag]) => /index|artifact/.test(tag)),
    [
      ['open', 'index-1'],
      ['open', 'artifact-1'],
      ['close', 'artifact-1'],
      ['close', 'index-1'],
    ],
  )
  return result
}

async function runReactionStartupLateCompensation(api) {
  const graph = openGraph(api, 'late')
  const { runtime, plugin, subject, initial, output, read } = graph
  const g = initial.generation
  const settled = new Set()
  let retireSubject, retirePlugin, compensationPending
  try {
    const signal = await graph.acquireEntered.promise
    assert.equal(signal.aborted, false)
    assert.deepEqual(await output(null), absent)
    retireSubject = runtime.dispose(subject).then(() => settled.add('subject'))
    assert.equal(signal.aborted, true)
    assert.equal(graph.withdrawalObserved(), true)
    retirePlugin = runtime.dispose(plugin).then(() => settled.add('plugin'))
    assert.deepEqual(await output(null), absent)
    assert.deepEqual([...settled], [])
    assert.equal(read('chosen agent'), 'chosen agent')
    assert.equal(read('plugin'), 'plugin')

    graph.acquireFinishes.resolve()
    await graph.releaseEntered.promise
    await nextTurn()
    assert.equal(graph.resumedBuilds(), 0)
    assert.equal(read('index-1'), 'chosen agent')
    assert.equal(read('chosen agent'), 'chosen agent')
    assert.equal(read('plugin'), 'plugin')
    assert.deepEqual([...settled], [])
    const checkpoint = runtime.inspect().instances
    for (const { instance } of [initial, graph.subjectRow, graph.pluginRow]) {
      assert.equal(checkpoint.find((row) => row.instance === instance).phase, 'draining')
    }
    compensationPending = graph.capture()
    graph.releaseFinishes.resolve()
    await Promise.all([retireSubject, retirePlugin])
    assert.deepEqual(settled, new Set(['subject', 'plugin']))
  } finally {
    await graph.finish()
    await Promise.allSettled([retireSubject, retirePlugin])
  }
  graph.verifyCapture()
  const result = graph.evidence()
  const { trace, audit } = result
  const at = (kind, fields = {}) => position(trace, kind, { generation: g, ...fields })
  const subjectClose = position(trace, 'close', { generation: graph.subjectRow.generation })
  const pluginClose = position(trace, 'close', { generation: graph.pluginRow.generation })
  const remove = position(trace, 'remove', { instance: initial.instance })
  assert.deepEqual(new Set(trace[subjectClose].generations), new Set([g, graph.subjectRow.generation]))
  assert.deepEqual(trace[pluginClose].generations, [graph.pluginRow.generation])
  const claim = at('startup', { ticket: 0, action: 'claim' })
  const released = at('startup', { ticket: 0, action: 'released' })
  assert.ok(claim < compensationPending && released >= compensationPending)
  ordered(
    at('startup', { ticket: 0, action: 'start' }),
    subjectClose,
    pluginClose,
    at('startup', { ticket: 0, action: 'acquired' }),
    at('startup-job-end', { job: 0, successful: false }),
    at('startup-done'),
    at('clean'),
    claim,
    released,
    remove,
  )
  for (const endpoint of [graph.subjectRow, graph.pluginRow]) {
    ordered(remove, position(trace, 'clean', { generation: endpoint.generation }))
  }
  assert.ok(
    !trace.some(
      ({ generation, kind, job, action, ticket }) =>
        generation === g &&
        (kind === 'publish' ||
          kind === 'fault' ||
          kind === 'startup-provide' ||
          (kind === 'startup-job-start' && job === 1) ||
          (kind === 'startup' && ticket === 0 && action === 'prepared')),
    ),
  )
  assert.deepEqual(
    audit.filter(([, tag]) => /index|artifact/.test(tag)),
    [
      ['open', 'index-1'],
      ['close', 'index-1'],
    ],
  )
  for (const tag of ['chosen agent', 'plugin']) {
    assert.ok(
      audit.findIndex(([kind, label]) => kind === 'close' && label === tag) >
        audit.findIndex(([kind, label]) => kind === 'close' && label === 'index-1'),
    )
  }
  return result
}

async function runReactionStartupRetry(api) {
  const graph = openGraph(api, 'retry')
  const { runtime, initial, output } = graph
  let restarted
  try {
    await runtime.settle()
    const failed = graph.effectRow()
    assert.equal(failed.instance, initial.instance)
    assert.equal(failed.phase, 'failed')
    assert.equal(failed.failure, graph.fault)
    assert.deepEqual(await output(null), absent)
    await runtime.settle()
    assert.equal(graph.attempts(), 1)
    await runtime.restart(graph.effect)
    restarted = graph.effectRow()
    assert.equal(restarted.instance, initial.instance)
    assert.notEqual(restarted.generation, initial.generation)
    assert.equal(restarted.phase, 'active')
    assert.deepEqual(await output(null), {
      kind: 'value',
      value: { index: 'chosen agent:2', artifact: 'chosen agent:2' },
    })
  } finally {
    await graph.finish()
  }
  graph.verifyCapture()
  const result = graph.evidence()
  const { trace, audit } = result
  const at = (kind, fields = {}) => position(trace, kind, { generation: initial.generation, ...fields })
  ordered(
    at('startup', { ticket: 1, action: 'acquired' }),
    at('startup-job-end', { job: 1, successful: false }),
    at('fault'),
    at('close'),
    at('startup-done'),
    at('clean'),
    at('startup', { ticket: 1, action: 'released' }),
    at('startup', { ticket: 0, action: 'released' }),
    at('finish'),
    position(trace, 'request', { instance: initial.instance, action: 'restart' }),
    position(trace, 'begin', { instance: initial.instance, generation: restarted.generation }),
    position(trace, 'publish', { generation: restarted.generation }),
  )
  const attach = trace.filter(({ kind }) => kind === 'attach-reaction')
  assert.equal(attach.length, 1)
  const began = trace.filter(({ kind, instance }) => kind === 'begin' && instance === initial.instance)
  assert.deepEqual(
    began.map(({ view }) => view),
    Array(2).fill([[attach[0].service, graph.subjectRow.generation]]),
  )
  assert.ok(
    !trace.some(({ generation, kind }) => generation === initial.generation && kind === 'publish'),
  )
  assert.deepEqual(
    audit.filter(([, tag]) => /index|artifact/.test(tag)),
    [
      ['open', 'index-1'],
      ['open', 'artifact-1'],
      ['close', 'artifact-1'],
      ['close', 'index-1'],
      ['open', 'index-2'],
      ['open', 'artifact-2'],
      ['close', 'artifact-2'],
      ['close', 'index-2'],
    ],
  )
  return { ...result, restarted }
}

export async function verifyReactionStartupReplay(api, replay, chronologicalReplay) {
  const evidence = {
    success: await runReactionStartupSuccess(api),
    late: await runReactionStartupLateCompensation(api),
    retry: await runReactionStartupRetry(api),
  }
  const probes = []
  function add(label, scenario, at, fake) {
    const { trace } = evidence[scenario]
    const index = trace.findIndex(at)
    assert.ok(index >= 0, `Missing insertion point for ${label}`)
    const receipt = typeof fake === 'function' ? fake(trace[index], evidence[scenario]) : fake
    probes.push({ scenario, index, receipt })
  }
  const is =
    (kind, fields = {}) =>
    (e) =>
      e.kind === kind && Object.entries(fields).every(([key, value]) => e[key] === value)
  const { effect, subject, plugin, alternate } = evidence.success
  const generation = effect.generation
  const lateEnd = is('startup-job-end', { generation, job: 0, successful: false })
  const acquired = is('startup', { generation, ticket: 0, action: 'acquired' })
  const released = is('startup', { generation, ticket: 0, action: 'released' })
  add(
    'alternate-sealed-provider',
    'success',
    is('snapshot-read', { generation }),
    (read, { trace }) => {
      const seal = trace.find(
        is('snapshot-seal', { generation: alternate.generation, service: read.service }),
      )
      assert.ok(seal)
      return { ...read, provider: alternate.generation, value: seal.value }
    },
  )
  add('publish-before-legacy-job', 'success', is('startup-job-start', { generation, job: 1 }), {
    kind: 'publish',
    generation,
  })
  add(
    'omit-attachment-from-withdrawal-cut',
    'late',
    is('close', { generation: subject.generation }),
    (close) => ({
      ...close,
      generations: [subject.generation],
    }),
  )
  add('subject-clean-while-driver-pending', 'late', acquired, {
    kind: 'clean',
    generation: subject.generation,
  })
  add('plugin-clean-before-compensation-completes', 'late', released, {
    kind: 'clean',
    generation: plugin.generation,
  })
  add('stale-prepared-after-late-acquire', 'late', lateEnd, {
    kind: 'startup',
    generation,
    ticket: 0,
    action: 'prepared',
  })
  add('stale-body-claims-success', 'late', lateEnd, (event) => ({ ...event, successful: true }))
  add('late-close-is-not-current-fault', 'late', lateEnd, { kind: 'fault', generation })
  add('double-compensation-claim', 'late', released, {
    kind: 'startup',
    generation,
    ticket: 0,
    action: 'claim',
  })
  add(
    'retry-before-restart-request',
    'retry',
    is('request', { instance: effect.instance, action: 'restart' }),
    (_row, { trace, restarted }) => {
      const begin = trace.find(
        is('begin', { instance: effect.instance, generation: restarted.generation }),
      )
      assert.ok(begin)
      return begin
    },
  )
  add(
    'retry-with-same-lane-alternate',
    'retry',
    is('begin', { generation: evidence.retry.restarted.generation }),
    (begin) => ({
      ...begin,
      view: [[begin.view[0][0], alternate.generation]],
    }),
  )
  const counts = Object.values(evidence).map(({ trace }) => verifyReactionTrace(replay, trace))
  for (const { scenario, index, receipt } of probes) {
    const trace = [...evidence[scenario].trace]
    trace.splice(index, 0, receipt)
    verifyReactionTrace(replay, trace, index)
  }
  const chronologicalCounts = Object.values(evidence).map(({ chronology }) =>
    verifyReactionChronology(chronologicalReplay, chronology),
  )
  return { counts, chronologicalCounts, refusals: probes.length }
}
