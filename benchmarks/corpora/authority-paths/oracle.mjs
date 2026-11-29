import assert from 'node:assert/strict'
import { createHash } from 'node:crypto'
import { readFileSync } from 'node:fs'
import { mkdtemp, rm, writeFile } from 'node:fs/promises'
import { tmpdir } from 'node:os'
import { join } from 'node:path'
import { setImmediate as turn } from 'node:timers/promises'
import { createLifecycleRuntime } from 'cordis-safe'
import { configured } from './api.ts'
import { Carrier, Host, Warehouse, value } from './domain.ts'
import { subjects } from './programs.ts'

const digest = (bytes) => createHash('sha256').update(bytes).digest('hex')
const names = ['api.ts', 'bridge.ts', 'domain.ts', 'manifest.json', 'programs.ts', 'tsconfig.json']
const sources = Object.fromEntries(
  names.map((name) => [name, readFileSync(new URL(name, import.meta.url))]),
)
const { cases } = JSON.parse(sources['manifest.json'])
const text = sources['programs.ts'].toString()
const artifacts = Object.fromEntries(names.map((name) => [name, digest(sources[name])]))
assert.deepEqual(
  cases.map(({ component }) => component),
  Object.keys(subjects),
)

function only(events, criterion, label) {
  const matches = events.filter(criterion)
  assert.equal(matches.length, 1, label)
  return matches[0]
}
function order(events, ...steps) {
  const indices = steps.map((e) => events.indexOf(e))
  assert.ok(
    indices.every((index, i) => index >= 0 && (!i || index > indices[i - 1])),
    indices.join(','),
  )
}
function line(anchor) {
  const start = text.indexOf(anchor)
  assert.ok(start >= 0 && start === text.lastIndexOf(anchor), anchor)
  return text.slice(0, start).split('\n').length
}
function selected(trace, routeMode) {
  const route = only(trace, (e) => e.kind === 'route' && e.mode === routeMode, 'actual request')
  const result = only(
    trace,
    (e) => e.kind === 'select' && e.request === route.request,
    'actual selection',
  )
  const owned = only(
    trace,
    (e) => e.kind === 'own' && e.token === result.registrations[0],
    'selected owner',
  )
  const call = only(
    trace,
    (e) => e.kind === 'call' && e.request === route.request && e.registration === owned.token,
    'selected call',
  )
  assert.equal(call.owner, owned.generation)
  assert.equal(call.registry, route.generation)
  assert.ok(call.pins.includes(call.owner))
  assert.ok(call.pins.includes(call.registry))
  const ack = only(trace, (e) => e.kind === 'ack' && e.call === call.call, 'selected acknowledgment')
  order(trace, owned, route, result, call, ack)
  return { route, result, owned, call, ack }
}
function watch(promise) {
  let timeout
  const failure = new Promise((_, reject) => {
    timeout = setTimeout(() => reject(new Error('Fixture deadline expired')), 5000)
  })
  return Promise.race([promise, failure]).finally(() => clearTimeout(timeout))
}

async function continued(subject, expected) {
  const shipped = []
  const runtime = createLifecycleRuntime({ roots: [Host, Carrier, subject], traceLifecycle: true })
  const handles = [
    runtime.install(Host, undefined),
    runtime.install(Carrier, shipped),
    runtime.install(subject, undefined),
  ]
  let response
  let failure
  try {
    await runtime.settle()
    response = await runtime.bind(Warehouse).forward(Object.freeze({ receipt: 'P-117' }))
  } catch (error) {
    failure = error
  } finally {
    for (const handle of handles.reverse()) await runtime.dispose(handle)
  }
  const trace = runtime.takeLifecycleTrace()
  const { route, result, owned, call, ack } = selected(trace, 'ordered')
  assert.equal(owned.orderKey, 'screen')
  assert.equal(result.registrations.length, 2)
  assert.deepEqual(shipped, ['P-117'])
  const middleware = only(
    trace,
    (e) => e.kind === 'ordered-enter' && e.call === call.call,
    'selected middleware entry',
  )
  const carrier = only(
    trace,
    (e) => e.kind === 'ordered-enter' && e.request === route.request && e.index === 1,
    'entered terminal',
  )
  const terminalAck = only(
    trace,
    (e) => e.kind === 'ack' && e.call === carrier.call,
    'terminal acknowledgment',
  )
  const attempts = trace.filter((e) => e.kind === 'ordered-next' || e.kind === 'ordered-next-refused')
  const [advance, repeat] = attempts
  assert.equal(advance.kind, 'ordered-next')
  assert.equal(advance.request, route.request)
  assert.equal(advance.index, 0)
  assert.equal(advance.call, call.call)
  order(trace, middleware, advance, carrier, terminalAck, ack)
  if (expected === 'repeat') {
    assert.equal(attempts.length, 2)
    assert.deepEqual(repeat, { ...advance, kind: 'ordered-next-refused' })
    order(trace, advance, repeat, ack)
    assert.equal(response, undefined)
    assert.ok(failure instanceof TypeError)
    assert.match(failure.message, /already been used/)
  } else {
    assert.equal(attempts.length, 1)
    assert.equal(failure, undefined)
    assert.deepEqual(response, value('dispatched:P-117'))
  }
  return {
    expected,
    attempts,
    owner: owned.generation,
    token: owned.token,
    ack,
    shipped,
    response,
    failure: failure?.name,
  }
}

async function exported(subject, profile) {
  const directory = await mkdtemp(join(tmpdir(), 'cordis-authority-paths-'))
  const state = {
    path: join(directory, 'archive.txt'),
    entered: Promise.withResolvers(),
    resume: Promise.withResolvers(),
    actions: [],
  }
  await writeFile(state.path, 'warehouse report')
  const runtime = createLifecycleRuntime({ roots: [Host, subject], traceLifecycle: true })
  const router = runtime.install(Host, undefined)
  const handler = runtime.install(subject, undefined)
  const seen = []
  let pending
  let response
  let outsideCompletion
  let physicallyOpenAfterAck = false
  try {
    await runtime.settle()
    let returned = false
    pending = runtime
      .bind(Warehouse)
      .export(state)
      .then((result) => {
        returned = true
        return result
      })
    await watch(state.entered.promise)
    if (profile === 'raw-detached') {
      response = await watch(pending)
      const already = runtime.takeLifecycleTrace()
      assert.ok(already.some(({ kind }) => kind === 'ack'))
      seen.push(...already)
      await runtime.dispose(handler)
      const retired = runtime.takeLifecycleTrace()
      assert.equal(runtime.inspect().instances.length, 1)
      assert.ok(retired.some(({ kind }) => kind === 'finish'))
      seen.push(...retired)
      assert.deepEqual(state.actions, ['open:raw'])
      physicallyOpenAfterAck = state.handle.fd >= 0
      assert.equal(physicallyOpenAfterAck, true)
      state.resume.resolve()
      outsideCompletion = await watch(state.detached)
      assert.equal(outsideCompletion, 'warehouse report')
    } else {
      if (profile === 'raw-joined' || profile === 'owned-detached') {
        await turn()
        assert.equal(returned, false)
        const held = runtime.takeLifecycleTrace()
        assert.ok(!held.some(({ kind }) => kind === 'ack'))
        assert.ok(state.handle.fd >= 0)
        seen.push(...held)
      }
      state.resume.resolve()
      response = await watch(pending)
    }
  } finally {
    state.resume.resolve()
    await Promise.allSettled([pending, state.detached])
    try {
      await runtime.dispose(handler)
      await runtime.dispose(router)
    } finally {
      await rm(directory, { recursive: true, force: true })
    }
  }
  assert.equal(state.handle.fd, -1)
  assert.deepEqual(runtime.inspect(), { instances: [], cleanupFailures: [] })
  assert.deepEqual(
    response,
    value(['owned-detached', 'raw-detached'].includes(profile) ? 'queued' : 'warehouse report'),
  )
  const trace = [...seen, ...runtime.takeLifecycleTrace()]
  const { owned, call, ack } = selected(trace, 'selection')
  const uses = trace.filter((event) => event.kind === 'invocation' && event.call === call.call)
  const terminal = only(
    trace,
    (event) => event.kind === 'finish' && event.generation === call.owner,
    'selected owner finish',
  )
  const action = (kind, ticket) =>
    only(
      uses,
      (e) => e.action.kind === kind && (ticket === undefined || e.action.ticket === ticket),
      'managed ' + kind,
    )
  let receipts = []
  if (profile.startsWith('raw-')) {
    assert.deepEqual(state.actions, ['open:raw', 'read:raw', 'close:raw'])
    assert.ok(!uses.some(({ action }) => action.kind === 'reserve' || action.kind === 'acquired'))
    order(trace, call, action('scope-closed'), ack, terminal)
  } else {
    const reserve = action('reserve')
    const ticket = reserve.action.ticket
    const acquire = action('acquired', ticket)
    const claim = action('claim', ticket)
    const release = action('released', ticket)
    const read =
      profile === 'owned-read'
        ? [action('operation-start', ticket), action('operation-finish', ticket)]
        : []
    receipts = [reserve, acquire, ...read, claim, release, action('scope-closed')]
    order(trace, call, ...receipts, ack, terminal)
    assert.deepEqual(state.actions, [
      'open:managed',
      ...(read.length ? ['read:managed'] : []),
      'close:managed',
    ])
  }
  return {
    owner: owned.generation,
    token: owned.token,
    response,
    actions: state.actions,
    physicallyOpenAfterAck,
    outsideCompletion,
    ack,
    terminal,
    receipts,
  }
}

const results = []
const original = configured.relay
for (const row of cases) {
  const subject = subjects[row.component]
  let witnessed
  if (row.group === 'resource') {
    witnessed = await exported(subject, row.profile)
    assert.equal(witnessed.physicallyOpenAfterAck, row.truth === 'violates', row.id)
  } else if (row.profile === 'host-policy') {
    assert.equal(row.truth, 'contract-dependent')
    try {
      const once = await continued(subject, 'once')
      configured.relay = (body) => {
        void body()
        return body()
      }
      const twice = await continued(subject, 'repeat')
      witnessed = [once, twice]
    } finally {
      configured.relay = original
    }
  } else {
    assert.equal(row.profile, row.truth === 'violates' ? 'repeat' : 'once', row.id)
    witnessed = await continued(subject, row.profile)
  }
  results.push({
    id: row.id,
    truth: row.truth,
    file: row.file,
    line: line(row.anchor.text),
    enclosingLine: line(row.enclosing),
    variantOf: row.variantOf,
    witnessed,
  })
}
process.stdout.write(
  JSON.stringify({ schema: 1, node: process.version, artifacts, results }, null, 2) + '\n',
)
