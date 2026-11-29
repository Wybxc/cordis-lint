import assert from 'node:assert/strict'
import { fileURLToPath } from 'node:url'
import { createLifecycleRuntime } from 'cordis-safe'

export const lexicalGuardedFile = fileURLToPath(
  new URL('fixtures/lexical-guarded-program.ts', import.meta.url),
)
export const lexicalGuardedProject = fileURLToPath(
  new URL('fixtures/tsconfig.lexical-guarded.json', import.meta.url),
)

const value = (value) => ({ kind: 'value', value })
const absent = { kind: 'absent' }

function one(rows, predicate, description) {
  const matches = rows.filter(predicate)
  assert.equal(matches.length, 1, description)
  return matches[0]
}

function owned(trace, generation) {
  return one(
    trace,
    (event) => event.kind === 'own' && event.generation === generation,
    'one generation-owned registration',
  )
}

function installed(trace, instance, isRoot = true) {
  const { instance: id } = instance
  const root = isRoot
    ? one(trace, (event) => event.kind === 'root' && event.instance === id)
    : undefined
  const begin = one(trace, (event) => event.kind === 'begin' && event.instance === id)
  if (instance.generation !== undefined) assert.equal(begin.generation, instance.generation)
  return { ...(root && { root }), begin }
}

function inOrder(trace, events) {
  let cursor = -1
  for (const event of events) {
    const next = trace.indexOf(event)
    assert.ok(next > cursor, 'Unexpected chronology at ' + event.kind)
    cursor = next
  }
}

function entered(trace, registration) {
  const selection = one(
    trace,
    (event) => event.kind === 'select' && event.registrations.includes(registration.token),
    'selected exact registration token',
  )
  assert.equal(selection.position, registration.position)
  const invocation = one(
    trace,
    (event) =>
      event.kind === 'call' &&
      event.request === selection.request &&
      event.registration === registration.token,
    'admitted exact registration token',
  )
  assert.equal(invocation.owner, registration.generation)
  assert.equal(invocation.registry, registration.binding[1])
  inOrder(trace, [registration, selection, invocation])
  return invocation
}

function runtime(roots) {
  return createLifecycleRuntime({ roots, traceLifecycle: true })
}

async function guardedActivation({ Router, Desktop, WidgetBranch, AbortedWidget }) {
  const engine = runtime([Router, WidgetBranch, AbortedWidget])
  const router = engine.install(Router, undefined)
  const widget = engine.install(WidgetBranch, undefined)
  const aborted = engine.install(AbortedWidget, undefined)
  const routes = engine.bind(Desktop)
  let instances, observed
  try {
    await engine.settle()
    observed = {
      status: await routes.page('/status', 'SFO'),
      widget: await routes.page('/widget', 'SFO'),
    }
    assert.deepEqual(observed, {
      status: value('widget ready:SFO'),
      widget: value('cached weather:SFO'),
    })
    for (const key of ['/unselected', '/tentative', '/wrong-frame']) {
      observed[key] = await routes.page(key, 'SFO')
      assert.deepEqual(observed[key], absent)
    }
    instances = engine.inspect().instances
  } finally {
    for (const handle of [aborted, widget, router]) await engine.dispose(handle)
  }
  assert.deepEqual(engine.inspect(), { instances: [], cleanupFailures: [] })
  const trace = engine.takeLifecycleTrace()
  const { generation: provider } = one(instances, ({ component }) => component === 'desktop router')
  const activeWidget = one(instances, ({ component }) => component === 'weather widget')
  const activeWorker = one(instances, ({ component }) => component === 'weather widget worker')
  const failed = one(instances, ({ component }) => component === 'aborted widget')
  assert.equal(activeWidget.phase, 'active')
  assert.equal(activeWorker.phase, 'active')
  assert.equal(activeWorker.parent, activeWidget.instance)
  assert.equal(failed.phase, 'failed')
  assert.ok(failed.failure instanceof ReferenceError)
  assert.match(failed.failure.message, /ready.*before initialization/)
  const branch = installed(trace, activeWidget)
  const generation = branch.begin.generation
  const local = one(trace, (event) => event.kind === 'provide' && event.generation === generation)
  const spawn = one(trace, (event) => event.kind === 'spawn' && event.generation === generation)
  const registration = owned(trace, generation)
  const publish = one(trace, (event) => event.kind === 'publish' && event.generation === generation)
  const child = installed(trace, activeWorker, false)
  assert.equal(spawn.instance, child.begin.instance)
  assert.deepEqual(branch.begin.view, [[registration.binding[0], provider]])
  assert.deepEqual(child.begin.view, [...branch.begin.view, [local.service, generation]])
  inOrder(trace, [branch.begin, local, spawn, registration, publish, child.begin])
  const workerRegistration = owned(trace, child.begin.generation)
  const failedRoot = installed(trace, failed)
  const tentative = owned(trace, failedRoot.begin.generation)
  const fault = one(
    trace,
    (event) => event.kind === 'fault' && event.generation === tentative.generation,
  )
  const undo = one(
    trace,
    (event) =>
      event.kind === 'undo' &&
      event.generation === tentative.generation &&
      event.token === tentative.token,
  )
  assert.ok(
    !trace.some((event) => event.generation === tentative.generation && event.kind === 'publish'),
  )
  assert.ok(!trace.some((event) => event.kind === 'call' && event.registration === tentative.token))
  inOrder(trace, [failedRoot.begin, tentative, fault, undo])
  return {
    trace,
    observed,
    branch: {
      ...branch,
      provision: local,
      spawn,
      registration,
      publish,
      invocation: entered(trace, registration),
    },
    child: {
      ...child,
      registration: workerRegistration,
      invocation: entered(trace, workerRegistration),
    },
    aborted: { ...failedRoot, registration: tentative, fault, undo, error: failed.failure.message },
  }
}

async function guardedRequest({ Router, Desktop, Terminal }, component, name, repeat) {
  const engine = runtime([Router, Terminal, component])
  const terminal = []
  const router = engine.install(Router, undefined)
  const tail = engine.install(Terminal, terminal)
  const owner = engine.install(component, undefined)
  let state
  try {
    await engine.settle()
    state = one(engine.inspect().instances, ({ component }) => component === name)
    assert.equal(state.phase, 'active')
    const result = engine.bind(Desktop).request('SFO')
    if (repeat) await assert.rejects(result, /already been used/)
    else assert.deepEqual(await result, value('offline widget'))
  } finally {
    for (const handle of [owner, tail, router]) await engine.dispose(handle)
  }
  assert.deepEqual(engine.inspect(), { instances: [], cleanupFailures: [] })
  assert.deepEqual(terminal, repeat ? ['SFO'] : [])
  const trace = engine.takeLifecycleTrace()
  const subject = installed(trace, state)
  const registration = owned(trace, subject.begin.generation)
  const invocation = entered(trace, registration)
  const frame = (event) =>
    event.request === invocation.request && event.index === 0 && event.call === invocation.call
  const entry = one(trace, (event) => event.kind === 'ordered-enter' && frame(event))
  const ack = one(trace, (event) => event.kind === 'ack' && event.call === invocation.call)
  const attempts = trace.filter(
    (event) => event.kind === 'ordered-next' || event.kind === 'ordered-next-refused',
  )
  if (repeat) {
    assert.equal(attempts.length, 2)
    const [accepted, refused] = attempts
    assert.equal(accepted.kind, 'ordered-next')
    assert.ok(frame(accepted))
    assert.deepEqual(refused, { ...accepted, kind: 'ordered-next-refused' })
    inOrder(trace, [entry, accepted, refused, ack])
  } else {
    assert.deepEqual(attempts, [])
    assert.ok(
      trace.some(
        (event) =>
          event.kind === 'ordered-discard' && event.request === invocation.request && event.index === 1,
      ),
    )
    inOrder(trace, [entry, ack])
  }
  return { trace, ...subject, registration, invocation, attempts, ack }
}

export async function runLexicalGuardedEvidence() {
  const program = await import('./fixtures/lexical-guarded-program.ts')
  return {
    file: lexicalGuardedFile,
    project: lexicalGuardedProject,
    activation: await guardedActivation(program),
    cached: await guardedRequest(program, program.CachedRequest, 'cached request', false),
    duplicate: await guardedRequest(program, program.DuplicateRequest, 'duplicate request', true),
  }
}
