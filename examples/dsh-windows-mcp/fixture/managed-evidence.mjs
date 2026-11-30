import assert from 'node:assert/strict'
import { setImmediate, setTimeout } from 'node:timers/promises'
import { fileURLToPath } from 'node:url'
import { openManagedUpdater } from './managed-updater.ts'

const workerPath = fileURLToPath(new URL('./worker.mjs', import.meta.url))
const version = '0.8.8'
const cancelled = new Error('The operator cancelled the install.')

function alive(pid) {
  try {
    process.kill(pid, 0)
    return true
  } catch (error) {
    if (error?.code === 'ESRCH') return false
    throw error
  }
}

function bounded(promise, stage) {
  return Promise.race([
    promise,
    setTimeout(5000, undefined, { ref: false }).then(() => {
      throw new Error('Timed out waiting for ' + stage + '.')
    }),
  ])
}

function indexOf(trace, matches) {
  const index = trace.findIndex(matches)
  assert.ok(index >= 0, 'The execution must include the expected lifecycle receipt.')
  return index
}

async function run(role) {
  const controller = new AbortController()
  const probing = Promise.withResolvers()
  const allowProbe = Promise.withResolvers()
  const starting = Promise.withResolvers()
  const starts = []
  const publications = []
  const first = { id: 'first', ...(role === 'fallback' && { answer: 'finish' }) }
  const second = { id: 'second', answer: 'succeed' }
  const managed = await openManagedUpdater({
    workerPath,
    async probe() {
      probing.resolve()
      if (role === 'probe') await allowProbe.promise
      return [first, second]
    },
    started(mirror, pid) {
      assert.ok(alive(pid))
      for (const previous of starts)
        assert.equal(alive(previous.pid), false, 'The prior attempt must release before fallback.')
      starts.push({ mirror, pid })
      starting.resolve(pid)
    },
    publish(value, mirror) {
      assert.ok(
        starts.every(({ pid }) => !alive(pid)),
        'Publication must follow process release.',
      )
      publications.push({ version: value, mirror })
    },
  })
  let request
  const trace = []
  try {
    request = managed.install(version, controller.signal)
    if (role === 'fallback') {
      const value = await bounded(request, 'successful fallback')
      assert.deepEqual(value, { kind: 'value', value: { kind: 'installed', mirror: 'second' } })
      assert.deepEqual(
        starts.map(({ mirror }) => mirror),
        ['first', 'second'],
      )
      assert.deepEqual(publications, [{ version, mirror: 'second' }])
    } else {
      const stopped = assert.rejects(request, (error) => error === cancelled)
      void stopped.catch(() => {})
      if (role === 'probe') await bounded(probing.promise, 'the held mirror probe')
      else await bounded(starting.promise, 'the ready native child')
      controller.abort(cancelled)
      if (role === 'probe') {
        await setImmediate()
        trace.push(...managed.takeTrace())
        assert.ok(trace.some(({ kind, action }) => kind === 'invocation' && action.kind === 'signal'))
        assert.ok(!trace.some(({ kind }) => kind === 'ack'))
        assert.deepEqual(starts, [])
        allowProbe.resolve()
      }
      await bounded(stopped, 'cancelled install and its cleanup')
      assert.deepEqual(
        starts.map(({ mirror }) => mirror),
        role === 'probe' ? [] : ['first'],
      )
      assert.deepEqual(publications, [])
    }
    assert.ok(starts.every(({ pid }) => !alive(pid)))
  } finally {
    controller.abort(cancelled)
    allowProbe.resolve()
    await request?.catch(() => {})
    await managed.close()
    trace.push(...managed.takeTrace())
  }
  return {
    trace,
    note: 'DSH Windows MCP installer ' + role,
    summary: { role, mirrors: starts.map(({ mirror }) => mirror), publications: publications.length },
    probes: replayProbes(trace, role),
  }
}

function replayProbes(trace, role) {
  const root = trace.find(({ kind }) => kind === 'call')
  assert.ok(root)
  const reserved = trace.filter(
    ({ kind, action }) => kind === 'invocation' && action.kind === 'reserve',
  )
  const local =
    (call, action) =>
    ({ kind, call: target, action: actual }) =>
      kind === 'invocation' && target === call && actual.kind === action
  const probes = []
  if (role === 'probe') {
    assert.equal(
      reserved.length,
      0,
      'A probe that completes after cancellation cannot launch an attempt.',
    )
    const stopped = indexOf(trace, local(root.call, 'signal'))
    const { resources } = trace.find(({ kind, resources }) => kind === 'declare' && resources?.length)
    probes.push({
      index: stopped + 1,
      event: {
        kind: 'invocation',
        call: root.call,
        action: { kind: 'reserve', ticket: 0, resource: resources[0] },
      },
      reason: 'reserve a declared process resource after the caller was cancelled',
    })
    return probes
  }
  assert.equal(reserved.length, role === 'active' ? 1 : 2)
  for (const { call, action } of reserved) {
    const receipts = trace.filter(
      (event) =>
        event.kind === 'invocation' &&
        event.call === call &&
        ['reserve', 'acquired', 'claim', 'released', 'leaked', 'refused'].includes(event.action.kind),
    )
    assert.deepEqual(
      receipts.map(({ action: { kind, ticket } }) => [kind, ticket]),
      ['reserve', 'acquired', 'claim', 'released'].map((kind) => [kind, action.ticket]),
    )
  }
  const [{ call, action }] = reserved
  const release = indexOf(trace, local(call, 'released'))
  const claim = indexOf(trace, local(call, 'claim'))
  const ack = indexOf(trace, (event) => event.kind === 'ack' && event.call === call)
  assert.ok(claim < release && release < ack)
  if (role === 'active') {
    const signal = indexOf(trace, local(call, 'signal'))
    assert.ok(signal < claim)
    probes.push(
      {
        index: signal + 1,
        event: { kind: 'invocation', call, action: { ...action, ticket: action.ticket + 1 } },
        reason: 'reserve a fresh process ticket after cancelling the attempt',
      },
      {
        index: signal + 1,
        event: {
          kind: 'invocation',
          call,
          action: { kind: 'acquired', ticket: action.ticket + 1 },
        },
        reason: 'fulfil an unreserved process ticket after cancelling the attempt',
      },
      {
        index: claim + 1,
        event: { kind: 'ack', call },
        reason: 'acknowledge a cancelled attempt with a pending process release',
      },
    )
  } else {
    assert.ok(ack < trace.indexOf(reserved[1]), 'The next mirror follows physical attempt cleanup.')
  }
  return probes
}

export async function runManagedUpdaterEvidence() {
  const scenarios = []
  for (const role of ['probe', 'active', 'fallback']) scenarios.push(await run(role))
  return scenarios
}
