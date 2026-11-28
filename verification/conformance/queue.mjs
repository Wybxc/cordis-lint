import assert from 'node:assert/strict'
import { actualState, encodePlan, expectedState } from './runtime.mjs'
import { rocqRevision } from '../extraction/build-reference.mjs'

const put = (slot, value) => ({ op: 'put', key: 'web', slot, value })
const provider = (key, version) => ({
  requires: [],
  provides: [key],
  program: [{ op: 'provide', key, initial: { version } }],
})
const plan = {
  components: {
    old: provider('web', 'old'),
    replacement: provider('web', 'new'),
    alternate: provider('web', 'alternate'),
    unrelated: provider('other', 'independent'),
    console: {
      requires: ['web'],
      provides: [],
      reactions: { subscribe: 'subscriber' },
      program: [put('before', true), { op: 'spawn', component: 'child' }, put('after', true)],
    },
    child: { requires: ['web'], provides: [], program: [put('child', true)] },
    subscriber: { requires: ['web'], provides: [], program: [put('subscribed', true)] },
  },
}

const encodeEnabled = ({ kind, fiber }) => (kind === 'admit' ? kind : `${kind} ${fiber}`)
const lines = (input) =>
  input
    .trimEnd()
    .split('\n')
    .map((line) => JSON.parse(line))
const commands = (rows) => rows.join('\n') + '\n'

function recordScenario(api, seed) {
  const { createQueuedRuntime, definePlan, TransitionRejected } = api
  const ids = encodePlan(plan, 'core')
  const runtime = createQueuedRuntime(definePlan(plan))
  const trace = []
  let nextTicket = 0
  const capture = (command, accepted, coreLabel = null) => {
    const state = actualState(runtime, ids)
    const enabled = runtime.enabled().map(encodeEnabled).sort()
    state.enabled = state.enabled.filter(([kind]) => kind !== 'admit')
    const pending = runtime
      .pending()
      .map(({ ticket, component }) => [ticket, ids.components.intern(component)])
    trace.push({ command, accepted, coreLabel, enabled, pending, state, nextTicket })
  }
  capture('new', true)

  const enqueue = (component, accepted = true) => {
    const command = `apply enqueue ${ids.components.intern(component)}`
    if (!accepted) {
      assert.throws(() => runtime.enqueue(component), TransitionRejected)
      capture(command, false)
      return
    }
    const ticket = runtime.enqueue(component)
    assert.equal(ticket, nextTicket++)
    capture(command, true)
    return ticket
  }

  function cancel(ticket, accepted = true) {
    if (accepted) runtime.cancel(ticket)
    else assert.throws(() => runtime.cancel(ticket), TransitionRejected)
    capture(`apply cancel ${ticket}`, accepted)
  }

  function coreInput(kind, fiber, args = [], oracleArgs = [], accepted = true) {
    const projected = [kind, fiber, ...oracleArgs].join(' ')
    let result
    if (accepted) result = runtime[kind](fiber, ...args)
    else assert.throws(() => runtime[kind](fiber, ...args), TransitionRejected)
    capture(`apply core ${projected}`, accepted, accepted ? projected : null)
    return result
  }

  function step(label, accepted = true) {
    const head = runtime.pending()[0]
    const next = runtime.inspect().next
    const transition = runtime.advance(label)
    assert.equal(transition !== undefined, accepted)
    if (label.kind === 'admit') {
      if (accepted) assert.deepEqual(transition.event, { kind: 'admitted', ...head, fiber: next })
      capture(
        'apply admit',
        accepted,
        accepted ? `install ${ids.components.intern(head.component)}` : null,
      )
      return transition?.event.fiber
    }
    const projected = encodeEnabled(label)
    if (transition) assert.deepEqual(transition.label, label)
    capture(`apply core ${projected}`, accepted, accepted ? projected : null)
  }

  function settle() {
    for (let index = 0; index < 1_000; index++) {
      const enabled = runtime.enabled()
      if (!enabled.length) return
      step(enabled[(seed + index * 13) % enabled.length])
    }
    assert.fail(`queue trace ${seed} did not settle within the fixture's step bound`)
  }

  enqueue('old')
  const old = step({ kind: 'admit' })
  enqueue('console')
  const console = step({ kind: 'admit' })
  settle()
  coreInput('react', console, ['subscribe'], [ids.handlerIndex('console', 'subscribe')])
  settle()
  enqueue('replacement', false)
  coreInput('dispose', old)
  const replacement = enqueue('replacement')
  enqueue('unrelated')
  enqueue('alternate', false)
  step({ kind: 'admit' }, false)
  assert.equal('install' in runtime, false)
  capture(`apply core install ${ids.components.intern('unrelated')}`, false)
  if (seed % 2 === 0) {
    cancel(replacement)
    cancel(replacement, false)
    enqueue('alternate')
  }
  settle()
  assert.deepEqual(runtime.pending(), [])
  assert.deepEqual(runtime.read('web', 'version'), {
    kind: 'value',
    value: seed % 2 === 0 ? 'alternate' : 'new',
  })
  assert.deepEqual(runtime.read('web', 'child'), { kind: 'value', value: true })
  assert.deepEqual(runtime.read('other', 'version'), { kind: 'value', value: 'independent' })
  return { ids, trace }
}

function verifyScenario(api, queueReplay, coreReplay, seed) {
  const { ids, trace } = recordScenario(api, seed)
  const queue = lines(queueReplay(commands([...ids.commands, ...trace.map((row) => row.command)])))
  assert.equal(queue.length, trace.length)
  const coreCommands = queue.flatMap(({ coreLabel }) =>
    coreLabel === null ? [] : [`apply ${coreLabel}`],
  )
  const core = lines(coreReplay(commands([...ids.commands, 'new', ...coreCommands])))
  assert.equal(core.length, coreCommands.length + 1)
  let coreIndex = 0
  for (let index = 0; index < trace.length; index++) {
    const row = trace[index]
    const found = queue[index]
    const at = `queue trace ${seed}, observation ${index} (${row.command})`
    assert.deepEqual(
      { ...found, enabled: found.enabled.sort() },
      {
        accepted: row.accepted,
        next: row.state.next,
        ticket: row.nextTicket,
        pending: row.pending,
        enabled: row.enabled,
        coreLabel: row.coreLabel,
      },
      at,
    )
    if (found.coreLabel !== null) coreIndex++
    assert.equal(core[coreIndex].accepted, true, `${at}: Rocq's projected core label was refused`)
    assert.deepEqual(
      row.state,
      expectedState(core[coreIndex], ids),
      `${at}: projected core state diverged`,
    )
  }
  return trace.length
}

export function verifyQueuedRuntime(api, coreReplay, queueReplay) {
  const count = 12
  const observations = Array.from({ length: count }, (_, seed) =>
    verifyScenario(api, queueReplay, coreReplay, seed),
  ).reduce((sum, length) => sum + length, 0)
  console.log(
    `Rocq Queue.v differential ${rocqRevision.slice(0, 8)}: ${observations} matching states across ${count} traces`,
  )
}
