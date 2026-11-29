import assert from 'node:assert/strict'
import { assertReplay, wire as wireInvocation } from './invocation.mjs'

function deliver(event) {
  const expected = new Set([
    event.owner,
    event.registry,
    ...event.providers.map(([, generation]) => generation),
    ...event.ancestors,
  ])
  assert.equal(event.registry, event.owner, 'A timer uses its owner as the invocation anchor.')
  assert.equal(event.pins.length, expected.size, 'Timer admission must retain each exact dependency.')
  assert.deepEqual(new Set(event.pins), expected, 'Timer admission must retain each exact dependency.')
  const snapshot = wireInvocation({ ...event, kind: 'admit', invocation: event.call })
  return 'deliver ' + event.timer + ' ' + snapshot.slice('admit '.length)
}

function project(trace) {
  const timers = new Map()
  const byOwner = new Map()
  const published = new Set()
  const calls = new Set()
  const claimed = new Set()
  const rows = []
  for (const [at, event] of trace.entries()) {
    const add = (command) => rows.push({ at, command })
    switch (event.kind) {
      case 'own':
        if (event.timer) {
          const { token, generation } = event
          assert.equal(event.resource, 'sync-resource')
          assert.ok(!timers.has(token))
          timers.set(token, generation)
          const owned = byOwner.get(generation) ?? []
          byOwner.set(generation, [...owned, token])
          const mode = event.timer.mode === 'timeout' ? 'once' : 'interval'
          add('timer ' + token + ' ' + generation + ' ' + mode)
        }
        break
      case 'publish':
        published.add(event.generation)
        add(wireInvocation(event))
        break
      case 'timer-call':
        assert.equal(timers.get(event.timer), event.owner)
        calls.add(event.call)
        add(deliver(event))
        break
      case 'local-scope':
        if (calls.has(event.parent)) {
          add(wireInvocation({ kind: 'operation-start', invocation: event.parent, ticket: event.work }))
        }
        break
      case 'invocation':
        if (calls.has(event.call) && event.action.kind !== 'scope-closed') {
          add(wireInvocation({ ...event.action, invocation: event.call }))
        }
        break
      case 'ack':
        if (calls.has(event.call)) add(wireInvocation({ kind: 'ack', invocation: event.call }))
        break
      case 'close':
        for (const generation of event.generations) {
          if (published.has(generation)) add(wireInvocation({ kind: 'close', generation }))
          for (const timer of byOwner.get(generation) ?? []) add('cancel ' + timer)
        }
        break
      case 'claim':
        if (timers.has(event.token)) {
          assert.equal(timers.get(event.token), event.generation)
          assert.ok(!claimed.has(event.token))
          claimed.add(event.token)
        }
        break
      case 'undo':
        if (timers.has(event.token)) {
          assert.equal(timers.get(event.token), event.generation)
          assert.ok(claimed.delete(event.token), 'The timer release must have an actual cleanup claim.')
          add('release ' + event.token + ' 0')
        }
        break
      case 'finish':
        if (published.has(event.generation)) {
          add(wireInvocation({ kind: 'dispose', generation: event.generation, baseReady: true }))
        }
        break
    }
  }
  assert.equal(claimed.size, 0)
  assert.equal(rows.filter(({ command }) => command.startsWith('release ')).length, timers.size)
  return rows
}

/** Retains timer admission, local ownership, acknowledgement, and actual owner cleanup. */
export function verifyManagedTimerReplay(replay, { trace, probes, checkpoints }) {
  const rows = project(trace)
  assert.ok(rows.some(({ command }) => command.startsWith('deliver ')))
  const commands = rows.map(({ command }) => [command, true])
  assertReplay(replay, commands, 'Managed timer')
  let refused = 0
  function rejectAt(index, command) {
    assertReplay(replay, commands.toSpliced(index, 0, [command, false]), 'Managed timer mutation')
    refused++
  }
  function boundary(rawIndex) {
    const index = rows.findIndex(({ at }) => at >= rawIndex)
    return index === -1 ? rows.length : index
  }
  for (const { index, event } of probes) {
    if (event.kind === 'timer-call') {
      if (
        !event.pins.includes(event.owner) ||
        event.providers.some(([, g]) => !event.pins.includes(g))
      ) {
        assert.throws(() => deliver(event), /exact dependency/)
        refused++
      } else {
        rejectAt(boundary(index), deliver(event))
      }
    } else {
      assert.ok(event.kind === 'clean' || event.kind === 'finish')
      rejectAt(boundary(index), wireInvocation({ ...event, kind: 'dispose', baseReady: true }))
    }
  }
  if (checkpoints) {
    const active = trace[checkpoints.timerCall]
    assert.equal(active.kind, 'timer-call')
    rejectAt(boundary(checkpoints.close + 1), 'release ' + active.timer + ' 0')
  }
  const released = rows.findIndex(({ command }) => command.startsWith('release '))
  assert.ok(released >= 0)
  rejectAt(released + 1, rows[released].command)
  return { receipts: rows.length, refused }
}
