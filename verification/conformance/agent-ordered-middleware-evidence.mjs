import assert from 'node:assert/strict'
import { createHash } from 'node:crypto'
import { readFileSync, realpathSync } from 'node:fs'
import { mkdir, mkdtemp, rm, writeFile } from 'node:fs/promises'
import { tmpdir } from 'node:os'
import { join } from 'node:path'
import { DatabaseSync } from 'node:sqlite'
import { setTimeout as delay } from 'node:timers/promises'
import { fileURLToPath } from 'node:url'
import { createManagedHarness } from '../../examples/agent-harness/app.ts'
import { reader } from '../../examples/agent-harness/domain.ts'

const app = new URL('../../examples/agent-harness/app.ts', import.meta.url)
const domain = new URL('../../examples/agent-harness/domain.ts', import.meta.url)
const source = 'examples/agent-harness/app.ts'
const entryKeys = ['permission', 'audit', 'invoke']
const prompt = 'read work.txt'
const body = 'Agent middleware workspace data'

function only(rows, test, description) {
  const matches = rows.filter(test)
  assert.equal(matches.length, 1, description)
  return matches[0]
}

function ordered(rows, events, description) {
  const indices = events.map((event) => rows.indexOf(event))
  assert.ok(
    indices.every((index, i) => index >= 0 && (i === 0 || index > indices[i - 1])),
    description,
  )
  return indices
}

function numbered(trace, event) {
  const at = trace.indexOf(event)
  assert.ok(at >= 0)
  return { at, ...event }
}

function ownership(trace) {
  const entries = trace.filter(({ kind, orderKey }) => kind === 'own' && orderKey !== undefined)
  assert.deepEqual(
    entries.map(({ orderKey }) => orderKey),
    ['invoke', 'audit', 'permission'],
  )
  const byToken = new Map(entries.map((event) => [event.token, event]))
  assert.equal(byToken.size, entryKeys.length)
  assert.equal(new Set(entries.map(({ generation }) => generation)).size, entryKeys.length)
  const [first] = entries
  const [service, registry] = first.binding
  assert.equal(first.resource, 'registry')
  const grant = only(
    trace,
    ({ kind, projection }) => kind === 'projection' && projection === first.authority.projection,
    'activation projection',
  )
  assert.equal(grant.service, service)
  assert.ok(grant.activate.includes(first.authority.member))
  assert.ok(!grant.invoke.includes(first.authority.member))
  for (const { binding, position, authority, resource, generation } of entries) {
    assert.deepEqual(binding, [service, registry])
    assert.equal(position, first.position)
    assert.deepEqual(authority, first.authority)
    assert.equal(resource, 'registry')
    const begin = only(
      trace,
      (event) => event.kind === 'begin' && event.generation === generation,
      'middleware owner generation',
    )
    assert.ok(begin.view.some(([lane, provider]) => lane === service && provider === registry))
  }
  return { byToken, entries, grant }
}

function invocation(trace, call, kind, ticket) {
  return only(
    trace,
    (event) =>
      event.kind === 'invocation' &&
      event.call === call &&
      event.action.kind === kind &&
      (ticket === undefined || event.action.ticket === ticket),
    kind + ' of invocation ' + call,
  )
}

function readRequest(trace, registrations, { label, start, admitted, prefix }) {
  const route = only(
    trace.slice(start, admitted),
    (event) => event.kind === 'route' && event.mode === 'ordered',
    label + ' has one ordered dispatch',
  )
  assert.equal(route.result, 'value')
  const sameRequest = (kind) => (event) => event.kind === kind && event.request === route.request
  const caller = only(
    trace,
    (event) => event.kind === 'local-scope' && event.call === route.caller,
    'ordered caller is the turn scope',
  )
  const parent = only(
    trace,
    (event) => event.kind === 'call' && event.call === caller.parent,
    'turn scope belongs to the client call',
  )
  const requestStart = invocation(trace, route.caller, 'call-start', route.work)
  assert.deepEqual(requestStart.action.provider, [route.service, route.generation])
  assert.deepEqual(requestStart.action.authority, route.authority)
  const grant = only(
    trace,
    ({ kind, projection }) => kind === 'projection' && projection === route.authority.projection,
    'invocation projection',
  )
  assert.equal(grant.service, route.service)
  assert.ok(grant.invoke.includes(route.authority.member))
  assert.ok(!grant.activate.includes(route.authority.member))
  assert.notEqual(grant.projection, registrations.grant.projection)
  assert.ok(registrations.grant.activate.includes(route.authority.member))

  const selection = only(trace, sameRequest('select'), 'selected ordered plan')
  assert.equal(selection.result, 'value')
  const chosen = selection.registrations.map((token) => registrations.byToken.get(token))
  assert.deepEqual(
    chosen.map(({ orderKey, priority }) => [orderKey, priority]),
    [
      ['permission', 100],
      ['audit', 10],
      ['invoke', 0],
    ],
  )
  for (const { binding, position } of chosen) {
    assert.deepEqual(binding, [route.service, route.generation])
    assert.equal(position, selection.position)
  }
  const reserved = trace.filter(sameRequest('call'))
  assert.deepEqual(
    reserved.map(({ registration }) => registration),
    selection.registrations,
  )
  for (const [index, { owner, registry, pins }] of reserved.entries()) {
    assert.equal(owner, chosen[index].generation)
    assert.equal(registry, route.generation)
    assert.ok(pins.includes(owner) && pins.includes(registry))
  }
  const committed = only(trace, sameRequest('route-end'), 'ordered plan reservation complete')
  assert.equal(committed.successful, true)
  ordered(
    trace,
    [parent, caller, requestStart, route, selection, ...reserved, committed],
    label + ' route origins',
  )

  const entered = trace.filter(sameRequest('ordered-enter'))
  const advances = trace.filter(sameRequest('ordered-next'))
  const discarded = trace.filter(sameRequest('ordered-discard'))
  assert.deepEqual(
    entered.map(({ index }) => index),
    prefix,
  )
  assert.deepEqual(
    advances.map(({ index }) => index),
    prefix.slice(0, -1),
  )
  assert.deepEqual(
    discarded.map(({ index }) => index),
    entryKeys.slice(prefix.length).map((_, i) => prefix.length + i),
  )
  assert.deepEqual(trace.filter(sameRequest('ordered-next-refused')), [])
  for (const { index, call } of [...entered, ...discarded, ...advances]) {
    assert.equal(call, reserved[index].call)
  }
  ordered(trace, [committed, entered[0]], label + ' first effect begins after reservation')
  const acknowledgements = reserved.map(({ call }) =>
    only(
      trace,
      (event) => event.kind === 'ack' && event.call === call,
      'acknowledgement of frame ' + call,
    ),
  )
  for (const { index, call } of entered) {
    const ending = invocation(trace, call, 'body-end')
    const closing = invocation(trace, call, 'scope-closed')
    ordered(
      trace,
      [entered[index], ending, closing, acknowledgements[index]],
      label + ' entered frame closure',
    )
  }
  for (const item of discarded) {
    // Discard closes its bookkeeping scope without entering the authored handler.
    const ending = invocation(trace, item.call, 'body-end')
    const closing = invocation(trace, item.call, 'scope-closed')
    ordered(
      trace,
      [acknowledgements[0], item, ending, closing, acknowledgements[item.index]],
      label + ' unentered suffix',
    )
  }
  const settled = advances.map((edge) => {
    // Tickets are local to calls. The parent call and ticket jointly identify this next().
    const finish = invocation(trace, edge.call, 'operation-finish', edge.work)
    const sourceAck = acknowledgements[edge.index]
    const targetAck = acknowledgements[edge.index + 1]
    ordered(
      trace,
      [entered[edge.index], edge, entered[edge.index + 1], targetAck, finish, sourceAck],
      label + ' continuation waits for its exact successor',
    )
    return finish
  })
  const allAcked = acknowledgements.toSorted((a, b) => trace.indexOf(a) - trace.indexOf(b))
  const requestFinish = invocation(trace, route.caller, 'operation-finish', route.work)
  ordered(trace, [...allAcked, requestFinish], label + ' turn waits for all reserved frames')

  return {
    label,
    route: numbered(trace, route),
    caller: numbered(trace, caller),
    callerWork: [numbered(trace, requestStart), numbered(trace, requestFinish)],
    selection: numbered(trace, selection),
    reserved: reserved.map((event) => numbered(trace, event)),
    entered: entered.map((event) => numbered(trace, event)),
    discarded: discarded.map((event) => numbered(trace, event)),
    advances: advances.map((event, i) => ({
      receipt: numbered(trace, event),
      settled: numbered(trace, settled[i]),
    })),
    acknowledgements: acknowledgements.map((event) => numbered(trace, event)),
  }
}

export async function runAgentOrderedMiddlewareEvidence() {
  const directory = await mkdtemp(join(tmpdir(), 'cordis-agent-middleware-'))
  try {
    await mkdir(join(directory, 'workspace'))
    const filesystem = realpathSync(join(directory, 'workspace'))
    const database = join(directory, 'journal.sqlite')
    await writeFile(join(filesystem, 'work.txt'), body)
    const actions = []
    const seen = []
    const harness = await createManagedHarness(
      { filesystem, database, actions, notices: seen },
      { traceLifecycle: true },
    )
    const trace = []
    const capture = () => {
      trace.push(...harness.trace())
      return trace.length
    }
    const initial = capture()
    const dispose = []
    const pending = []
    const entered = Promise.withResolvers()
    const resume = Promise.withResolvers()
    const transcript = []
    const phases = []
    async function run(label, expected, active) {
      const start = capture()
      const result = await harness.run(label, prompt)
      assert.deepEqual(result, expected)
      phases.push({ label, start, admitted: capture(), prefix: active })
      transcript.push({ session: label, prompt, tool: 'read', result })
    }
    const denied = { kind: 'denied', detail: 'tool permission' }
    const conflict = { kind: 'conflict', detail: 'tool permission' }
    const done = { kind: 'done', module: reader.module, output: body }
    let closed = false
    try {
      dispose.push(await harness.mount(reader))
      dispose.push(await harness.rule('read', { allow: true, byteLimit: 1024 }, 1))
      const clearDeny = await harness.rule('read', { allow: false, byteLimit: 1024 }, 10)
      dispose.push(clearDeny)
      await run('denied', denied, [0])
      dispose.push(await harness.rule('read', { allow: true, byteLimit: 1024 }, 10))
      await run('conflicting', conflict, [0])
      await clearDeny()
      dispose.splice(dispose.indexOf(clearDeny), 1)
      assert.deepEqual(actions, [])

      const removeTightLimit = await harness.rule('read', { allow: true, byteLimit: 4 }, 20)
      dispose.push(removeTightLimit)
      await run('bounded-denied', { kind: 'denied', detail: 'file exceeds byte policy' }, [0, 1, 2])
      await removeTightLimit()
      dispose.pop()
      const boundedActions = [
        'audit-start:bounded-denied:read',
        'open:bounded-denied:' + reader.module,
        'close:bounded-denied:' + reader.module,
        'audit-end:bounded-denied:read',
      ]
      assert.deepEqual(actions, boundedActions)

      const start = capture()
      const old = harness.run('held-allowed', prompt, { entered, resume: resume.promise })
      pending.push(old)
      const timeout = new AbortController()
      try {
        const beforeResume = await Promise.race([
          entered.promise,
          old.then(() => 'finished before the file read entered'),
          delay(10_000, undefined, { signal: timeout.signal }).then(() => {
            throw new Error('The held middleware did not enter.')
          }),
        ])
        assert.equal(beforeResume, reader.module)
      } finally {
        timeout.abort()
      }
      const admitted = capture()
      phases.push({ label: 'held-allowed', start, admitted, prefix: [0, 1, 2] })
      const before = [
        ...boundedActions,
        'audit-start:held-allowed:read',
        'open:held-allowed:' + reader.module,
      ]
      assert.deepEqual(actions, before)
      assert.deepEqual(
        trace
          .slice(start, admitted)
          .filter(({ kind }) => kind === 'ordered-enter')
          .map(({ index }) => index),
        [0, 1, 2],
      )

      dispose.push(await harness.rule('read', { allow: false, byteLimit: 1024 }, 100))
      await run('fresh-denied', denied, [0])
      const freshDone = capture()
      assert.deepEqual(actions, before)
      resume.resolve()
      assert.deepEqual(await old, done)
      transcript.push({ session: 'held-allowed', prompt, tool: 'read', result: done })
      capture()
      assert.deepEqual(actions, [
        ...before,
        'close:held-allowed:' + reader.module,
        'audit-end:held-allowed:read',
      ])
      assert.deepEqual(seen, transcript)
      for (const row of transcript) assert.deepEqual(await harness.history(row.session), [row])
      capture()

      const registrations = ownership(trace.slice(0, initial))
      const requests = phases.map((phase) => readRequest(trace, registrations, phase))
      assert.equal(
        trace.filter(({ kind, mode }) => kind === 'route' && mode === 'ordered').length,
        requests.length,
      )
      const heldRequest = requests.find(({ label }) => label === 'held-allowed')
      const freshRequest = requests.find(({ label }) => label === 'fresh-denied')
      assert.ok(heldRequest.entered.at(-1).at < freshRequest.route.at)
      assert.ok(freshRequest.acknowledgements.every(({ at }) => at < freshDone))
      assert.ok(heldRequest.acknowledgements.every(({ at }) => at > freshDone))
      assert.deepEqual(heldRequest.selection.registrations, freshRequest.selection.registrations)
      while (dispose.length) {
        await dispose.at(-1)()
        dispose.pop()
      }
      await harness.close()
      closed = true
      capture()
      for (const entry of registrations.entries) {
        const undo = only(
          trace,
          ({ kind, generation, token }) =>
            kind === 'undo' && generation === entry.generation && token === entry.token,
          'middleware withdrawal',
        )
        assert.ok(trace.indexOf(undo) > heldRequest.acknowledgements[0].at)
      }
      const db = new DatabaseSync(database, { readOnly: true })
      try {
        const persisted = db
          .prepare('SELECT session, prompt, tool, result FROM turns ORDER BY id')
          .all()
          .map(({ session, prompt, tool, result }) => ({
            session,
            prompt,
            tool,
            result: JSON.parse(result),
          }))
        assert.deepEqual(persisted, transcript)
      } finally {
        db.close()
      }
      const discarded = requests.find(({ label }) => label === 'denied').discarded[0]
      const { receipt: advanced } = heldRequest.advances[0]
      const second = heldRequest.entered[1]
      const probes = [
        {
          index: discarded.at + 1,
          event: { ...discarded, kind: 'ordered-enter' },
          reason: 'try to enter a discarded Agent middleware frame',
        },
        {
          index: advanced.at + 1,
          event: advanced,
          reason: 'repeat the permission continuation redemption',
        },
        {
          index: advanced.at,
          event: { ...advanced, index: second.index, call: second.call },
          reason: 'advance from a successor that has not entered',
        },
      ]
      return {
        source,
        sourceSha256: createHash('sha256').update(readFileSync(app)).digest('hex'),
        domainSha256: createHash('sha256').update(readFileSync(domain)).digest('hex'),
        registrations: registrations.entries.map((entry) => numbered(trace, entry)),
        requests,
        probes,
        actions,
        transcript,
        trace,
      }
    } finally {
      resume.resolve()
      await Promise.allSettled(pending)
      try {
        await Promise.allSettled(dispose.reverse().map((drop) => drop()))
      } finally {
        if (!closed) await harness.close()
      }
    }
  } finally {
    await rm(directory, { recursive: true, force: true })
  }
}

if (process.argv[1] && realpathSync(process.argv[1]) === fileURLToPath(import.meta.url)) {
  process.stdout.write(JSON.stringify(await runAgentOrderedMiddlewareEvidence()) + '\n')
}
