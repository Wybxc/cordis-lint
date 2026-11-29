import assert from 'node:assert/strict'
import { readFile } from 'node:fs/promises'
import { setTimeout as delay } from 'node:timers/promises'
import { runAgentHarnessEvidence } from '../../../examples/agent-harness/acceptance.ts'
import { createNotesApplication, NoteAudit, Notes } from '../../../examples/lifecycle-effects/app.ts'
import { runManagedNotebookTimerEvidence } from '../../../verification/conformance/managed-timer-evidence.mjs'
import { ordinaryHost, runContinuation, specimens } from './continuations.ts'

const root = new URL('../../../', import.meta.url)
const manifest = JSON.parse(await readFile(new URL('manifest.json', import.meta.url), 'utf8'))
const cases = new Map(manifest.cases.map((entry) => [entry.id, entry]))
assert.equal(cases.size, manifest.cases.length)
for (const { anchor, file, id } of cases.values()) {
  const body = await readFile(new URL(file, root), 'utf8')
  const offset = body.indexOf(anchor.text)
  assert.ok(offset >= 0 && body.lastIndexOf(anchor.text) === offset, id + ' has one source anchor')
}

const declined = /Continuation has already been used/
const returned = (input, log, phase = 'active') => ({
  phase,
  outcome: 'returned',
  value: { kind: 'value', value: input },
  log,
})
const duplicate = ({ phase, outcome, message, log }, input) => {
  assert.equal(phase, 'active')
  assert.equal(outcome, 'threw')
  assert.match(message, declined)
  assert.deepEqual(log, [input])
}

for (const [id, component] of Object.entries(specimens)) {
  const { truth } = cases.get(id)
  if (id === 'config-forwarder' || id === 'config-shared-object') {
    const asContinuation = (value) => (id === 'config-forwarder' ? value : value.forward)
    const exactlyOnce = (target, input) => asContinuation(target)(input)
    const repeats = async (target, input) => {
      const next = asContinuation(target)
      await next(input)
      return next(input)
    }
    assert.equal(truth, 'contract-dependent')
    assert.deepEqual(await runContinuation(component, exactlyOnce, 1), returned(1, [1]))
    duplicate(await runContinuation(component, repeats, 1), 1)
  } else if (id === 'target-registration-rolls-back') {
    assert.equal(truth, 'out-of-scope')
    // The separately owned terminal is selected even though the staged
    // candidate body would attempt a repeat if it became callable.
    assert.deepEqual(await runContinuation(component, undefined, 1), returned(1, [1], 'failed'))
  } else if (id === 'ordinary-same-name') {
    assert.equal(truth, 'satisfies')
    assert.deepEqual(await runContinuation(component, undefined, 1), returned(1, []))
  } else if (id === 'exclusive-branches') {
    assert.equal(truth, 'satisfies')
    for (const input of [-1, 0, 1, Infinity, -Infinity]) {
      assert.deepEqual(await runContinuation(component, undefined, input), returned(input, [input]))
    }
    assert.deepEqual(await runContinuation(component, undefined, NaN), returned(NaN, []))
  } else if (id === 'opaque-business-once') {
    assert.equal(truth, 'satisfies')
    assert.deepEqual(await runContinuation(component, undefined, 1), returned(1, [1]))
    assert.deepEqual(await runContinuation(component, undefined, Infinity), returned(Infinity, []))
  } else if (truth === 'satisfies') {
    assert.deepEqual(await runContinuation(component, undefined, 0), returned(0, []))
    assert.deepEqual(await runContinuation(component, undefined, 1), returned(1, [1]))
  } else {
    assert.equal(truth, 'violates')
    duplicate(await runContinuation(component, undefined, 1), 1)
    if (!id.startsWith('target-')) {
      assert.deepEqual(await runContinuation(component, undefined, 0), returned(0, []))
    }
  }
}
const ordinary = []
ordinaryHost((value) => ordinary.push(value))
assert.deepEqual(ordinary, [1, 2])
assert.equal(cases.get('ordinary-host-same-name').truth, 'out-of-scope')
assert.equal(
  [...cases.values()].filter(({ split }) => split === 'development').length,
  Object.keys(specimens).length + 1,
)
console.log('Native continuation oracle checked the independent development corpus.')

if (!process.argv.includes('--development-only')) {
  const agent = await runAgentHarnessEvidence()
  assert.deepEqual(agent.managedActions, agent.nativeActions)
  await runManagedNotebookTimerEvidence(createNotesApplication)
  await verifyNotebookContracts()
  console.log('Actual Agent Harness and Notebook acceptance checked the fixed holdout corpus.')
}

async function verifyNotebookContracts() {
  const requested = Promise.withResolvers()
  const allowHostWork = Promise.withResolvers()
  const note = { id: 13, tenant: 'alpha', text: 'retained application data' }
  let detached,
    hostFinished = false
  const app = createNotesApplication({
    filename: ':memory:',
    notebooks: [],
    observer: {
      beforeExit() {},
      onEvent() {},
      flushEveryMs: 1,
      onFlush(_notes, batch) {
        if (batch.source !== 'timer' || detached) return
        detached = allowHostWork.promise.then(() => {
          hostFinished = true
        })
        requested.resolve()
        // This host callback deliberately does not return the outstanding work.
      },
    },
  })
  const { runtime } = app
  const live = [app.database, app.http, app.observer]
  try {
    await runtime.settle()
    const timely = runtime.install(NoteAudit, async (_note, db) => {
      await Promise.resolve()
      assert.equal(db.generation(), 1)
    })
    live.push(timely)
    await runtime.bind(Notes).created(note)
    const watchdog = new AbortController()
    try {
      await Promise.race([
        requested.promise,
        delay(5_000, undefined, { signal: watchdog.signal }).then(() => {
          throw new Error('Notebook interval did not deliver.')
        }),
      ])
    } finally {
      watchdog.abort()
    }

    await runtime.dispose(app.observer)
    assert.equal(hostFinished, false)
    allowHostWork.resolve()
    await detached
    assert.equal(hostFinished, true)

    let retained
    const late = runtime.install(NoteAudit, (_note, db) => {
      retained = db
    })
    live.push(late)
    await runtime.bind(Notes).created(note)
    assert.ok(retained)
    assert.throws(() => retained.generation(), /closed|expired|lifetime|revoked/i)
  } finally {
    allowHostWork.resolve()
    await detached
    for (const handle of live.reverse()) await runtime.dispose(handle)
  }
  assert.deepEqual(runtime.inspect(), { instances: [], cleanupFailures: [] })
}
