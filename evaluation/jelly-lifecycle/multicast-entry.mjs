import assert from 'node:assert/strict'
import { once } from 'node:events'
import { existsSync, mkdtempSync, realpathSync, rmSync } from 'node:fs'
import { tmpdir } from 'node:os'
import { join } from 'node:path'
import { DatabaseSync } from 'node:sqlite'
import { fileURLToPath } from 'node:url'
import { createNotesApplication, NoteAudit } from '../../examples/lifecycle-effects/app.ts'

export async function runNoteMulticastEvidence() {
  const scratch = mkdtempSync(join(tmpdir(), 'cordis-jelly-multicast-'))
  const filename = join(scratch, 'notes.sqlite')
  const entered = Promise.withResolvers()
  const resume = Promise.withResolvers()
  const notices = []
  const audited = []
  const failure = new Error('The audit destination refused the first note.')
  const notes = [
    { id: 1, tenant: 'jelly', text: 'with audit' },
    { id: 2, tenant: 'jelly', text: 'after audit closed' },
  ]
  const app = createNotesApplication({
    filename,
    notebooks: [{ path: '/notes', tenant: 'jelly' }],
    observer: { beforeExit() {}, onEvent: (note) => notices.push(note) },
    traceLifecycle: true,
  })
  const { runtime, server } = app
  const audit = runtime.install(NoteAudit, async (note, database) => {
    audited.push(note)
    assert.deepEqual(database.list(note.tenant), [note])
    const generation = database.generation()
    entered.resolve()
    await resume.promise
    assert.equal(database.generation(), generation)
    throw failure
  })
  const handles = [...app.notebooks, audit, app.observer, app.database, app.http]
  let held
  let retirement

  async function post(note) {
    const response = await fetch('http://127.0.0.1:' + server.address().port + '/notes', {
      method: 'POST',
      headers: { 'content-type': 'application/json' },
      body: JSON.stringify({ text: note.text }),
      signal: AbortSignal.timeout(10_000),
    })
    assert.equal(response.status, 201)
    assert.deepEqual(await response.json(), note)
  }

  try {
    const listening = once(server, 'listening')
    server.listen(0, '127.0.0.1')
    await listening
    await runtime.settle()

    const generations = new Map(
      runtime.inspect().instances.map(({ component, generation }) => [component, generation]),
    )
    const observer = generations.get('notes observer')
    const auditOwner = generations.get('note audit')
    const provider = generations.get('SQLite notes')
    assert.ok([observer, auditOwner, provider].every(Number.isSafeInteger))

    held = post(notes[0])
    await Promise.race([entered.promise, held.then(() => assert.fail('The held audit did not start.'))])
    let retired = false
    retirement = runtime.dispose(audit).then(() => {
      retired = true
    })
    await post(notes[1])
    assert.equal(retired, false)
    assert.deepEqual(notices, notes)
    assert.deepEqual(audited, [notes[0]])

    resume.resolve()
    await held
    await retirement
    for (const handle of handles) await runtime.dispose(handle)
    assert.deepEqual(runtime.inspect(), { instances: [], cleanupFailures: [] })

    const saved = new DatabaseSync(filename, { readOnly: true })
    try {
      assert.deepEqual(
        saved
          .prepare('SELECT id, tenant, text FROM notes ORDER BY id')
          .all()
          .map((row) => ({ ...row })),
        notes,
      )
    } finally {
      saved.close()
    }

    const trace = runtime.takeLifecycleTrace()
    const routes = trace.filter(({ kind, mode }) => kind === 'route' && mode === 'broadcast')
    assert.equal(routes.length, 2)
    const positions = routes.map((route, index) => {
      assert.equal(route.generation, provider)
      const selection = trace.find(
        ({ kind, request }) => kind === 'select' && request === route.request,
      )
      assert.ok(selection)
      const calls = trace.filter(({ kind, request }) => kind === 'call' && request === route.request)
      assert.deepEqual(
        [...calls.map(({ owner }) => owner)].sort(),
        (index ? [observer] : [observer, auditOwner]).sort(),
      )
      assert.deepEqual(
        calls.map(({ registration }) => registration),
        selection.registrations,
      )
      assert.equal(new Set(selection.registrations).size, calls.length)
      for (const call of calls) {
        assert.ok(call.pins.includes(provider) && call.pins.includes(call.owner))
        const owned = trace.find(({ kind, token }) => kind === 'own' && token === call.registration)
        assert.equal(owned?.generation, call.owner)
        assert.deepEqual(owned?.binding, [route.service, provider])
        assert.equal(owned?.position, selection.position)
      }
      return {
        route: trace.indexOf(route),
        provider,
        selected: selection.registrations,
        calls: calls.map(({ call, owner, pins }) => ({ call, owner, pins })),
      }
    })

    const oldAudit = positions[0].calls.find(({ owner }) => owner === auditOwner)
    const close = trace.findIndex(
      ({ kind, generation }) => kind === 'close' && generation === auditOwner,
    )
    const ack = trace.findIndex(({ kind, call }) => kind === 'ack' && call === oldAudit.call)
    const finish = trace.findIndex(
      ({ kind, generation }) => kind === 'finish' && generation === auditOwner,
    )
    assert.ok(positions[0].route < close && close < positions[1].route)
    assert.ok(positions[1].route < ack && ack < finish)
    return {
      trace,
      summary: { notes, notices, audited, routes: positions, retirement: { close, ack, finish } },
    }
  } finally {
    resume.resolve()
    await Promise.allSettled([held, retirement])
    if (server.listening) {
      const closed = once(server, 'close')
      server.close()
      await closed
    }
    for (const handle of handles) await runtime.dispose(handle)
    rmSync(scratch, { recursive: true, force: true })
  }
}

const script = fileURLToPath(import.meta.url)
if (process.argv[1] && existsSync(process.argv[1]) && realpathSync(process.argv[1]) === script) {
  const { summary } = await runNoteMulticastEvidence()
  console.log(JSON.stringify(summary))
}
