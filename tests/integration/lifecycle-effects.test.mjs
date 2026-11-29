import assert from 'node:assert/strict'
import { once } from 'node:events'
import { mkdtempSync, rmSync } from 'node:fs'
import { tmpdir } from 'node:os'
import { join } from 'node:path'
import { DatabaseSync } from 'node:sqlite'
import { test } from 'node:test'
import {
  createNotesApplication,
  HttpRoutes,
  NoteAudit,
  Notes,
  Preview,
  SearchIndex,
  TenantProfile,
} from '../../examples/lifecycle-effects/app.ts'

const alpha = '/alpha/notes'
const beta = '/beta/notes'
const absent = { status: 404, body: { error: 'route unavailable' } }

async function start(context, options = {}, { waitForReady = true } = {}) {
  const scratch = mkdtempSync(join(tmpdir(), 'cordis-live-http-'))
  const filename = options.filename ?? join(scratch, 'storage', 'notes.sqlite')
  const app = createNotesApplication({
    filename,
    notebooks: [
      { path: alpha, tenant: 'alpha' },
      { path: beta, tenant: 'beta' },
    ],
    ...options,
  })
  const { runtime, server } = app
  const handles = new Set([...app.notebooks, app.observer, app.database, app.http])
  handles.delete(undefined)
  context.after(async () => {
    try {
      if (server.listening) {
        const closed = once(server, 'close')
        server.close()
        await closed
      }
      for (const handle of handles) await runtime.dispose(handle)
    } finally {
      rmSync(scratch, { recursive: true, force: true })
    }
  })
  if (waitForReady) await runtime.settle()
  server.listen(0, '127.0.0.1')
  await once(server, 'listening')
  const origin = `http://127.0.0.1:${server.address().port}`

  async function request(path, init) {
    const response = await fetch(origin + path, init)
    return { status: response.status, body: await response.json() }
  }

  function install(component, config) {
    const handle = runtime.install(component, config)
    handles.add(handle)
    return handle
  }

  async function dispose(handle) {
    await runtime.dispose(handle)
    handles.delete(handle)
  }

  function post(path, text) {
    return request(path, {
      method: 'POST',
      headers: { 'Content-Type': 'application/json' },
      body: JSON.stringify({ text }),
    })
  }

  return { ...app, filename, request, post, install, dispose }
}

test(
  'direct TypeScript effects use real SQLite, independent plugin instances and optional search',
  { timeout: 15_000 },
  async (context) => {
    const seen = []
    const phases = []
    const listener = () => {}
    const ownListeners = () =>
      process.listeners('beforeExit').filter((item) => item === listener).length
    assert.equal(ownListeners(), 0)

    const app = await start(context, {
      observer: {
        beforeExit: listener,
        onEvent: (note) => seen.push(note),
        onWorkerState: (phase) => phases.push(phase),
      },
    })
    assert.equal(ownListeners(), 1)
    assert.deepEqual(phases, ['started'])

    const alphaNote = { id: 1, tenant: 'alpha', text: 'Cordis lifecycle' }
    const betaNote = { id: 2, tenant: 'beta', text: 'SQLite isolation' }
    assert.deepEqual(await app.post(alpha, alphaNote.text), { status: 201, body: alphaNote })
    assert.deepEqual(await app.post(beta, betaNote.text), { status: 201, body: betaNote })
    assert.deepEqual(seen, [alphaNote, betaNote])

    const before = await app.request(alpha + '?q=missing')
    assert.equal(before.status, 200)
    assert.equal(before.body.searchable, false)
    assert.deepEqual(before.body.notes, [alphaNote])
    assert.deepEqual((await app.request(beta)).body.notes, [betaNote])
    for (const [path, tenant] of [
      [alpha, 'alpha'],
      [beta, 'beta'],
    ]) {
      assert.deepEqual(await app.request(path + '/tenant'), { status: 200, body: { tenant } })
    }

    const search = app.install(SearchIndex, undefined)
    await app.runtime.settle()
    const searched = await app.request(alpha + '?q=missing')
    assert.equal(searched.status, 200)
    assert.equal(searched.body.searchable, true)
    assert.deepEqual(searched.body.notes, [])
    assert.deepEqual((await app.request(alpha + '?q=CORDIS')).body.notes, [alphaNote])
    await app.dispose(search)
    assert.deepEqual(await app.request(alpha + '?q=missing'), before)

    for (let restart = 0; restart < 3; restart++) {
      await app.runtime.restart(app.database)
      await app.runtime.settle()
      assert.equal(ownListeners(), 1)
      const betaNotes = await app.request(beta)
      assert.equal(betaNotes.body.generation, restart + 2)
      assert.deepEqual(betaNotes.body.notes, [betaNote])
    }
    assert.deepEqual(phases, [
      'started',
      'draining',
      'stopped',
      'started',
      'draining',
      'stopped',
      'started',
      'draining',
      'stopped',
      'started',
    ])

    await app.dispose(app.notebooks[0])
    assert.deepEqual(await app.request(alpha), absent)
    assert.deepEqual(await app.request(alpha + '/tenant'), absent)
    assert.deepEqual((await app.request(beta)).body.notes, [betaNote])
    assert.deepEqual(await app.request(beta + '/tenant'), { status: 200, body: { tenant: 'beta' } })
    await app.dispose(app.http)
    assert.deepEqual(await app.request(beta), absent)
    const independent = { id: 42, tenant: 'beta', text: 'event without HTTP registry' }
    assert.deepEqual(await app.runtime.bind(Notes).created(independent), {
      kind: 'delivered',
      fulfilled: 1,
      rejected: [],
    })
    assert.deepEqual(seen, [alphaNote, betaNote, independent])

    await app.dispose(app.observer)
    assert.equal(ownListeners(), 0)
    assert.equal(phases.at(-1), 'stopped')
    assert.deepEqual(await app.runtime.bind(Notes).created(independent), {
      kind: 'absent',
    })
  },
)

test(
  'native HTTP invocation keeps SQLite open across restart and revokes its escaped service facade',
  { timeout: 15_000 },
  async (context) => {
    const entered = Promise.withResolvers()
    const unblock = Promise.withResolvers()
    const opened = []
    const closed = []
    let escaped
    const app = await start(context, {
      onOpen: (generation) => opened.push(generation),
      onClose: (generation) => closed.push(generation),
      notebooks: [
        {
          path: alpha,
          tenant: 'alpha',
          beforeRead: async (database, url) => {
            if (!url.searchParams.has('hold')) return
            escaped = database
            entered.resolve(database.generation())
            await unblock.promise
          },
        },
      ],
    })
    const note = { id: 1, tenant: 'alpha', text: 'survives provider restart' }
    assert.deepEqual(await app.post(alpha, note.text), { status: 201, body: note })
    assert.deepEqual(opened, [1])

    const old = app.request(alpha + '?hold')
    let replacement
    try {
      assert.equal(await entered.promise, 1)
      let reloaded = false
      replacement = app.runtime.restart(app.database)
      void replacement.then(
        () => {
          reloaded = true
        },
        () => {},
      )
      const during = await app.request(alpha)
      assert.ok([404, 503].includes(during.status), JSON.stringify(during))
      assert.equal(reloaded, false)
      assert.deepEqual(closed, [])
      assert.deepEqual(opened, [1])

      unblock.resolve()
      assert.deepEqual(await old, {
        status: 200,
        body: { before: 1, generation: 1, notes: [note], searchable: false },
      })
      await replacement
      await app.runtime.settle()
      assert.deepEqual(closed, [1])
      assert.deepEqual(opened, [1, 2])
      assert.deepEqual(await app.request(alpha), {
        status: 200,
        body: { before: 2, generation: 2, notes: [note], searchable: false },
      })
      assert.ok(escaped)
      assert.throws(() => escaped.generation())

      await app.dispose(app.database)
      assert.deepEqual(closed, [1, 2])
      assert.deepEqual(await app.request(alpha), absent)
    } finally {
      unblock.resolve()
      await old.catch(() => {})
      await replacement?.catch(() => {})
    }
  },
)

test(
  'partial setup withdraws its native callback and an equal contender preserves the exact live handler',
  { timeout: 15_000 },
  async (context) => {
    const app = await start(context)
    const first = app.install(Preview, { path: '/preview', message: 'first' })
    await app.runtime.settle()
    assert.deepEqual(await app.request('/preview'), { status: 200, body: { message: 'first' } })

    const tie = app.install(Preview, { path: '/preview', message: 'second' })
    await app.runtime.settle()
    assert.deepEqual(await app.request('/preview'), { status: 409, body: { error: 'route conflict' } })
    await app.dispose(tie)
    assert.deepEqual(await app.request('/preview'), { status: 200, body: { message: 'first' } })

    const failed = app.install(Preview, { path: '/draft', message: 'stale draft', fail: true })
    await app.runtime.settle()
    const setupFailure = app.runtime.inspect().instances.find(({ phase }) => phase === 'failed')
    assert.match(setupFailure?.failure?.message ?? '', /failed after route registration/)
    assert.deepEqual(app.runtime.inspect().cleanupFailures, [])
    assert.deepEqual(await app.request('/draft'), absent)
    assert.deepEqual(await app.request('/preview'), { status: 200, body: { message: 'first' } })
    await app.dispose(failed)
    const recovered = app.install(Preview, { path: '/draft', message: 'fresh draft' })
    await app.runtime.settle()
    assert.deepEqual(await app.request('/draft'), { status: 200, body: { message: 'fresh draft' } })
    await app.dispose(first)
    assert.deepEqual(await app.request('/preview'), absent)
    assert.deepEqual(await app.request('/draft'), { status: 200, body: { message: 'fresh draft' } })
    await app.dispose(recovered)
    assert.deepEqual(await app.request('/draft'), absent)
  },
)

test(
  'HTTP abort and callback error revoke new operations while the invocation drains',
  { timeout: 15_000 },
  async (context) => {
    const entered = Promise.withResolvers()
    const noticedAbort = Promise.withResolvers()
    const unblock = Promise.withResolvers()
    const completed = Promise.withResolvers()
    const closed = []
    let thrownFacade
    const app = await start(context, {
      onClose: (generation) => closed.push(generation),
      notebooks: [
        {
          path: alpha,
          tenant: 'alpha',
          beforeRead: async (db, url, signal) => {
            if (url.searchParams.has('throw')) {
              thrownFacade = db
              throw new Error('controlled handler failure')
            }
            if (!url.searchParams.has('abort')) return
            const notes = db.list('alpha')
            signal.addEventListener('abort', () => noticedAbort.resolve(), { once: true })
            entered.resolve()
            await unblock.promise
            let laterOperation
            try {
              db.list('alpha')
              laterOperation = 'accepted'
            } catch (error) {
              laterOperation = error.name
            }
            completed.resolve({ notes, laterOperation })
          },
        },
      ],
    })
    const note = { id: 1, tenant: 'alpha', text: 'read after client disconnected' }
    assert.deepEqual(await app.post(alpha, note.text), { status: 201, body: note })
    assert.deepEqual(await app.request(alpha + '?throw'), {
      status: 500,
      body: { error: 'handler failed' },
    })
    assert.ok(thrownFacade)
    assert.throws(() => thrownFacade.generation())

    const controller = new AbortController()
    const fetchRejected = assert.rejects(app.request(alpha + '?abort', { signal: controller.signal }), {
      name: 'AbortError',
    })
    let restarting
    try {
      await entered.promise
      controller.abort()
      await fetchRejected
      await noticedAbort.promise
      restarting = app.runtime.restart(app.database)
      assert.deepEqual(await app.request(alpha), absent)
      assert.deepEqual(closed, [])

      unblock.resolve()
      assert.deepEqual(await completed.promise, { notes: [note], laterOperation: 'AbortError' })
      await restarting
      assert.deepEqual(closed, [1])
      assert.equal((await app.request(alpha)).body.generation, 2)
    } finally {
      if (!controller.signal.aborted) controller.abort()
      unblock.resolve()
      await fetchRejected.catch(() => {})
      await restarting?.catch(() => {})
    }
  },
)

test(
  'owned background indexing joins its in-flight batch before releasing an earlier listener',
  { timeout: 15_000 },
  async (context) => {
    const listener = () => {}
    const ownListeners = () =>
      process.listeners('beforeExit').filter((item) => item === listener).length
    const batch = Promise.withResolvers()
    const draining = Promise.withResolvers()
    const unblock = Promise.withResolvers()
    const phases = []
    const app = await start(context, {
      observer: {
        beforeExit: listener,
        onEvent() {},
        flushEveryMs: 1,
        onFlush: async (notes) => {
          batch.resolve(notes)
          await unblock.promise
        },
        onWorkerState: (phase) => {
          phases.push(phase)
          if (phase === 'draining') draining.resolve()
        },
      },
    })
    assert.equal(ownListeners(), 1)
    const note = { id: 1, tenant: 'alpha', text: 'queued for the real worker' }
    assert.deepEqual(await app.post(alpha, note.text), { status: 201, body: note })
    assert.deepEqual(await batch.promise, [note])

    const disposal = app.dispose(app.observer)
    try {
      await draining.promise
      assert.deepEqual(phases, ['started', 'draining'])
      assert.equal(ownListeners(), 1)
      assert.deepEqual(await app.runtime.bind(Notes).created(note), { kind: 'absent' })
    } finally {
      unblock.resolve()
      await disposal
    }
    assert.deepEqual(phases, ['started', 'draining', 'stopped'])
    assert.equal(ownListeners(), 0)
    assert.deepEqual((await app.request(alpha)).body.notes, [note])
  },
)

test(
  'SQLite note creation multicasts to independent listeners and reports partial delivery',
  { timeout: 15_000 },
  async (context) => {
    const indexed = []
    const audited = []
    const failedText = 'audit unavailable'
    const auditError = new Error('Audit destination unavailable.')
    const app = await start(context, {
      observer: {
        beforeExit() {},
        onEvent: (note) => indexed.push(note),
      },
    })
    const audit = app.install(NoteAudit, async (note) => {
      audited.push(note)
      if (note.text === failedText) throw auditError
    })
    await app.runtime.settle()

    const first = { id: 1, tenant: 'alpha', text: 'seen by both listeners' }
    const second = { id: 2, tenant: 'alpha', text: failedText }
    assert.deepEqual(await app.post(alpha, first.text), { status: 201, body: first })
    assert.deepEqual(await app.post(alpha, second.text), { status: 201, body: second })
    assert.deepEqual(indexed, [first, second])
    assert.deepEqual(audited, [first, second])
    assert.deepEqual((await app.request(alpha)).body.notes, [first, second])

    const probe = { id: 42, tenant: 'beta', text: failedText }
    assert.deepEqual(await app.runtime.bind(Notes).created(probe), {
      kind: 'delivered',
      fulfilled: 1,
      rejected: [auditError],
    })
    assert.deepEqual(indexed, [first, second, probe])
    assert.deepEqual(audited, [first, second, probe])

    await app.dispose(audit)
    const third = { id: 3, tenant: 'alpha', text: 'seen by the remaining listener' }
    assert.deepEqual(await app.post(alpha, third.text), { status: 201, body: third })
    assert.deepEqual((await app.request(alpha)).body.notes, [first, second, third])
    assert.deepEqual(indexed, [first, second, probe, third])
    assert.deepEqual(audited, [first, second, probe])
  },
)

test(
  'an in-flight note event retains the SQLite generation across provider restart',
  { timeout: 15_000 },
  async (context) => {
    const opened = []
    const closed = []
    const seen = []
    const entered = Promise.withResolvers()
    const resume = Promise.withResolvers()
    context.signal.addEventListener('abort', () => resume.resolve(), { once: true })
    const app = await start(context, {
      onOpen: (generation) => opened.push(generation),
      onClose: (generation) => closed.push(generation),
    })
    const first = { id: 1, tenant: 'alpha', text: 'audit across restart' }
    const second = { id: 2, tenant: 'alpha', text: 'audit from new generation' }
    app.install(NoteAudit, async (note, database) => {
      const before = database.generation()
      if (note.text === first.text) {
        entered.resolve({ before, saved: database.list(note.tenant) })
        await resume.promise
      }
      seen.push({ note, before, after: database.generation(), saved: database.list(note.tenant) })
    })
    await app.runtime.settle()

    const posting = app.post(alpha, first.text)
    let restarting
    try {
      assert.deepEqual(await Promise.race([entered.promise, posting]), {
        before: 1,
        saved: [first],
      })
      restarting = app.runtime.restart(app.database)
      assert.deepEqual(await app.runtime.bind(Notes).created(first), { kind: 'absent' })
      assert.deepEqual(await app.request(alpha), absent)
      assert.deepEqual(opened, [1])
      assert.deepEqual(closed, [])
      assert.deepEqual(seen, [])

      resume.resolve()
      assert.deepEqual(await posting, { status: 201, body: first })
      await restarting
      assert.deepEqual(opened, [1, 2])
      assert.deepEqual(closed, [1])
      assert.deepEqual(seen, [{ note: first, before: 1, after: 1, saved: [first] }])

      assert.deepEqual(await app.post(alpha, second.text), { status: 201, body: second })
      assert.deepEqual(seen, [
        { note: first, before: 1, after: 1, saved: [first] },
        { note: second, before: 2, after: 2, saved: [first, second] },
      ])
      assert.deepEqual((await app.request(alpha)).body.notes, [first, second])
      await app.dispose(app.database)
      assert.deepEqual(closed, [1, 2])
      assert.deepEqual(await app.runtime.bind(Notes).created(second), { kind: 'absent' })
      assert.deepEqual(app.runtime.inspect().cleanupFailures, [])
    } finally {
      resume.resolve()
      await Promise.allSettled([posting, restarting])
    }
  },
)

test(
  'named GET and POST isolate the same structured tenant route and request payload',
  { timeout: 15_000 },
  async (context) => {
    const app = await start(context)
    const input = {
      payload: { text: 'only POST inserts this note' },
      url: new URL('http://localhost' + alpha),
    }
    const generation = { before: 1, generation: 1, searchable: false }
    const note = { id: 1, tenant: 'alpha', text: input.payload.text }
    const key = () => ['alpha', '/notes']
    const routes = app.runtime.bind(HttpRoutes)

    assert.deepEqual(await routes.get(key(), input), {
      kind: 'value',
      value: { status: 200, body: { ...generation, notes: [] } },
    })
    assert.deepEqual(await app.request(alpha), { status: 200, body: { ...generation, notes: [] } })
    assert.deepEqual(await routes.post(key(), input), {
      kind: 'value',
      value: { status: 201, body: note },
    })
    assert.deepEqual(await routes.get(key(), input), {
      kind: 'value',
      value: { status: 200, body: { ...generation, notes: [note] } },
    })
    assert.deepEqual(await app.request(alpha), { status: 200, body: { ...generation, notes: [note] } })
    assert.deepEqual(await app.request(beta), { status: 200, body: { ...generation, notes: [] } })

    const serialized = JSON.stringify(key())
    assert.deepEqual(await routes.get(serialized, input), { kind: 'absent' })
  },
)

test(
  'tenant note policies and tag bags withdraw exactly and survive a SQLite provider restart',
  { timeout: 15_000 },
  async (context) => {
    const app = await start(context)
    async function checkFeatures(path, maxLength, counts) {
      const response = await app.request(path + '/features')
      assert.equal(response.status, 200)
      assert.equal(response.body.maxLength, maxLength)
      checkTags(response.body.tags, counts)
    }

    function checkTags(tags, counts) {
      assert.deepEqual(
        tags.toSorted((left, right) => left.value.localeCompare(right.value)),
        counts.map(([value, count]) => ({ value, count })),
      )
    }

    await checkFeatures(alpha, null, [])
    const baseline = app.install(TenantProfile, {
      tenant: 'alpha',
      maxLength: 4,
      priority: 1,
      tags: ['indexed', 'team'],
    })
    const same = app.install(TenantProfile, {
      tenant: 'alpha',
      maxLength: 4,
      priority: 1,
      tags: ['indexed'],
    })
    await app.runtime.settle()
    await checkFeatures(alpha, 4, [
      ['indexed', 2],
      ['team', 1],
    ])
    await checkFeatures(beta, null, [])
    assert.deepEqual(await app.post(alpha, 'over four'), {
      status: 422,
      body: { error: 'text exceeds tenant limit', maxLength: 4 },
    })
    const betaNote = { id: 1, tenant: 'beta', text: 'over four' }
    assert.deepEqual(await app.post(beta, betaNote.text), { status: 201, body: betaNote })

    const stronger = app.install(TenantProfile, {
      tenant: 'alpha',
      maxLength: 8,
      priority: 2,
      tags: ['indexed'],
    })
    await app.runtime.settle()
    await checkFeatures(alpha, 8, [
      ['indexed', 3],
      ['team', 1],
    ])
    const existing = { id: 2, tenant: 'alpha', text: 'longer' }
    assert.deepEqual(await app.post(alpha, existing.text), { status: 201, body: existing })

    const challenger = app.install(TenantProfile, {
      tenant: 'alpha',
      maxLength: 3,
      priority: 2,
      tags: ['experimental'],
    })
    await app.runtime.settle()
    const conflict = { status: 409, body: { error: 'note policy conflict' } }
    const conflictingFeatures = await app.request(alpha + '/features')
    assert.equal(conflictingFeatures.status, 409)
    assert.equal(conflictingFeatures.body.error, conflict.body.error)
    checkTags(conflictingFeatures.body.tags, [
      ['experimental', 1],
      ['indexed', 3],
      ['team', 1],
    ])
    assert.deepEqual(await app.post(alpha, 'ok'), conflict)
    assert.deepEqual((await app.request(alpha)).body.notes, [existing])

    await app.dispose(challenger)
    await checkFeatures(alpha, 8, [
      ['indexed', 3],
      ['team', 1],
    ])
    await app.runtime.restart(app.database)
    await app.runtime.settle()
    await checkFeatures(alpha, 8, [
      ['indexed', 3],
      ['team', 1],
    ])
    const reloaded = await app.request(alpha)
    assert.equal(reloaded.body.generation, 2)
    assert.deepEqual(reloaded.body.notes, [existing])

    await app.dispose(stronger)
    await checkFeatures(alpha, 4, [
      ['indexed', 2],
      ['team', 1],
    ])
    await app.dispose(baseline)
    await checkFeatures(alpha, 4, [['indexed', 1]])
    await app.dispose(same)
    await checkFeatures(alpha, null, [])
    await checkFeatures(beta, null, [])
    assert.deepEqual((await app.request(beta)).body.notes, [betaNote])
    const unrestricted = { id: 3, tenant: 'alpha', text: 'back to default' }
    assert.deepEqual(await app.post(alpha, unrestricted.text), { status: 201, body: unrestricted })
  },
)

function readinessGate(context) {
  const entered = Promise.withResolvers()
  const resume = Promise.withResolvers()
  context.signal.addEventListener('abort', () => resume.resolve(), { once: true })
  return {
    entered: entered.promise,
    resume: resume.resolve,
    wait(signal) {
      entered.resolve(signal)
      return resume.promise
    },
  }
}

test(
  'async SQLite startup publishes the note routes only after each generation is ready',
  { timeout: 15_000 },
  async (context) => {
    const initial = readinessGate(context)
    const replacement = readinessGate(context)
    const opened = []
    const closed = []
    const app = await start(
      context,
      {
        onOpen: (generation) => opened.push(generation),
        beforeReady: (generation, signal) => (generation === 1 ? initial : replacement).wait(signal),
        onClose: (generation) => closed.push(generation),
      },
      { waitForReady: false },
    )
    const databasePhase = () =>
      app.runtime.inspect().instances.find(({ component }) => component === 'SQLite notes')?.phase
    let changing

    try {
      assert.equal((await initial.entered).aborted, false)
      assert.equal(databasePhase(), 'starting')
      let settled = false
      const settling = app.runtime.settle().then(() => {
        settled = true
      })
      assert.deepEqual(await app.request(alpha), absent)
      assert.deepEqual(await app.request(alpha + '/tenant'), absent)
      assert.deepEqual(await app.post(alpha, 'unpublished'), absent)
      assert.equal(settled, false)
      assert.deepEqual(opened, [1])
      assert.deepEqual(closed, [])

      initial.resume()
      await settling
      const note = { id: 1, tenant: 'alpha', text: 'stored before async restart' }
      assert.deepEqual(await app.post(alpha, note.text), { status: 201, body: note })
      assert.equal((await app.request(alpha)).body.generation, 1)

      changing = app.runtime.restart(app.database)
      assert.equal((await replacement.entered).aborted, false)
      assert.equal(databasePhase(), 'starting')
      assert.deepEqual(opened, [1, 2])
      assert.deepEqual(closed, [1])
      assert.deepEqual(await app.request(alpha), absent)
      assert.deepEqual(await app.request(alpha + '/features'), absent)
      assert.deepEqual(await app.request(alpha + '/tenant'), absent)

      replacement.resume()
      await changing
      await app.runtime.settle()
      assert.deepEqual(await app.request(alpha), {
        status: 200,
        body: { before: 2, generation: 2, notes: [note], searchable: false },
      })
      assert.deepEqual(await app.request(alpha + '/tenant'), { status: 200, body: { tenant: 'alpha' } })
      await app.dispose(app.database)
      assert.deepEqual(closed, [1, 2])
    } finally {
      initial.resume()
      replacement.resume()
      await changing?.catch(() => {})
    }
  },
)

test(
  'disposing a starting SQLite generation compensates its late lease and preserves stored data',
  { timeout: 15_000 },
  async (context) => {
    const gate = readinessGate(context)
    const aborted = Promise.withResolvers()
    const opened = []
    const closed = []
    const app = await start(context, {
      onOpen: (generation) => opened.push(generation),
      beforeReady(generation, signal) {
        if (generation !== 2) return
        signal.addEventListener('abort', () => aborted.resolve(), { once: true })
        return gate.wait(signal)
      },
      onClose: (generation) => closed.push(generation),
    })
    const note = { id: 1, tenant: 'alpha', text: 'durable through late compensation' }
    assert.deepEqual(await app.post(alpha, note.text), { status: 201, body: note })
    const changing = app.runtime.restart(app.database)
    let disposing

    try {
      const signal = await gate.entered
      assert.equal(signal.aborted, false)
      assert.deepEqual(opened, [1, 2])
      assert.deepEqual(closed, [1])
      let disposed = false
      disposing = app.dispose(app.database).then(() => {
        disposed = true
      })
      await aborted.promise
      assert.equal(signal.aborted, true)
      assert.deepEqual(await app.request(alpha), absent)
      assert.equal(disposed, false)
      assert.deepEqual(closed, [1])

      gate.resume()
      await Promise.all([changing, disposing])
      assert.deepEqual(opened, [1, 2])
      assert.deepEqual(closed, [1, 2])
      assert.deepEqual(await app.request(alpha), absent)
      assert.ok(!app.runtime.inspect().instances.some(({ component }) => component === 'SQLite notes'))
      const db = new DatabaseSync(app.filename, { readOnly: true })
      try {
        const rows = db.prepare('SELECT id, tenant, text FROM notes ORDER BY id').all()
        assert.deepEqual(
          rows.map((row) => ({ ...row })),
          [note],
        )
      } finally {
        db.close()
      }
    } finally {
      gate.resume()
      await changing.catch(() => {})
      await disposing?.catch(() => {})
    }
  },
)

test(
  'the Notebook joins a timer result while detached host work can outlive teardown',
  { timeout: 15_000 },
  async (context) => {
    const started = Promise.withResolvers()
    const release = Promise.withResolvers()
    const phases = []
    let hostWork
    let detachedFinished = false
    const app = await start(context, {
      observer: {
        beforeExit() {},
        onEvent() {},
        flushEveryMs: 1,
        onWorkerState: (phase) => phases.push(phase),
        onFlush(notes, batch) {
          hostWork = release.promise.then(() => {
            detachedFinished = true
          })
          started.resolve({ notes, source: batch.source })
        },
      },
    })
    try {
      const note = { id: 1, tenant: 'alpha', text: 'detached host work' }
      assert.deepEqual(await app.post(alpha, note.text), { status: 201, body: note })
      assert.deepEqual(await started.promise, { notes: [note], source: 'timer' })
      await app.dispose(app.observer)
      assert.deepEqual(phases, ['started', 'draining', 'stopped'])
      assert.equal(detachedFinished, false)
    } finally {
      release.resolve()
      await hostWork
    }
    assert.equal(detachedFinished, true)
  },
)
