import assert from 'node:assert/strict'
import { mkdtemp, readFile, rm } from 'node:fs/promises'
import { tmpdir } from 'node:os'
import { join } from 'node:path'
import { setImmediate as turn } from 'node:timers/promises'
import { createLifecycleRuntime } from 'cordis-safe'
import { readCorpus } from './corpus.mjs'
const gate = () => Promise.withResolvers()
const value = (value) => ({ kind: 'value', value })
function one(rows, predicate, label) {
  const matches = rows.filter(predicate)
  assert.equal(matches.length, 1, label)
  return matches[0]
}
function ordered(trace, ...events) {
  const positions = events.map((ev) => trace.indexOf(ev))
  assert.ok(
    positions.every((pos, i) => pos >= 0 && (!i || positions[i - 1] < pos)),
    events.map((e) => e.kind).join(',') + ' ' + positions.join(','),
  )
}
function watch(promise, timeout = 3000) {
  let alarm
  const wait = new Promise((_, reject) => {
    alarm = setTimeout(() => reject(Error('fixture gate timed out')), timeout)
  })
  return Promise.race([promise, wait]).finally(() => clearTimeout(alarm))
}

async function nativeCase({ Exporter, Router, Routes, Store }, label) {
  const { name, truth, profile } = label
  const grants = await mkdtemp(join(tmpdir(), 'cordis-owned-archive-'))
  const state = {
    path: join(grants, 'artifact.txt'),
    body: gate(),
    acquired: gate(),
    releasing: gate(),
    release: gate(),
    lateDone: gate(),
    events: [],
  }
  const engine = createLifecycleRuntime({
    roots: [Router, Store, Exporter],
    traceLifecycle: true,
    traceChronological: true,
  })
  const router = engine.install(Router, undefined)
  const store = engine.install(Store, state)
  const owner = engine.install(Exporter, state)
  let pending,
    answer,
    late,
    prefix = []
  try {
    await engine.settle()
    let responded = false
    pending = engine
      .bind(Routes)
      .get('/' + name, null)
      .then((result) => {
        responded = true
        return result
      })
    if (profile === 'framework-child') {
      await watch(state.acquired.promise)
      assert.deepEqual(state.events, ['file written'])
      let ownerDone = false
      let storeDone = false
      const ownerDrain = engine.dispose(owner).then(() => {
        ownerDone = true
      })
      const storeDrain = engine.dispose(store).then(() => {
        storeDone = true
      })
      await turn()
      assert.equal(responded, false, name)
      assert.equal(ownerDone, false, name)
      assert.equal(storeDone, false, name)
      assert.equal(engine.inspect().instances.filter((e) => e.phase === 'draining').length, 2, name)
      assert.ok(state.file.fd >= 0, name)
      assert.equal(await readFile(state.path, 'utf8'), 'hello archive', name)
      state.body.resolve()
      await watch(state.releasing.promise)
      assert.equal(responded, false, name)
      assert.equal(ownerDone, false, name)
      assert.equal(storeDone, false, name)
      assert.ok(state.file.fd >= 0, name)
      assert.deepEqual(state.events, ['file written', 'body done', 'file releasing'], name)
      state.release.resolve()
      answer = await watch(pending)
      await watch(Promise.all([ownerDrain, storeDrain]))
      assert.equal(state.file.fd, -1, name)
      assert.deepEqual(
        state.events,
        ['file written', 'body done', 'file releasing', 'file closed', 'sqlite closed'],
        name,
      )
      assert.deepEqual(
        answer,
        value(
          ['managed-returned', 'joined-helper-returned'].includes(name)
            ? 'hello archive'
            : 'queued archive',
        ),
        name,
      )
    } else {
      answer = await watch(pending)
      prefix = engine.takeLifecycleTrace()
      const call = one(prefix, (e) => e.kind === 'call', name)
      const ack = one(prefix, (e) => e.kind === 'ack' && e.call === call.call, name)
      assert.ok(ack)
      if (profile === 'source-joined' || profile === 'source-eligible') {
        assert.deepEqual(answer, value('hello archive'), name)
      } else if (profile === 'host-late') {
        assert.deepEqual(
          answer,
          value(name === 'decoy-late' ? 'decoy returned' : 'detached returned'),
          name,
        )
        await engine.dispose(owner)
        await engine.dispose(store)
        assert.deepEqual(state.events, ['sqlite closed'], name)
        if (name === 'decoy-late') state.invokeLate()
        else state.body.resolve()
        late = await watch(state.lateDone.promise)
      } else {
        assert.deepEqual(answer, value('scheduled microtask'), name)
        late = await watch(state.lateDone.promise)
      }
      if (profile !== 'source-joined' && profile !== 'source-eligible') {
        assert.ok(late instanceof Error, name)
        assert.match(late.message, /closed|revoked|inactive|outside.*pinned bindings/i, name)
      }
    }
  } finally {
    state.body.resolve()
    state.release.resolve()
    await pending?.catch(() => {})
    for (const root of [owner, store, router]) await engine.dispose(root)
    await rm(grants, { recursive: true, force: true })
  }
  assert.deepEqual(engine.inspect(), { instances: [], cleanupFailures: [] }, name)
  const trace = [...prefix, ...engine.takeLifecycleTrace()]
  const chronology = engine.takeChronologicalTrace()
  const parent = one(trace, (e) => e.kind === 'call', name)
  const rootAck = one(trace, (e) => e.kind === 'ack' && e.call === parent.call, name)
  const children = trace.filter((e) => e.kind === 'local-scope')
  const sqlite = one(trace, (e) => e.kind === 'own' && e.resource === 'sync-resource', name)
  const sqliteUndo = one(
    trace,
    (e) => e.kind === 'undo' && e.token === sqlite.token && e.generation === sqlite.generation,
    name,
  )
  if (profile === 'framework-child') {
    assert.equal(children.length, 2, name)
    const [outer, child] = children
    assert.equal(outer.parent, parent.call, name)
    assert.equal(child.parent, outer.call, name)
    const inv = (call, kind) =>
      one(trace, (e) => e.kind === 'invocation' && e.call === call && e.action.kind === kind, name)
    const ack = (call) => one(trace, (e) => e.kind === 'ack' && e.call === call, name)
    const claimed = inv(child.call, 'claim'),
      released = inv(child.call, 'released')
    assert.equal(claimed.action.ticket, released.action.ticket)
    ordered(
      trace,
      parent,
      outer,
      child,
      inv(child.call, 'acquired'),
      claimed,
      released,
      ack(child.call),
      ack(outer.call),
      rootAck,
      sqliteUndo,
    )
  } else if (profile === 'source-eligible') {
    assert.equal(children.length, 1, name)
    const [child] = children
    assert.equal(child.parent, parent.call, name)
    const ack = one(trace, (e) => e.kind === 'ack' && e.call === child.call, name)
    ordered(trace, parent, child, ack, rootAck, sqliteUndo)
  } else {
    assert.deepEqual(children, [], name)
    ordered(trace, parent, rootAck, sqliteUndo)
    if (profile === 'host-late') {
      const reads = trace.filter(
        (e) => e.kind === 'invocation' && e.call === parent.call && e.action.kind === 'call-start',
      )
      assert.deepEqual(reads, [], name)
    }
  }
  return {
    name,
    truth,
    profile,
    answer,
    late: late && { name: late.name, message: late.message },
    parent,
    children,
    events: state.events,
    trace,
    chronology,
  }
}
const includeTraces = process.argv.includes('--traces')
const evidence = []
for (const { suite, script, cases } of readCorpus()) {
  const app = await import(script.href)
  for (const row of cases) {
    const { trace, chronology, ...receipt } = await nativeCase(app, row)
    evidence.push({ suite, ...receipt, ...(includeTraces && { trace, chronology }) })
  }
}
process.stdout.write(JSON.stringify({ evidence }, null, 2) + '\n')
