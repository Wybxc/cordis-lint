import assert from 'node:assert/strict'
import { createHash } from 'node:crypto'
import { fstatSync, readFileSync, statSync } from 'node:fs'
import { mkdtemp, rm, writeFile } from 'node:fs/promises'
import { tmpdir } from 'node:os'
import { join } from 'node:path'
import { setImmediate as turn } from 'node:timers/promises'
import { createLifecycleRuntime } from 'cordis-safe'
import { openPhysicalObserver } from './physical-observer.mjs'

const names = ['manifest.json', 'programs.ts', 'tsconfig.json']
const input = Object.fromEntries(
  names.map((name) => [name, readFileSync(new URL(name, import.meta.url))]),
)
const manifest = JSON.parse(input['manifest.json'])
const sha = (bytes) => createHash('sha256').update(bytes).digest('hex')
const gate = () => Promise.withResolvers()
function only(rows, predicate, name) {
  const matches = rows.filter(predicate)
  assert.equal(matches.length, 1, name)
  return matches[0]
}
function order(trace, ...events) {
  const offsets = events.map((event) => trace.indexOf(event))
  assert.ok(
    offsets.every((offset, i) => offset >= 0 && (!i || offset > offsets[i - 1])),
    offsets.join(','),
  )
  return offsets
}
function position(anchor) {
  const source = input['programs.ts'].toString()
  const start = source.indexOf(anchor)
  assert.ok(start >= 0 && start === source.lastIndexOf(anchor), anchor)
  const prefix = source.slice(0, start).split('\n')
  return { line: prefix.length, column: prefix.at(-1).length + 1 }
}
function descriptorOpen(fd, path) {
  try {
    const observed = fstatSync(fd)
    const current = statSync(path)
    return observed.dev === current.dev && observed.ino === current.ino
  } catch (error) {
    if (error.code !== 'EBADF') throw error
    return false
  }
}
function watch(promise) {
  let timeout
  const failure = new Promise((_, reject) => {
    timeout = setTimeout(() => reject(Error('Timed out waiting for the file-release probe.')), 5000)
  })
  return Promise.race([promise, failure]).finally(() => clearTimeout(timeout))
}

async function exercise(observer, row, fail) {
  const { Ingress, Reports, components } = observer.fixture
  const folder = await mkdtemp(join(tmpdir(), 'cordis-release-ordinal-'))
  const primary = join(folder, 'primary')
  const other = join(folder, 'other')
  const content = 'primary archive'
  await Promise.all([writeFile(primary, content), writeFile(other, 'unrelated archive')])
  const work = {
    primary,
    other,
    opened: gate(),
    decoy: gate(),
    atRelease: gate(),
    release: gate(),
    fail,
  }
  work.closeFromHost = async (file) => {
    work.atRelease.resolve()
    await work.release.promise
    if (fail) throw new Error('release service refused')
    await file.close()
  }
  const component = components[row.component]
  const runtime = createLifecycleRuntime({ roots: [Ingress, component], traceLifecycle: true })
  const host = runtime.install(Ingress, undefined)
  const owner = runtime.install(component, undefined)
  const start = observer.mark()
  const trace = []
  let pending
  let retirement
  let result
  let fd
  let otherFd
  let selectedOpenAfterFinish
  let closeCalls
  let waitingRelease
  try {
    await runtime.settle()
    let completed = false
    pending = runtime
      .bind(Reports)
      .load(work)
      .then(
        ({ kind, value }) => ({ kind, value }),
        ({ name, message }) => ({ name, message }),
      )
      .then((value) => {
        completed = true
        return value
      })
    fd = await watch(work.opened.promise)
    assert.equal(descriptorOpen(fd, primary), true)
    if (row.profile === 'wrong') {
      otherFd = await watch(work.decoy.promise)
      assert.notEqual(fd, otherFd)
    }
    if (['finally', 'host', 'managed'].includes(row.profile)) {
      await watch(work.atRelease.promise)
      assert.ok(descriptorOpen(fd, primary))
      let retired = false
      retirement = runtime.dispose(owner).then(() => {
        retired = true
      })
      await turn()
      const held = runtime.takeLifecycleTrace()
      trace.push(...held)
      assert.equal(completed, false)
      assert.equal(retired, false)
      assert.equal(
        held.some(({ kind }) => kind === 'ack'),
        false,
      )
      waitingRelease = trace.length
      work.release.resolve()
    }
    result = await watch(pending)
    await watch(retirement ?? runtime.dispose(owner))
    trace.push(...runtime.takeLifecycleTrace())
    const { profile } = row
    selectedOpenAfterFinish = descriptorOpen(fd, primary)
    assert.equal(
      selectedOpenAfterFinish,
      profile === 'detach' || profile === 'wrong' || (fail && ['skipped', 'host'].includes(profile)),
    )
    if (profile === 'wrong') assert.equal(descriptorOpen(otherFd, other), false)
    const events = observer.since(start)
    const selected = only(events, (event) => event.kind === 'opened', 'one selected native handle')
    const opened = position(row.enclosing)
    assert.ok(selected.at.line > opened.line)
    closeCalls = events
      .filter(({ kind }) => kind === 'close')
      .map(({ at, fd: closed }) => {
        assert.ok(closed === fd || closed === otherFd)
        return { at, ordinal: closed === fd ? 1 : 2 }
      })
    const target =
      profile === 'wrong' ? [2] : profile === 'host' || (profile === 'skipped' && fail) ? [] : [1]
    assert.deepEqual(
      closeCalls.map(({ ordinal }) => ordinal),
      target,
    )
    if (profile === 'join' || profile === 'detach') {
      assert.equal((await watch(work.lateRead)).bytesRead, 1)
      await watch(
        (async () => {
          while (descriptorOpen(fd, primary)) await turn()
        })(),
      )
      assert.equal(descriptorOpen(fd, primary), false)
    }
    const expected =
      fail && ['skipped', 'finally'].includes(profile)
        ? { name: 'Error', message: 'report body failed' }
        : fail && profile === 'host'
          ? { name: 'Error', message: 'release service refused' }
          : {
              kind: 'value',
              value: profile === 'join' ? 'joined' : profile === 'detach' ? 'detached' : content,
            }
    assert.deepEqual(result, expected)
  } finally {
    work.release.resolve()
    await Promise.allSettled([pending, retirement, work.lateRead])
    try {
      await runtime.dispose(owner)
      await runtime.dispose(host)
      if (fd !== undefined && descriptorOpen(fd, primary)) {
        const selected = only(
          observer.since(start),
          (event) => event.kind === 'opened',
          'cleanup exact originally opened handle',
        )
        await observer.cleanup(selected)
        assert.equal(descriptorOpen(fd, primary), false)
      }
    } finally {
      await rm(folder, { recursive: true, force: true })
    }
  }
  trace.push(...runtime.takeLifecycleTrace())
  assert.deepEqual(runtime.inspect(), { instances: [], cleanupFailures: [] })
  const select = only(trace, (e) => e.kind === 'select', 'actual selected invocation')
  const call = only(
    trace,
    (e) =>
      e.kind === 'call' &&
      e.request === select.request &&
      select.registrations.includes(e.registration),
    'admitted registration',
  )
  const registration = only(
    trace,
    (e) => e.kind === 'own' && e.token === call.registration && e.generation === call.owner,
    'owned selected callback',
  )
  const ack = only(trace, (e) => e.kind === 'ack' && e.call === call.call, 'acknowledged callback')
  const finish = only(
    trace,
    (e) => e.kind === 'finish' && e.generation === call.owner,
    'retired callback owner',
  )
  const offsets = order(trace, registration, select, call, ack, finish)
  if (waitingRelease !== undefined) assert.ok(trace.indexOf(ack) >= waitingRelease)
  assert.ok(call.pins.includes(call.owner) && call.pins.includes(call.registry))
  let managed
  if (row.profile === 'managed') {
    const actions = trace.filter((e) => e.kind === 'invocation' && e.call === call.call)
    const reserve = only(actions, (e) => e.action.kind === 'reserve', 'resource owned')
    const steps = ['acquired', 'operation-start', 'operation-finish', 'claim', 'released'].map((kind) =>
      only(actions, (e) => e.action.kind === kind && e.action.ticket === reserve.action.ticket, kind),
    )
    order(trace, call, reserve, ...steps, ack, finish)
    managed = { reserve, steps }
  }
  return {
    fail,
    result,
    selectedOrdinal: 1,
    selectedOpenAfterFinish,
    closeCalls,
    registration,
    call,
    ack,
    finish,
    offsets,
    ...(managed && { managed }),
  }
}

const observer = await openPhysicalObserver()
try {
  assert.deepEqual(
    manifest.cases.map(({ component }) => component),
    Object.keys(observer.fixture.components),
  )
  const results = []
  for (const row of manifest.cases) {
    const conditions = ['finally', 'skipped', 'host'].includes(row.profile) ? [false, true] : [false]
    const witnesses = []
    for (const flag of conditions) witnesses.push(await exercise(observer, row, flag))
    assert.equal(
      witnesses.some(({ selectedOpenAfterFinish }) => selectedOpenAfterFinish),
      row.truth !== 'satisfies',
    )
    if (row.truth === 'contract-dependent')
      assert.deepEqual(
        witnesses.map(({ selectedOpenAfterFinish }) => selectedOpenAfterFinish),
        [false, true],
      )
    results.push({
      id: row.id,
      truth: row.truth,
      file: row.file,
      ...position(row.anchor.text),
      witnesses,
    })
  }
  process.stdout.write(
    JSON.stringify(
      {
        schema: 1,
        node: process.version,
        artifacts: Object.fromEntries(names.map((name) => [name, sha(input[name])])),
        results,
      },
      null,
      2,
    ) + '\n',
  )
} finally {
  await observer.disconnect()
}
