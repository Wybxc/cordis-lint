import assert from 'node:assert/strict'
import { createHash } from 'node:crypto'
import { readFileSync } from 'node:fs'
import { mkdtemp, rm, writeFile } from 'node:fs/promises'
import { tmpdir } from 'node:os'
import { join } from 'node:path'
import { setImmediate as nextTurn } from 'node:timers/promises'
import { createLifecycleRuntime } from 'cordis-safe'
import { components, Ingress, Reports } from './programs.ts'

const sha = (data) => createHash('sha256').update(data).digest('hex')
const artifacts = Object.fromEntries(
  ['programs.ts', 'native.ts', 'barrel.ts', 'manifest.json', 'tsconfig.json'].map((name) => [
    name,
    readFileSync(new URL(name, import.meta.url)),
  ]),
)
const manifest = JSON.parse(artifacts['manifest.json'])
assert.equal(manifest.schema, 1)
assert.deepEqual(
  manifest.cases.map(({ component }) => component),
  Object.keys(components),
)
const gate = () => Promise.withResolvers()
function exact(rows, predicate, label) {
  const hits = rows.filter(predicate)
  assert.equal(hits.length, 1, label)
  return hits[0]
}
function ordered(rows, events) {
  const offsets = events.map((event) => rows.indexOf(event))
  assert.ok(
    offsets.every((offset, index) => offset >= 0 && (!index || offsets[index - 1] < offset)),
    offsets.join(','),
  )
  return offsets
}
function watch(promise) {
  let timer
  const expired = new Promise((_, reject) => {
    timer = setTimeout(() => reject(new Error('Timed out checking the native work gate.')), 5000)
  })
  return Promise.race([promise, expired]).finally(() => clearTimeout(timer))
}
function locate(text) {
  const source = artifacts['programs.ts'].toString()
  const start = source.indexOf(text)
  assert.ok(start >= 0 && source.lastIndexOf(text) === start, text)
  return source.slice(0, start).split('\n').length
}

async function run(component, profile, policy) {
  const folder = await mkdtemp(join(tmpdir(), 'cordis-native-file-'))
  const work = {
    path: join(folder, 'report.txt'),
    events: [],
    opened: gate(),
    read: gate(),
    performed: gate(),
    releaseReady: gate(),
    release: gate(),
    released: gate(),
  }
  const contents = 'warehouse crate 753'
  await writeFile(work.path, contents)
  const runtime = createLifecycleRuntime({ roots: [Ingress, component], traceLifecycle: true })
  const ingress = runtime.install(Ingress, undefined)
  const owner = runtime.install(component, policy)
  const tape = []
  const checkpoints = {}
  function checkpoint(name) {
    tape.push(...runtime.takeLifecycleTrace())
    checkpoints[name] = tape.length
  }
  let request
  let retire
  let result
  let retained = false
  const detached = profile === 'native-detached' || profile === 'release-only'
  const reply =
    profile === 'decoy'
      ? 'preview'
      : ['native-detached', 'managed'].includes(profile)
        ? 'queued'
        : contents
  try {
    await runtime.settle()
    let responded = false
    request = runtime
      .bind(Reports)
      .export(work)
      .then((value) => {
        responded = true
        return value
      })
    if (profile === 'decoy') {
      result = await watch(request)
      assert.equal(work.file, undefined)
      assert.deepEqual(work.events, [])
    } else {
      await watch(work.opened.promise)
      assert.ok(work.file.fd >= 0)
      assert.deepEqual(work.events, ['open'])
      checkpoint('fileOpenBeforeRead')
      if (profile !== 'native-detached') assert.ok(!responded)
      if (profile === 'native-detached') {
        result = await watch(request)
        await watch(runtime.dispose(owner))
        assert.equal(runtime.inspect().instances.length, 1)
        assert.ok(work.file.fd >= 0)
        retained = true
        checkpoint('retiredBeforeRead')
      }
      work.read.resolve()
      await watch(work.performed.promise)
      await watch(work.releaseReady.promise)
      assert.deepEqual(work.events, ['open', 'read'])
      assert.ok(work.file.fd >= 0)
      checkpoint('releaseSuspended')
      if (!detached) {
        let retired = false
        retire = runtime.dispose(owner).then(() => {
          retired = true
        })
        await nextTurn()
        assert.equal(responded, false, 'Closure of the invocation must wait for its exact native job.')
        assert.equal(retired, false, 'The caller owner must wait for the held release.')
        assert.equal(work.file.fd >= 0, true)
        checkpoint('drainingBeforeRelease')
      } else if (profile === 'release-only') {
        result = await watch(request)
        await watch(runtime.dispose(owner))
        assert.equal(runtime.inspect().instances.length, 1)
        assert.ok(work.file.fd >= 0)
        retained = true
        checkpoint('retiredBeforeRelease')
      }
      work.release.resolve()
      await watch(work.released.promise)
      result ??= await watch(request)
      await retire
      assert.equal(work.file.fd, -1)
      assert.deepEqual(work.events, ['open', 'read', 'close'])
      checkpoint('closed')
    }
    assert.deepEqual(result, { kind: 'value', value: reply })
  } finally {
    work.read.resolve()
    work.release.resolve()
    await Promise.allSettled([request, retire])
    try {
      await runtime.dispose(owner)
      await runtime.dispose(ingress)
    } finally {
      await rm(folder, { recursive: true, force: true })
    }
  }
  tape.push(...runtime.takeLifecycleTrace())
  assert.deepEqual(runtime.inspect(), { instances: [], cleanupFailures: [] })
  const route = exact(
    tape,
    (e) => e.kind === 'route' && e.mode === 'selection',
    'real selected request',
  )
  const selection = exact(
    tape,
    (e) => e.kind === 'select' && e.request === route.request,
    'real callback selection',
  )
  const call = exact(
    tape,
    (e) =>
      e.kind === 'call' &&
      e.request === route.request &&
      selection.registrations.includes(e.registration),
    'real selected call',
  )
  const registration = exact(
    tape,
    (e) => e.kind === 'own' && e.generation === call.owner && e.token === call.registration,
    'owned selected callback',
  )
  assert.deepEqual(selection.registrations, [registration.token])
  assert.ok(call.pins.includes(call.owner) && call.pins.includes(call.registry))
  const ack = exact(
    tape,
    (e) => e.kind === 'ack' && e.call === call.call,
    'selected call acknowledgment',
  )
  const finish = exact(
    tape,
    (e) => e.kind === 'finish' && e.generation === call.owner,
    'selected owner finish',
  )
  const offsets = ordered(tape, [registration, route, selection, call, ack, finish])
  const uses = tape.filter((e) => e.kind === 'invocation' && e.call === call.call)
  let ownedWork
  if (profile === 'managed') {
    const reserve = exact(uses, (e) => e.action.kind === 'reserve', 'actual managed lease')
    const receipt = (kind) =>
      exact(uses, (e) => e.action.kind === kind && e.action.ticket === reserve.action.ticket, kind)
    const stages = [reserve, receipt('acquired'), receipt('claim'), receipt('released')]
    ordered(tape, [call, ...stages, ack, finish])
    ownedWork = stages
  } else {
    assert.ok(!uses.some((e) => ['reserve', 'acquired', 'claim', 'released'].includes(e.action.kind)))
  }
  if (profile === 'native-detached') assert.ok(tape.indexOf(finish) < checkpoints.retiredBeforeRead)
  if (profile === 'release-only') {
    assert.ok(tape.indexOf(finish) < checkpoints.retiredBeforeRelease)
    assert.ok(tape.indexOf(ack) >= checkpoints.fileOpenBeforeRead)
  }
  if (profile === 'managed' || profile === 'native-joined') {
    assert.ok(tape.indexOf(ack) >= checkpoints.drainingBeforeRelease)
    assert.ok(tape.indexOf(ack) < checkpoints.closed)
  }
  assert.equal(retained, detached)
  return {
    profile,
    result,
    fileEvents: work.events,
    retained,
    registration,
    call,
    ack,
    finish,
    ownedWork,
    offsets,
    checkpoints,
  }
}

const results = []
for (const row of manifest.cases) {
  const component = components[row.component]
  const witnesses =
    row.profile === 'contract'
      ? [
          await run(component, 'native-joined', (job) => job),
          await run(component, 'native-detached', () => Promise.resolve('queued')),
        ]
      : [await run(component, row.profile)]
  if (row.truth === 'satisfies') assert.ok(witnesses.every(({ retained }) => !retained))
  if (row.truth === 'violates') assert.ok(witnesses.every(({ retained }) => retained))
  if (row.truth === 'contract-dependent')
    assert.deepEqual(
      witnesses.map(({ retained }) => retained),
      [false, true],
    )
  if (row.truth === 'out-of-scope') assert.equal(witnesses[0].profile, 'release-only')
  results.push({
    id: row.id,
    truth: row.truth,
    file: row.file,
    line: locate(row.anchor.text),
    enclosingLine: locate(row.enclosing),
    witnesses,
  })
}
process.stdout.write(
  JSON.stringify(
    {
      schema: 1,
      node: process.version,
      artifacts: Object.fromEntries(
        Object.entries(artifacts).map(([name, bytes]) => [name, sha(bytes)]),
      ),
      results,
    },
    null,
    2,
  ) + '\n',
)
