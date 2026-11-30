import assert from 'node:assert/strict'
import { AsyncLocalStorage } from 'node:async_hooks'
import { createHash } from 'node:crypto'
import fs, {
  copyFile,
  mkdir,
  mkdtemp,
  readFile,
  realpath,
  rm,
  stat,
  symlink,
  writeFile,
} from 'node:fs/promises'
import { syncBuiltinESMExports } from 'node:module'
import { tmpdir } from 'node:os'
import { basename, dirname, join } from 'node:path'
import { setImmediate as nextTurn, setTimeout as delay } from 'node:timers/promises'
import { fileURLToPath, pathToFileURL } from 'node:url'
import { types } from 'node:util'
import { analyzeProject } from '../../packages/eslint-plugin-cordis/lib/analyzer/index.js'

const filename = 'grouped-observation-evidence.ts'
const app = new URL('../../examples/agent-harness/', import.meta.url)
const authored = await readFile(new URL(filename, app), 'utf8')
const awaitedClose = '} finally {\n              await owned.close()'
const closeOffset = authored.indexOf(awaitedClose)
assert.ok(closeOffset >= 0 && closeOffset === authored.lastIndexOf(awaitedClose))

function sourceLine(marker, start = 0) {
  const offset = authored.indexOf(marker, start)
  assert.ok(offset >= 0, marker)
  return authored.slice(0, offset).split('\n').length
}

const closeLine = sourceLine('await owned.close()', closeOffset)
const acquireOffset = authored.lastIndexOf('const index = await attempt.acquire({', closeOffset)
const factoryOffset = authored.indexOf('async function openIndex(')
assert.ok(acquireOffset >= 0 && acquireOffset < closeOffset)
assert.ok(factoryOffset >= 0 && factoryOffset < acquireOffset)
const indexRelease = {
  scopeCall: sourceLine('attempt.acquire({', acquireOffset),
  acquireEntry: sourceLine('async acquire(signal)', acquireOffset),
  releaseEntry: sourceLine('async release(owned)', acquireOffset),
  operation: sourceLine('async close()', factoryOffset),
  factory: sourceLine('async function openIndex('),
}
const mutateClose = (replacement) =>
  authored.replace(awaitedClose, awaitedClose.replace('await owned.close()', replacement))

async function stage(scratch, name, source, verdict, disposition) {
  const directory = join(scratch, name)
  await mkdir(directory)
  await symlink(
    fileURLToPath(new URL('../../node_modules', import.meta.url)),
    join(directory, 'node_modules'),
    'junction',
  )
  await writeFile(join(directory, 'package.json'), '{"type":"module"}')
  await writeFile(join(directory, filename), source)
  const domain = 'prompt-publication-domain.ts'
  await copyFile(new URL(domain, app), join(directory, domain))
  const project = join(directory, 'tsconfig.json')
  await writeFile(
    project,
    JSON.stringify({
      compilerOptions: {
        target: 'ES2022',
        module: 'NodeNext',
        moduleResolution: 'NodeNext',
        strict: true,
        noEmit: true,
        allowImportingTsExtensions: true,
      },
      include: ['*.ts'],
    }),
  )
  const path = join(directory, filename)
  const { obligations, diagnostics } = analyzeProject(project, { mode: 'effects' })
  const verdicts = obligations
    .filter(
      (row) => basename(row.file) === filename && row.line <= closeLine && row.endLine >= closeLine,
    )
    .map(({ phase, check, verdict }) => ({ phase, check, verdict }))
  assert.ok(verdicts.length > 0, 'The analyzer reports on the selected source region.')
  const releaseRows = obligations.filter(
    (row) =>
      row.check === 'resource-release-completion' &&
      basename(row.file) === filename &&
      row.evidence?.scopeCall?.line === indexRelease.scopeCall,
  )
  assert.equal(releaseRows.length, 1, 'One managed release-completion check for ' + name)
  const [release] = releaseRows
  assert.equal(release.evidence.kind, 'resource-release-completion')
  assert.equal(release.line, indexRelease.releaseEntry)
  assert.ok(release.endLine > closeLine, 'The obligation spans the driver release callback.')
  assert.equal(release.verdict, verdict)
  assert.equal(release.evidence.disposition, disposition)
  const { site, operation, boundary, scopeCall, acquireEntry, releaseEntry, factory, assumptions } =
    release.evidence
  assert.equal(acquireEntry.line, indexRelease.acquireEntry)
  assert.equal(releaseEntry.line, indexRelease.releaseEntry)
  if (verdict !== 'unknown') {
    assert.equal(release.conditionalOn, 'managed-release-admitted')
    assert.equal(site.line, closeLine)
    assert.equal(basename(operation.file), filename)
    assert.equal(operation.line, indexRelease.operation)
    assert.equal(factory.line, indexRelease.factory)
  }
  const diagnostic = diagnostics.find(
    (row) => basename(row.file) === filename && row.line === closeLine && row.category === 'refusal',
  )
  assert.equal(Boolean(diagnostic), verdict === 'refuted')
  return {
    path,
    obligation: release,
    verdicts,
    release: {
      verdict,
      disposition,
      conditionalOn: release.conditionalOn,
      site: site?.line,
      operation: operation?.line,
      factory: factory?.line,
      boundary: boundary?.line,
      scopeCall: scopeCall.line,
      acquireEntry: acquireEntry.line,
      releaseEntry: releaseEntry.line,
      assumptions,
      diagnostic: diagnostic && { code: diagnostic.code, line: diagnostic.line },
    },
  }
}

const tapName = 'cordis.verification.grouped-release'
const tapSymbol = Symbol.for(tapName)
const sha256 = (source) => createHash('sha256').update(source).digest('hex')

async function instrument(archivedPath, source, scenario) {
  const archived = await readFile(archivedPath)
  assert.equal(sha256(archived), source.sourceSha256)
  const { driver, site, receiver, member } = source.offsets
  for (const { start, end } of [driver, site, receiver, member]) {
    assert.ok(Number.isSafeInteger(start) && Number.isSafeInteger(end))
    assert.ok(0 <= start && start < end && end <= archived.length)
  }
  assert.ok(driver.start <= site.start && site.end <= driver.end)
  assert.ok(site.start <= receiver.start && receiver.end <= member.start && member.end <= site.end)
  const spelling = (span) => archived.subarray(span.start, span.end).toString('utf8')
  assert.equal(spelling(site), 'owned.close()')
  assert.equal(spelling(receiver), 'owned')
  assert.equal(spelling(member), 'close')
  const register = '__cordisGroupedRelease'
  const transformed = Buffer.concat([
    archived.subarray(0, driver.start),
    Buffer.from(register + '.driver('),
    archived.subarray(driver.start, site.start),
    Buffer.from(register + '.close(' + spelling(receiver) + ', "close")'),
    archived.subarray(site.end, driver.end),
    Buffer.from(')'),
    archived.subarray(driver.end),
  ]).toString('utf8')
  const bind = '  const route = runtime.bind(Routes)'
  assert.equal(transformed.split(bind).length, 2)
  const instrumented =
    `const ${register} = globalThis[Symbol.for(${JSON.stringify(tapName)})]\n` +
    transformed.replace(
      bind,
      `  ${register}.bind(runtime, capture, reactiveTrace, chronologicalTrace)\n${bind}`,
    )
  const path = join(dirname(archivedPath), scenario + '-instrumented.ts')
  await writeFile(path, instrumented)
  return { path, instrumentedSha256: sha256(instrumented) }
}

/** Records one driver's live object and Promise references. */
function releaseTap() {
  const ids = new WeakMap()
  const activeRelease = new AsyncLocalStorage()
  const activeClose = new AsyncLocalStorage()
  const timeline = []
  const positions = {}
  const identity = {}
  const outcome = {}
  const reasons = {}
  const observed = []
  let nextId = 0
  let runtime
  let capture
  let reactiveTrace
  let chronology
  let routeStartAt
  let traced = 0
  let driver
  let resource
  let operation
  let ticket
  let instance

  function reference(key, value) {
    assert.ok(value && ['function', 'object'].includes(typeof value), key)
    assert.equal(identity[key], undefined, key)
    if (!ids.has(value)) ids.set(value, nextId++)
    identity[key] = ids.get(value)
  }

  function refresh() {
    reactiveTrace.push(...runtime.takeReactiveTrace())
    while (traced < reactiveTrace.length) {
      timeline.push({ kind: 'trace', event: { kind: 'reactive', event: reactiveTrace[traced++] } })
    }
  }

  function mark(key) {
    refresh()
    assert.equal(positions[key], undefined, key)
    positions[key] = timeline.length
    timeline.push({ kind: 'observation', key })
  }

  function locate(key, matches, after = -1) {
    const found = timeline.flatMap((entry, index) =>
      index > after && entry.kind === 'trace' && matches(entry.event) ? [index] : [],
    )
    assert.equal(found.length, 1, key)
    positions[key] = found[0]
    return timeline[found[0]].event.event
  }

  function currentLease(action) {
    refresh()
    const row = timeline.at(-1)
    assert.equal(row.kind, 'trace')
    assert.equal(row.event.kind, 'reactive')
    assert.equal(row.event.event.kind, 'lease')
    assert.equal(row.event.event.action, action)
    const { watch, draft, ticket: ordinal } = row.event.event
    return { watch, draft, ordinal }
  }

  function observePromise(result, key, onValue) {
    assert.ok(types.isPromise(result), key)
    observed.push(
      Reflect.apply(Promise.prototype.then, result, [
        (value) => {
          outcome[key] = 'fulfilled'
          onValue?.(value)
          if (key !== 'acquire') mark(key === 'close' ? 'innerSettled' : 'wrapperSettled')
        },
        (reason) => {
          outcome[key] = 'rejected'
          reasons[key] = reason
          if (key !== 'acquire') mark(key === 'close' ? 'innerSettled' : 'wrapperSettled')
        },
      ]),
    )
    return result
  }

  const tap = {
    bind(subject, take, reactive, trace) {
      assert.equal(capture, undefined)
      runtime = subject
      capture = take
      reactiveTrace = reactive
      chronology = trace
    },
    driver(literal) {
      assert.equal(driver, undefined)
      driver = literal
      const { acquire, release } = literal
      reference('driver', literal)
      reference('acquireCallback', acquire)
      reference('releaseCallback', release)
      literal.acquire = function (signal) {
        assert.equal(this, driver)
        ticket = currentLease('start')
        mark('acquireStart')
        const result = Reflect.apply(acquire, this, [signal])
        reference('acquireResult', result)
        mark('acquireReturned')
        return observePromise(result, 'acquire', (value) => {
          resource = value
          operation = Object.getOwnPropertyDescriptor(value, 'close')?.value
          reference('resource', value)
          reference('operation', operation)
          mark('acquired')
        })
      }
      literal.release = function (value) {
        assert.equal(this, driver)
        assert.equal(value, resource)
        assert.deepEqual(currentLease('claim'), ticket)
        mark('releaseEntered')
        const result = activeRelease.run(value, () => Reflect.apply(release, this, [value]))
        reference('driverResult', result)
        mark('wrapperReturned')
        return observePromise(result, 'driver')
      }
      reference('registeredAcquire', literal.acquire)
      reference('registeredRelease', literal.release)
      return literal
    },
    close(receiver, member) {
      assert.equal(activeRelease.getStore(), receiver)
      assert.equal(receiver, resource)
      const close = receiver[member]
      assert.equal(close, operation)
      const result = activeClose.run(receiver, () => Reflect.apply(close, receiver, []))
      reference('closeResult', result)
      mark('innerProduced')
      return observePromise(result, 'close')
    },
    inRelease() {
      return activeRelease.getStore() === resource && resource !== undefined
    },
    unlink() {
      assert.equal(activeClose.getStore(), resource)
      mark('unlinkCompleted')
    },
    routeStart() {
      capture()
      routeStartAt = chronology.length
      const owner = chronology.find(
        (row) =>
          row.kind === 'reactive' &&
          row.event.kind === 'watch-group' &&
          row.event.watch === ticket.watch,
      )?.event.owner
      assert.ok(Number.isSafeInteger(owner))
      instance = runtime.inspect().instances.find((row) => row.generation === owner)?.instance
      assert.ok(Number.isSafeInteger(instance))
      mark('routeStarted')
    },
    hostMark(key) {
      // Chronological capture is deliberately kept out of managed callbacks.
      capture()
      mark(key)
    },
    disposal(result) {
      assert.ok(types.isPromise(result))
      reference('disposeResult', result)
    },
    async finish(detachClose, readError) {
      await waitFor(Promise.all(observed), 'observed Promise settlement')
      capture()
      refresh()
      assert.equal(outcome.acquire, 'fulfilled')
      assert.equal(outcome.close, 'fulfilled')
      assert.equal(outcome.driver, readError ? 'rejected' : 'fulfilled')
      if (readError) assert.equal(reasons.driver, readError)
      assert.equal(new Set(Object.values(identity)).size, 11)
      const { watch, draft, ordinal } = ticket
      assert.equal(ordinal, 1)
      const reactive = (row, kind) =>
        row.kind === 'reactive' && row.event.kind === kind && row.event.watch === watch
      const lease = (row, action, selected = ordinal) =>
        reactive(row, 'lease') &&
        row.event.draft === draft &&
        row.event.ticket === selected &&
        row.event.action === action
      const lifecycle = (row, kind) => row.kind === 'lifecycle' && row.event.kind === kind
      const { owner } = locate('watch', (row) => reactive(row, 'watch-group'))
      locate('acquiredReceipt', (row) => lease(row, 'acquired'))
      function chronologicalIndex(matches, after = -1) {
        const found = chronology.flatMap((row, index) => (index > after && matches(row) ? [index] : []))
        assert.equal(found.length, 1)
        return found[0]
      }
      const admittedAt = chronologicalIndex(
        (row) => lifecycle(row, 'call') && row.event.owner === owner,
        routeStartAt,
      )
      const { call: admitted } = chronology[admittedAt].event
      const laneAt = chronologicalIndex(
        (row) => row.kind === 'publication-declare' && row.watch === watch && row.provider === owner,
      )
      const { lane } = chronology[laneAt]
      const operationAt = chronologicalIndex(
        (row) =>
          lifecycle(row, 'invocation') &&
          row.event.call === admitted &&
          row.event.action.kind === 'call-start' &&
          row.event.action.provider[0] === lane &&
          row.event.action.provider[1] === owner,
      )
      const { call: observedLease } = locate(
        'retainedCall',
        (row) => reactive(row, 'call') && row.event.draft === draft,
        positions.routeStarted,
      )
      locate('retire', (row) => reactive(row, 'retire') && row.event.draft === draft)
      locate(
        'ack',
        (row) => reactive(row, 'ack') && row.event.draft === draft && row.event.call === observedLease,
      )
      const ackAt = chronologicalIndex((row) => lifecycle(row, 'ack') && row.event.call === admitted)
      locate('claim', (row) => lease(row, 'claim'))
      locate('providerAck', (row) => lease(row, readError ? 'leaked' : 'released'))
      locate('manifestClaim', (row) => lease(row, 'claim', ordinal - 1))
      locate('draftFinish', (row) => reactive(row, 'finish') && row.event.draft === draft)
      const ownerRemovedAt = chronologicalIndex(
        (row) => lifecycle(row, 'remove') && row.event.instance === instance,
      )
      const rawProviderAck = chronologicalIndex((row) => lease(row, readError ? 'leaked' : 'released'))
      assert.ok(admittedAt < operationAt && operationAt < ackAt && ackAt < ownerRemovedAt)
      assert.ok(rawProviderAck < ownerRemovedAt)
      const ordered = (...keys) =>
        keys.every((key, i) => i === 0 || positions[key] > positions[keys[i - 1]])
      assert.ok(
        ordered(
          'acquireStart',
          'acquireReturned',
          'acquired',
          'acquiredReceipt',
          'retainedCall',
          'admitted',
          'retire',
          'retiredWhileHeld',
          'ack',
          'claim',
          'releaseEntered',
        ),
      )
      assert.ok(
        ordered(
          'wrapperReturned',
          'wrapperSettled',
          'providerAck',
          'manifestClaim',
          'draftFinish',
          'ownerRemoved',
          'ownerDrained',
        ),
      )
      assert.ok(ordered('admitted', 'routeAck', 'ownerDrained'))
      assert.ok(ordered('releaseEntered', 'innerProduced', 'unlinkCompleted', 'innerSettled'))
      assert.ok(
        detachClose
          ? ordered('wrapperSettled', 'ownerDrained', 'unlinkCompleted')
          : ordered('innerSettled', 'wrapperSettled', 'ownerDrained'),
      )
      return {
        timeline,
        chronological: chronology.slice(),
        route: {
          owner,
          admitted,
          watch,
          draft,
          lease: observedLease,
          chronological: {
            admitted: admittedAt,
            operation: operationAt,
            ack: ackAt,
            ownerRemoved: ownerRemovedAt,
          },
        },
        ticket: { ...ticket, claim: positions.claim },
        identity,
        outcome: { close: outcome.close, driver: outcome.driver },
        positions,
      }
    },
    mark,
  }
  return tap
}

async function waitFor(promise, step) {
  const timer = new AbortController()
  try {
    return await Promise.race([
      promise,
      delay(10_000, undefined, { signal: timer.signal }).then(() => assert.fail(step + ' timed out')),
    ])
  } finally {
    timer.abort()
  }
}

async function observe(path, { rejectRead = false, detachClose = false, tap } = {}) {
  const open = fs.open
  const unlink = fs.unlink
  const manifests = new Map()
  const readEntered = Promise.withResolvers()
  const readPermit = Promise.withResolvers()
  const unlinkEntered = Promise.withResolvers()
  const unlinkPermit = Promise.withResolvers()
  const removed = Promise.withResolvers()
  const readError = new Error('controlled rejection of the selected manifest read')
  let selected
  let indexPath
  let witness
  let receipt

  if (tap) {
    assert.equal(Object.hasOwn(globalThis, tapSymbol), false)
    Object.defineProperty(globalThis, tapSymbol, { value: tap, configurable: true })
  }

  fs.open = async (file, ...args) => {
    const handle = await open(file, ...args)
    if (String(file).endsWith('-manifest.json')) {
      manifests.set(String(file), handle)
      const read = handle.read.bind(handle)
      handle.read = async (...params) => {
        if (handle === selected && (!tap || tap.inRelease())) {
          readEntered.resolve()
          await readPermit.promise
          if (rejectRead) throw readError
        }
        return read(...params)
      }
    }
    return handle
  }
  fs.unlink = async (file, ...args) => {
    if (String(file) !== indexPath) return unlink(file, ...args)
    unlinkEntered.resolve()
    await unlinkPermit.promise
    await unlink(file, ...args)
    tap?.unlink()
    removed.resolve()
  }
  syncBuiltinESMExports()

  try {
    const { withGroupedPrompt } = await import(pathToFileURL(path))
    const { readGate } = tap
      ? await import(new URL('./prompt-publication-domain.ts', pathToFileURL(path)))
      : {}
    // The authored harness runs HTTP on loopback and checks cleanup when it closes.
    await withGroupedPrompt(
      false,
      async (application) => {
        const { grouped, publisher, runtime, workspace } = application
        assert.equal((await grouped.get()).status, 200)
        const index = 'prompt-0'
        const manifest = index + '-manifest'
        const manifestPath = join(workspace.directory, manifest + '.json')
        selected = manifests.get(manifestPath)
        assert.ok(selected && selected.fd >= 0)
        const descriptor = selected.fd
        indexPath = join(workspace.directory, index + '.sqlite')
        const closes = () =>
          workspace.actions
            .filter(([action, label]) => action === 'close' && (label === index || label === manifest))
            .map(([, label]) => label)
        const gate = readGate?.()
        if (gate) tap.routeStart()
        const held = gate && grouped.hold(gate)
        let dispose
        let retired = false
        try {
          if (gate) {
            await waitFor(gate.entered.promise, 'held route admission')
            tap.hostMark('admitted')
          }
          const retirement = application.dispose(publisher)
          tap?.disposal(retirement)
          dispose = retirement.then(() => {
            retired = true
            tap?.hostMark('ownerRemoved')
            tap?.hostMark('ownerDrained')
          })
          if (gate) {
            assert.deepEqual(await grouped.get(), { status: 404 })
            assert.equal(retired, false)
            tap.hostMark('retiredWhileHeld')
            gate.resume.resolve()
            assert.equal((await waitFor(held, 'held route reply')).status, 200)
            tap.hostMark('routeAck')
          }
          await waitFor(readEntered.promise, 'manifest read entry')
          assert.equal(retired, false)
          assert.equal(selected.fd, descriptor)
          assert.deepEqual(closes(), [])
          assert.deepEqual(await grouped.get(), { status: 404 })

          readPermit.resolve()
          await waitFor(unlinkEntered.promise, 'index unlink entry')
          if (detachClose) await waitFor(dispose, 'detached retirement')
          else await nextTurn()
          assert.ok((await stat(indexPath)).isFile())

          const beforeIndexUnlink = {
            retired,
            manifestClosed: selected.fd === -1,
            indexFilePresent: true,
            closeOrder: closes(),
          }
          assert.equal(retired, detachClose)
          assert.equal(selected.fd, detachClose ? -1 : descriptor)
          assert.deepEqual(beforeIndexUnlink.closeOrder, detachClose ? [manifest] : [])

          unlinkPermit.resolve()
          await waitFor(removed.promise, 'index unlink completion')
          await waitFor(dispose, 'retirement completion')
          await nextTurn()
          const closeOrder = closes()
          assert.deepEqual(closeOrder, detachClose ? [manifest, index] : [index, manifest])
          assert.equal(selected.fd, -1)
          await assert.rejects(stat(indexPath), { code: 'ENOENT' })
          await assert.rejects(stat(manifestPath), { code: 'ENOENT' })
          const failures = runtime.inspect().cleanupFailures
          assert.equal(failures.length, Number(rejectRead))
          if (rejectRead) assert.equal(failures[0].error, readError)
          if (tap) receipt = await tap.finish(detachClose, rejectRead ? readError : undefined)
          witness = { beforeIndexUnlink, closeOrder, cleanupFailures: failures.length }
          return {}
        } finally {
          gate?.resume.resolve()
          readPermit.resolve()
          unlinkPermit.resolve()
          if (dispose) await waitFor(dispose, 'retirement cleanup')
          if (held) await held.catch(() => {})
        }
      },
      { dependentManifest: true },
    )
    assert.equal(rejectRead, false)
  } catch (error) {
    if (
      !rejectRead ||
      !witness ||
      error.code !== 'ERR_ASSERTION' ||
      error.actual?.[0]?.error !== readError
    ) {
      throw error
    }
  } finally {
    fs.open = open
    fs.unlink = unlink
    syncBuiltinESMExports()
    if (tap) delete globalThis[tapSymbol]
  }
  return tap ? { physical: witness, ...receipt } : witness
}

async function standardInputs(scratch) {
  return {
    original: await stage(scratch, 'original', authored, 'verified', 'joined'),
    control: await stage(scratch, 'detached', mutateClose('void owned.close()'), 'refuted', 'detached'),
  }
}

/** Verification-only. The archived static input and instrumented runtime source stay distinct. */
export async function collectGroupedReleaseEvidence(authenticate) {
  const scratch = await mkdtemp(join(tmpdir(), 'cordis-grouped-release-'))
  try {
    const { original, control } = await standardInputs(scratch)
    const sources = {
      authored: await authenticate(original.path, original.obligation),
      detached: await authenticate(control.path, control.obligation),
    }
    const results = []
    for (const scenario of ['fulfilled-read', 'rejected-read', 'detached-close']) {
      const detachClose = scenario === 'detached-close'
      const rejectRead = scenario === 'rejected-read'
      const source = detachClose ? sources.detached : sources.authored
      const archived = detachClose ? control.path : original.path
      const { path, instrumentedSha256 } = await instrument(archived, source, scenario)
      const observation = await observe(path, { rejectRead, detachClose, tap: releaseTap() })
      results.push({ scenario, source, instrumentedSha256, observation })
    }
    return results
  } finally {
    await rm(scratch, { recursive: true, force: true })
  }
}

async function run(scratch) {
  const { original, control } = await standardInputs(scratch)
  // Both controls can skip the owned release, so only their source is analyzed.
  const wrongReceiver = await stage(
    scratch,
    'wrong-receiver',
    mutateClose('await manifest!.close()'),
    'unknown',
    'unresolved',
  )
  const conditional = await stage(
    scratch,
    'conditional',
    mutateClose('if (manifest) await owned.close()'),
    'unknown',
    'unresolved',
  )
  console.log(
    JSON.stringify(
      {
        source: filename + ':' + closeLine,
        control: 'await owned.close() -> void owned.close()',
        runtime: {
          fulfilledRead: await observe(original.path),
          rejectedRead: await observe(original.path, { rejectRead: true }),
          detachedClose: await observe(control.path, { detachClose: true }),
        },
        staticVerdicts: {
          authored: original.verdicts,
          detachedClose: control.verdicts,
          wrongReceiver: wrongReceiver.verdicts,
          conditionalClose: conditional.verdicts,
        },
        releaseCompletion: {
          authored: original.release,
          detachedClose: control.release,
          wrongReceiver: wrongReceiver.release,
          conditionalClose: conditional.release,
        },
      },
      null,
      2,
    ),
  )
}

if (
  process.argv[1] &&
  (await realpath(process.argv[1]).catch(() => undefined)) === fileURLToPath(import.meta.url)
) {
  const scratch = await mkdtemp(join(tmpdir(), 'cordis-grouped-cleanup-'))
  try {
    await run(scratch)
  } finally {
    await rm(scratch, { recursive: true, force: true })
  }
}
