import assert from 'node:assert/strict'
import { execFileSync } from 'node:child_process'
import { createHash } from 'node:crypto'
import { existsSync, fstatSync, readFileSync, realpathSync } from 'node:fs'
import { mkdtemp, rm, stat, writeFile } from 'node:fs/promises'
import { Session } from 'node:inspector'
import { createRequire, stripTypeScriptTypes } from 'node:module'
import { tmpdir } from 'node:os'
import { dirname, join, relative, resolve } from 'node:path'
import { fileURLToPath, pathToFileURL } from 'node:url'

const root = realpathSync(fileURLToPath(new URL('../../', import.meta.url)))
const script = fileURLToPath(import.meta.url)
const appFile = 'examples/agent-harness/app.ts'
const domainFile = 'examples/agent-harness/domain.ts'
const require = createRequire(import.meta.url)
const engine = dirname(require.resolve('cordis-safe'))
const engineFile = relative(root, realpathSync(join(engine, 'effects/runtime.js')))
const invocationFile = relative(root, realpathSync(join(engine, 'effects/invocation.js')))
const observedFiles = [appFile, domainFile, engineFile, invocationFile]
const resourceKinds = new Set(['reserve', 'refused', 'acquired', 'claim', 'released', 'leaked'])
const recordedKinds = new Set([...resourceKinds, 'signal'])
const roles = ['failed', 'blue', 'green', 'cancelled']
const sha = (text) => createHash('sha256').update(text).digest('hex')

function one(rows, predicate, reason) {
  const matches = rows.filter(predicate)
  assert.equal(matches.length, 1, reason)
  return matches[0]
}

function order(rows, events, reason) {
  const indices = events.map((event) => rows.indexOf(event))
  assert.ok(
    indices.every((index, i) => index >= 0 && (!i || index > indices[i - 1])),
    reason,
  )
  return indices
}

function point(file, text, anchor, token = anchor) {
  const before = text.indexOf(anchor)
  assert.ok(before >= 0 && before === text.lastIndexOf(anchor), anchor)
  assert.ok(anchor.includes(token), token)
  const offset = before + anchor.indexOf(token)
  const prefix = text.slice(0, offset).split('\n')
  return { file, line: prefix.length, column: prefix.at(-1).length + 1 }
}

function samePhysicalFile(fd, identity) {
  try {
    const object = fstatSync(fd, { bigint: true })
    return object.dev === identity.dev && object.ino === identity.ino
  } catch (error) {
    if (error.code === 'EBADF') return false
    throw error
  }
}

const markers = [
  ['driver', appFile, 'return fileLease(config, tool, job, signal)', 'fileLease', 'job.session'],
  ['driver-release', appFile, 'lease.close()', 'lease.close', 'lease'],
  ['business', appFile, 'return executeTool(tool, job, file.read)', 'executeTool', 'job.session'],
  [
    'engine-lease',
    invocationFile,
    "trace?.emit({ kind: 'acquired', ticket });",
    'trace?.emit',
    'value',
  ],
  ['open', domainFile, "config.actions.push('open:' + id)", 'config.actions', '({id,fd:file.fd})'],
  [
    'compensate-start',
    domainFile,
    'try {\n      await file.close()',
    'file.close',
    '({id,fd:file.fd})',
  ],
  [
    'compensated',
    domainFile,
    'throw cause\n  }\n  return {\n    async read(limit)',
    'throw cause',
    '({id,fd:file.fd})',
  ],
  ['transfer', domainFile, 'return {\n    async read(limit)', 'return', '({id,fd:file.fd})'],
  [
    'close-start',
    domainFile,
    'async close() {\n      await file.close()',
    'file.close',
    '({id,fd:file.fd})',
  ],
  ['closed', domainFile, "config.actions.push('close:' + id)", 'config.actions', '({id,fd:file.fd})'],
  [
    'receipt',
    engineFile,
    'emit: (action, authority) => lifecycle.invocation(call, action, authority)',
    'lifecycle.invocation',
    '({kind:"invocation",call,action})',
  ],
]

async function observeAgentFiles(identities, run) {
  const inputs = new Map(
    observedFiles.map((file) => {
      const local = resolve(root, file)
      const text = readFileSync(local, 'utf8')
      const url = pathToFileURL(realpathSync(local)).href
      const expected = file.endsWith('.ts') ? stripTypeScriptTypes(text, { mode: 'strip' }) : text
      assert.deepEqual(
        expected.split('\n').map((line) => line.length),
        text.split('\n').map((line) => line.length),
      )
      return [file, { file, text, url, expected }]
    }),
  )
  const session = new Session()
  const scripts = new Map()
  const breaks = new Map()
  const events = []
  const files = new Map()
  const fileObjects = []
  const leaseObjects = []
  const objectGroup = 'cordis-agent-file-lifetime'
  let problem
  const remember = (error) => {
    problem ??= error
  }
  const post = (method, params = {}) =>
    new Promise((ok, fail) =>
      session.post(method, params, (error, value) => (error ? fail(error) : ok(value))),
    )

  // A same-thread debugger must inspect a paused frame and resume within its event callback.
  function pausedCommand(method, params) {
    let completed = false
    let response
    session.post(method, params, (error, value) => {
      completed = true
      if (error) remember(error)
      response = value
    })
    assert.ok(completed, `Expected synchronous inspector command ${method}.`)
    if (problem) throw problem
    assert.ok(!response.exceptionDetails, method)
    return response.result
  }
  function objectNumber(objects, objectId) {
    assert.ok(objectId, 'Expected a live JavaScript object reference.')
    for (const [index, known] of objects.entries()) {
      const equal = pausedCommand('Runtime.callFunctionOn', {
        objectId: known,
        functionDeclaration: 'function(other) { return this === other }',
        arguments: [{ objectId }],
        throwOnSideEffect: true,
        silent: true,
        returnByValue: true,
      })
      assert.equal(equal.type, 'boolean')
      if (equal.value) return index + 1
    }
    objects.push(objectId)
    return objects.length
  }

  session.on('Debugger.scriptParsed', ({ params }) => {
    const input = [...inputs.values()].find(({ url }) => url === params.url)
    if (input) scripts.set(params.scriptId, input)
  })
  session.on('Debugger.paused', ({ params: { hitBreakpoints, callFrames } }) => {
    try {
      assert.equal(hitBreakpoints.length, 1)
      const spec = breaks.get(hitBreakpoints[0])
      const [frame] = callFrames
      assert.ok(spec)
      assert.equal(scripts.get(frame.location.scriptId)?.file, spec.file)
      assert.equal(frame.location.lineNumber + 1, spec.line)
      const at = {
        file: spec.file,
        line: frame.location.lineNumber + 1,
        column: frame.location.columnNumber + 1,
      }
      const evalFrame = (expression, returnByValue = true) =>
        pausedCommand('Debugger.evaluateOnCallFrame', {
          callFrameId: frame.callFrameId,
          expression,
          throwOnSideEffect: true,
          silent: true,
          returnByValue,
          objectGroup,
        })
      if (spec.kind === 'receipt') {
        const receipt = evalFrame(spec.expression).value
        assert.ok(recordedKinds.has(receipt.action.kind))
        events.push({ kind: spec.kind, receipt })
      } else if (spec.kind === 'driver' || spec.kind === 'business') {
        const role = evalFrame(spec.expression).value
        assert.ok(roles.includes(role))
        events.push({ kind: spec.kind, at, role })
      } else if (spec.kind === 'engine-lease' || spec.kind === 'driver-release') {
        const leaseObject = objectNumber(leaseObjects, evalFrame(spec.expression, false).objectId)
        const ticket = spec.kind === 'engine-lease' ? evalFrame('ticket').value : undefined
        events.push({ kind: spec.kind, at, leaseObject, ...(ticket !== undefined && { ticket }) })
      } else {
        const { id, fd } = evalFrame(spec.expression).value
        const role = id.split(':', 1)[0]
        assert.ok(identities.has(role))
        if (spec.kind === 'open') {
          assert.ok(!files.has(role))
          files.set(role, { ordinal: files.size + 1, fd })
        }
        const file = files.get(role)
        assert.ok(file)
        const open = samePhysicalFile(file.fd, identities.get(role))
        const afterClose = spec.kind === 'compensated' || spec.kind === 'closed'
        assert.equal(fd, afterClose ? -1 : file.fd)
        assert.equal(open, !afterClose, 'The selected physical descriptor changed unexpectedly.')
        const fileObject = objectNumber(fileObjects, evalFrame('file', false).objectId)
        const leaseObject = ['close-start', 'closed'].includes(spec.kind)
          ? objectNumber(leaseObjects, evalFrame('this', false).objectId)
          : undefined
        events.push({
          kind: spec.kind,
          at,
          role,
          ordinal: file.ordinal,
          fileObject,
          open,
          ...(leaseObject !== undefined && { leaseObject }),
        })
      }
    } catch (failure) {
      remember(failure)
    } finally {
      session.post('Debugger.resume', (error) => {
        if (error) remember(error)
      })
    }
  })

  session.connect()
  try {
    await post('Debugger.enable')
    const locations = {}
    for (const [kind, file, anchor, token, expression] of markers) {
      const { text, url } = inputs.get(file)
      const at = point(file, text, anchor, token)
      locations[kind] = at
      const installed = await post('Debugger.setBreakpointByUrl', {
        url,
        lineNumber: at.line - 1,
        columnNumber: at.column - 1,
        ...(kind === 'receipt' && {
          condition: `(${JSON.stringify([...recordedKinds])}).includes(action.kind)`,
        }),
      })
      assert.deepEqual(installed.locations, [], 'The observer uses a fresh, unloaded Node process.')
      breaks.set(installed.breakpointId, { kind, expression, ...at })
    }
    const result = await run(
      (role) => {
        if (problem) throw problem
        const file = files.get(role)
        return file && samePhysicalFile(file.fd, identities.get(role))
      },
      (point, open, settled) => events.push({ kind: 'host', point, open, settled }),
    )
    if (problem) throw problem
    assert.equal(scripts.size, inputs.size)
    for (const [scriptId, { url, expected }] of scripts) {
      const { scriptSource } = await post('Debugger.getScriptSource', { scriptId })
      assert.ok(scriptSource === expected || scriptSource === expected + '\n\n//# sourceURL=' + url)
    }
    await post('Runtime.releaseObjectGroup', { objectGroup })
    return {
      ...result,
      events,
      locations,
      sourceDigests: Object.fromEntries([...inputs].map(([file, { text }]) => [file, sha(text)])),
    }
  } finally {
    session.disconnect()
  }
}

async function runFixture() {
  const workspace = await mkdtemp(join(tmpdir(), 'cordis-agent-file-lifetime-'))
  try {
    const filesystem = realpathSync(workspace)
    const identities = new Map()
    for (const role of roles) {
      const path = join(filesystem, role + '.txt')
      await writeFile(path, role + ' actual workspace bytes')
      identities.set(role, await stat(path, { bigint: true }))
    }
    assert.equal(new Set([...identities.values()].map(({ ino }) => ino)).size, roles.length)
    return await observeAgentFiles(identities, async (physicalOpen, checkpoint) => {
      const { Client, createManagedHarness } = await import(pathToFileURL(resolve(root, appFile)))
      const { reader } = await import(pathToFileURL(resolve(root, domainFile)))
      const replacement = { ...reader, priority: 2, module: 'reader-green' }
      const actions = []
      const refusal = new Error('prepared file audit refused')
      const controller = new AbortController()
      const cancellation = new Error('cancelled after the source returns its file lease')
      let requestSettled = false
      const observeCancellation = (point) =>
        checkpoint(point, physicalOpen('cancelled'), requestSettled)
      actions.push = (...events) => {
        if (events.includes('open:failed:' + reader.module)) {
          assert.equal(physicalOpen('failed'), true)
          throw refusal
        }
        if (events.includes('open:cancelled:' + replacement.module)) {
          // Native setup returns normally before this queued host cancellation runs. The
          // invocation's awaited acquire resumes afterward and still owns the returned value.
          queueMicrotask(() => {
            observeCancellation('sending-abort')
            controller.abort(cancellation)
            queueMicrotask(() => observeCancellation('awaiting-close'))
          })
        }
        if (events.includes('close:cancelled:' + replacement.module))
          observeCancellation('close-fulfilled')
        return Array.prototype.push.apply(actions, events)
      }
      const harness = await createManagedHarness(
        { filesystem, database: ':memory:', actions },
        { traceLifecycle: true },
      )
      const blue = { entered: Promise.withResolvers(), release: Promise.withResolvers() }
      const green = { entered: Promise.withResolvers(), release: Promise.withResolvers() }
      const gates = [blue.release, green.release]
      const pending = []
      const teardown = []
      try {
        teardown.push(await harness.rule('read', { allow: true, byteLimit: 1024 }, 1))
        const removeBlue = await harness.mount(reader)
        teardown.push(removeBlue)
        await assert.rejects(harness.run('failed', 'read failed.txt'), (error) => error === refusal)
        assert.equal(physicalOpen('failed'), false)

        function start(role, gate) {
          const result = harness.run(role, `read ${role}.txt`, {
            entered: gate.entered,
            resume: gate.release.promise,
          })
          pending.push(result)
          return result
        }
        const blueResult = start('blue', blue)
        assert.equal(await Promise.race([blue.entered.promise, blueResult]), reader.module)
        assert.equal(physicalOpen('blue'), true)
        teardown.push(await harness.mount(replacement))
        let oldRetired = false
        const retiring = removeBlue().then(() => {
          oldRetired = true
        })
        pending.push(retiring)
        const greenResult = start('green', green)
        assert.equal(await Promise.race([green.entered.promise, greenResult]), replacement.module)
        assert.deepEqual([physicalOpen('blue'), physicalOpen('green'), oldRetired], [true, true, false])
        green.release.resolve()
        assert.deepEqual(await greenResult, {
          kind: 'done',
          module: replacement.module,
          output: 'green actual workspace bytes',
        })
        assert.deepEqual(
          [physicalOpen('blue'), physicalOpen('green'), oldRetired],
          [true, false, false],
        )
        blue.release.resolve()
        assert.deepEqual(await blueResult, {
          kind: 'done',
          module: reader.module,
          output: 'blue actual workspace bytes',
        })
        await retiring
        assert.equal(physicalOpen('blue'), false)

        const cancelled = harness.runtime.bind(Client, { signal: controller.signal }).run({
          session: 'cancelled',
          prompt: 'read cancelled.txt',
        })
        pending.push(cancelled)
        void cancelled.then(
          () => {
            requestSettled = true
          },
          () => {
            requestSettled = true
          },
        )
        await assert.rejects(cancelled, (error) => error === cancellation)
        observeCancellation('request-settled')
        assert.deepEqual(await harness.history('cancelled'), [])
        assert.deepEqual(
          actions.filter((action) => /^(open|close):/.test(action)),
          [
            'open:blue:' + reader.module,
            'open:green:' + replacement.module,
            'close:green:' + replacement.module,
            'close:blue:' + reader.module,
            'open:cancelled:' + replacement.module,
            'close:cancelled:' + replacement.module,
          ],
        )
      } finally {
        gates.forEach((gate) => gate.resolve())
        await Promise.allSettled(pending)
        try {
          for (const close of teardown.reverse()) await close()
        } finally {
          await harness.close()
        }
      }
      return { trace: harness.trace() }
    })
  } finally {
    await rm(workspace, { recursive: true, force: true })
  }
}

export function runAgentFileLifetimeEvidence() {
  return JSON.parse(
    execFileSync(process.execPath, [script], {
      cwd: root,
      encoding: 'utf8',
      timeout: 20000,
      maxBuffer: 16 * 1024 * 1024,
    }),
  )
}

if (process.argv[1] && existsSync(process.argv[1]) && realpathSync(process.argv[1]) === script) {
  const observed = await runFixture()
  process.stdout.write(
    JSON.stringify({ ...observed, profileDigest: sourceProfile().profileDigest }) + '\n',
  )
}

function sourceProfile() {
  const fields = observedFiles
  const texts = Object.fromEntries(
    fields.map((file) => [file, readFileSync(resolve(root, file), 'utf8')]),
  )
  const sourceDigests = Object.fromEntries(fields.map((file) => [file, sha(texts[file])]))
  const locations = Object.fromEntries(
    markers.map(([kind, file, anchor, token]) => [kind, point(file, texts[file], anchor, token)]),
  )
  const app = (anchor, token) => point(appFile, texts[appFile], anchor, token)
  const domain = (anchor, token) => point(domainFile, texts[domainFile], anchor, token)
  const source = {
    scopeCall: app('const file = await scope.acquire(InputFile, {', 'scope.acquire'),
    acquireCall: locations.driver,
    releaseCall: locations['driver-release'],
    acquisition: domain("const file: FileHandle = await open(candidate, 'r')", 'open'),
    protectedSetup: domain("try {\n    config.actions.push('open:' + id)", 'try'),
    compensation: locations['compensate-start'],
    transfer: locations.transfer,
    release: locations['close-start'],
  }
  const profile = 'cordis-agent-file-handoff-v3'
  const profileDigest = sha(JSON.stringify({ profile, sourceDigests, source, locations }))
  return { profile, profileDigest, sourceDigests, source, locations }
}

export function validateAgentFileLifetime({ trace, events, locations, sourceDigests, profileDigest }) {
  const profile = sourceProfile()
  assert.deepEqual(sourceDigests, profile.sourceDigests)
  assert.deepEqual(locations, profile.locations)
  assert.equal(profileDigest, profile.profileDigest)
  const observedReceipts = trace.filter(
    (event) => event.kind === 'invocation' && recordedKinds.has(event.action.kind),
  )
  const recordedRows = events.filter((event) => event.kind === 'receipt')
  const traceResources = observedReceipts.filter(({ action }) => resourceKinds.has(action.kind))
  const receiptRows = recordedRows.filter(({ receipt }) => resourceKinds.has(receipt.action.kind))
  assert.deepEqual(
    recordedRows.map(({ receipt }) => receipt),
    observedReceipts,
    'Observer must match the exact raw invocation receipts.',
  )
  const tokens = {
    driver: 'fileLease',
    'driver-release': 'lease.close',
    'engine-lease': 'trace?.emit',
    business: 'executeTool',
    open: 'config.actions.push',
    'compensate-start': 'file.close',
    compensated: 'throw cause',
    transfer: 'return',
    'close-start': 'file.close',
    closed: 'config.actions.push',
  }
  for (const event of events) {
    if (event.kind === 'receipt' || event.kind === 'host') continue
    const expected = locations[event.kind]
    assert.equal(event.at.file, expected.file)
    assert.equal(event.at.line, expected.line)
    assert.ok(
      event.at.column >= expected.column &&
        event.at.column < expected.column + tokens[event.kind].length,
    )
  }
  function classAt(row, stage) {
    return one(events, (event) => event.kind === stage && event.role === row, `${stage} for ${row}`)
  }
  function coordinate(call) {
    const selected = one(
      trace,
      (event) => event.kind === 'select' && event.request === call.request,
      'Selected route',
    )
    const route = one(
      trace,
      (event) => event.kind === 'route' && event.request === call.request,
      'Actual callback route',
    )
    assert.equal(route.mode, 'selection')
    assert.equal(route.generation, call.registry)
    assert.deepEqual(selected.registrations, [call.registration])
    assert.deepEqual(call.pins, [call.owner, call.registry])
    const owned = one(
      trace,
      (event) =>
        event.kind === 'own' && event.generation === call.owner && event.token === call.registration,
      'Exact selected registration',
    )
    assert.deepEqual(owned.binding, [route.service, route.generation])
    assert.equal(owned.position, selected.position)
    const began = one(
      trace,
      (event) => event.kind === 'begin' && event.generation === call.owner,
      'Epoch of selected owner',
    )
    const instance = one(
      trace,
      (event) => event.kind === 'root' && event.instance === began.instance,
      'Selected epoch placement',
    )
    const declaration = one(
      trace,
      (event) => event.kind === 'declare' && event.component === instance.component,
      'Selected component declaration',
    )
    order(trace, [owned, route, selected, call], 'Ownership and route must precede the invocation.')
    return { route, owned, declaration }
  }
  function roleCapture(role) {
    const driver = classAt(role, 'driver')
    const reservation = events[events.indexOf(driver) - 1]
    assert.equal(reservation.kind, 'receipt')
    assert.equal(reservation.receipt.action.kind, 'reserve')
    const {
      call: callId,
      action: { ticket, resource },
    } = reservation.receipt
    const call = one(
      trace,
      (event) => event.kind === 'call' && event.call === callId,
      'Physical owner of exact reserve',
    )
    const { declaration } = coordinate(call)
    assert.deepEqual(declaration.resources, [resource])
    const ack = one(
      trace,
      (event) => event.kind === 'ack' && event.call === call.call,
      'Selected outer Ack',
    )
    const scoped = receiptRows.filter(({ receipt }) => receipt.call === callId)
    assert.ok(
      scoped.every(({ receipt }) => receipt.action.ticket === ticket),
      'Target must retain one exact ticket.',
    )
    const actualWord = scoped.map(({ receipt }) => receipt.action.kind)
    const expectedWord =
      role === 'failed' ? ['reserve', 'refused'] : ['reserve', 'acquired', 'claim', 'released']
    assert.deepEqual(actualWord, expectedWord)
    const [reserve, acquiredOrRefused, claim, released] = scoped
    const signals = recordedRows.filter(
      ({ receipt }) => receipt.call === callId && receipt.action.kind === 'signal',
    )
    assert.equal(signals.length, Number(role === 'cancelled'))
    const [signal] = signals
    const business = events.filter((event) => event.kind === 'business' && event.role === role)
    const serves = role === 'blue' || role === 'green'
    assert.equal(business.length, Number(serves))
    const open = classAt(role, 'open')
    assert.equal(open.open, true)
    assert.ok(Number.isInteger(open.fileObject) && open.fileObject > 0)
    let leaseObject
    function handle(stage, pending) {
      const event = classAt(role, stage)
      assert.equal(event.ordinal, open.ordinal, 'Physical FileHandle differs from selected open.')
      assert.equal(
        event.fileObject,
        open.fileObject,
        'JavaScript FileHandle differs from selected open.',
      )
      assert.equal(event.open, pending)
      return event
    }
    if (role === 'failed') {
      const beginClose = handle('compensate-start', true)
      const complete = handle('compensated', false)
      order(
        events,
        [reserve, driver, open, beginClose, complete, acquiredOrRefused],
        'Pre-handoff close must fulfill before Refused.',
      )
      assert.ok(
        !events.some(
          (event) => event.role === role && ['transfer', 'close-start', 'closed'].includes(event.kind),
        ),
      )
    } else {
      const transfer = handle('transfer', true)
      const installed = events[events.indexOf(acquiredOrRefused) - 1]
      assert.equal(installed.kind, 'engine-lease')
      assert.equal(installed.ticket, ticket)
      leaseObject = installed.leaseObject
      assert.ok(Number.isInteger(leaseObject) && leaseObject > 0)
      assert.equal(
        claim.receipt.action.reason,
        signal ? 'signal' : 'body',
        'Cleanup must retain the reason for this invocation exit.',
      )
      const releaseCall = events[events.indexOf(claim) + 1]
      assert.equal(releaseCall.kind, 'driver-release')
      const beginClose = handle('close-start', true)
      const complete = handle('closed', false)
      for (const stage of [releaseCall, beginClose, complete]) {
        assert.equal(stage.leaseObject, leaseObject, 'Release receiver differs from installed lease.')
      }
      order(
        events,
        [
          reserve,
          driver,
          open,
          transfer,
          ...(signal ? [signal] : []),
          installed,
          acquiredOrRefused,
          ...business,
          claim,
          releaseCall,
          beginClose,
          complete,
          released,
        ],
        'Physical close must fulfill before the managed Released receipt.',
      )
      assert.ok(
        !events.some(
          (event) => event.role === role && ['compensate-start', 'compensated'].includes(event.kind),
        ),
      )
      if (signal) {
        assert.equal(events.filter((event) => event.kind === 'host').length, 4)
        const host = (point, settled) => {
          const event = one(events, (event) => event.kind === 'host' && event.point === point, point)
          assert.equal(event.settled, settled)
          return event
        }
        const sending = host('sending-abort', false)
        const waiting = host('awaiting-close', false)
        const fulfilled = host('close-fulfilled', false)
        const settled = host('request-settled', true)
        assert.deepEqual([sending.open, fulfilled.open, settled.open], [true, false, false])
        order(
          events,
          [transfer, sending, signal, waiting, complete, fulfilled, released, settled],
          'Cancellation must wait for the transferred native handle to close.',
        )
      }
    }
    const raw = scoped.map(({ receipt }) =>
      one(
        traceResources,
        (event) => event.call === callId && event.action.kind === receipt.action.kind,
        'Exact raw stage',
      ),
    )
    const rawSignal =
      signal &&
      one(
        observedReceipts,
        (event) => event.call === callId && event.action.kind === 'signal',
        'Raw cancellation of the exact acquisition owner',
      )
    const offsets = order(
      trace,
      [call, raw[0], ...(rawSignal ? [rawSignal] : []), ...raw.slice(1), ack],
      'The selected Ack must follow all resource outcomes.',
    )
    return {
      role,
      call,
      ticket,
      resource,
      ordinal: open.ordinal,
      fileObject: open.fileObject,
      ...(leaseObject !== undefined && { leaseObject }),
      ...(rawSignal && { signal: rawSignal }),
      raw,
      ack,
      offsets,
    }
  }
  const targets = roles.map(roleCapture)
  const [failed, blue, green, cancelled] = targets
  assert.equal(new Set(targets.map(({ call }) => call.call)).size, roles.length)
  assert.equal(new Set(targets.map(({ ordinal }) => ordinal)).size, roles.length)
  assert.equal(new Set(targets.map(({ fileObject }) => fileObject)).size, roles.length)
  assert.equal(new Set([blue, green, cancelled].map(({ leaseObject }) => leaseObject)).size, 3)
  assert.equal(events.filter(({ kind }) => kind === 'engine-lease').length, 3)
  assert.equal(cancelled.call.owner, green.call.owner)
  assert.equal(cancelled.call.registration, green.call.registration)
  assert.equal(cancelled.ticket, green.ticket)
  assert.equal(failed.call.owner, blue.call.owner)
  assert.notEqual(blue.call.owner, green.call.owner)
  assert.equal(blue.ticket, green.ticket)
  const closeBlue = one(
    trace,
    (event) => event.kind === 'close' && event.generation === blue.call.owner,
    'Retirement of the pinned old tool',
  )
  const finishBlue = one(
    trace,
    (event) => event.kind === 'finish' && event.generation === blue.call.owner,
    'Physical retirement of old tool',
  )
  order(
    trace,
    [
      failed.ack,
      blue.raw[1],
      closeBlue,
      green.raw[0],
      green.ack,
      blue.raw.at(-1),
      blue.ack,
      finishBlue,
    ],
    'Held old resource must outlive replacement dispatch and release.',
  )
  return { ...profile, targets }
}

export function assertAgentFileSourceClaim({ source }, report) {
  const result = one(
    report.obligations,
    (event) => event.check === 'native-file-handoff',
    'The actual Agent Harness must expose its exact handoff evidence.',
  )
  assert.equal(result.kind, 'direct-effects')
  assert.equal(result.phase, 'handler')
  assert.equal(result.verdict, 'verified')
  assert.equal(result.conditionalOn, 'native-file-opened')
  const { evidence } = result
  assert.equal(evidence.kind, 'native-file-handoff')
  assert.equal(evidence.disposition, 'protected-transfer')
  assert.deepEqual(evidence.assumptions, ['standard-node-file-intrinsics', 'standard-js-intrinsics'])
  function exact(actual, expected) {
    assert.deepEqual(
      { file: relative(root, realpathSync(actual.file)), line: actual.line, column: actual.column },
      expected,
    )
  }
  exact(result, source.scopeCall)
  for (const [kind, at] of Object.entries(source)) exact(evidence[kind], at)
  return { kind: evidence.kind, conditionalOn: result.conditionalOn, disposition: evidence.disposition }
}

export function checkAgentFileLifetimeMutants(observed, validated) {
  const { events, trace } = observed
  const [, blue, green, cancelled] = validated.targets
  const closeBlue = one(
    events,
    (event) => event.kind === 'closed' && event.role === 'blue',
    'The actual old close',
  )
  const releaseBlue = one(
    events,
    (event) =>
      event.kind === 'receipt' &&
      event.receipt.call === blue.call.call &&
      event.receipt.action.kind === 'released',
    'The actual old release',
  )
  const closedAt = events.indexOf(closeBlue)
  const releasedAt = events.indexOf(releaseBlue)
  const rawAt = trace.indexOf(blue.raw.at(-1))
  const wrongTicket = {
    ...releaseBlue.receipt,
    action: { ...releaseBlue.receipt.action, ticket: blue.ticket + 1 },
  }
  const reordered = events.slice()
  reordered.splice(releasedAt, 1)
  reordered.splice(closedAt, 0, releaseBlue)
  const cancelClaim = cancelled.raw[2]
  const wrongClaim = { ...cancelClaim, action: { ...cancelClaim.action, reason: 'body' } }
  const cancelSettled = one(
    events,
    (event) => event.kind === 'host' && event.point === 'request-settled',
    'Observed cancellation completion',
  )
  const prematureCompletion = events.filter((event) => event !== cancelSettled)
  const beforeClose = prematureCompletion.findIndex(
    (event) => event.kind === 'closed' && event.role === 'cancelled',
  )
  prematureCompletion.splice(beforeClose, 0, cancelSettled)
  const variants = [
    {
      name: 'wrong physical handle',
      evidence: {
        ...observed,
        events: events.with(closedAt, { ...closeBlue, ordinal: green.ordinal }),
      },
      refusal: /Physical FileHandle differs from selected open/,
    },
    {
      name: 'different FileHandle with the same file identity',
      evidence: {
        ...observed,
        events: events.with(closedAt, { ...closeBlue, fileObject: green.fileObject }),
      },
      refusal: /JavaScript FileHandle differs from selected open/,
    },
    {
      name: 'wrong managed lease receiver',
      evidence: {
        ...observed,
        events: events.with(closedAt, { ...closeBlue, leaseObject: green.leaseObject }),
      },
      refusal: /Release receiver differs from installed lease/,
    },
    {
      name: 'wrong resource ticket',
      evidence: {
        ...observed,
        trace: trace.with(rawAt, wrongTicket),
        events: events.with(releasedAt, { ...releaseBlue, receipt: wrongTicket }),
      },
      refusal: /Target must retain one exact ticket/,
    },
    {
      name: 'cleanup lost its cancellation reason',
      evidence: {
        ...observed,
        trace: trace.with(trace.indexOf(cancelClaim), wrongClaim),
        events: events.map((event) =>
          event.kind === 'receipt' &&
          event.receipt.call === cancelled.call.call &&
          event.receipt.action.kind === 'claim'
            ? { ...event, receipt: wrongClaim }
            : event,
        ),
      },
      refusal: /Cleanup must retain the reason for this invocation exit/,
    },
    {
      name: 'cancelled client completes before native close',
      evidence: { ...observed, events: prematureCompletion },
      refusal: /Cancellation must wait for the transferred native handle to close/,
    },
    {
      name: 'release before physical fulfillment',
      evidence: { ...observed, events: reordered },
      refusal: /Physical close must fulfill before the managed Released receipt/,
    },
  ]
  for (const { evidence, refusal } of variants)
    assert.throws(() => validateAgentFileLifetime(evidence), refusal)
  return variants.map(({ name }) => name)
}

/** The physical/source relation is checked in JS; the numeric lifecycle tape also runs through Rocq. */
export async function verifyAgentFileLifetime(replay, analyzeProject) {
  const observed = runAgentFileLifetimeEvidence()
  const validated = validateAgentFileLifetime(observed)
  const source = assertAgentFileSourceClaim(
    validated,
    analyzeProject(resolve(root, 'examples/agent-harness/tsconfig.json'), { mode: 'effects' }),
  )
  const physicalProbes = checkAgentFileLifetimeMutants(observed, validated)
  const { checkReplay, wireDirectLifecycle } = await import('./direct-lifecycle.mjs')
  const commands = observed.trace.map((event) => ({ command: wireDirectLifecycle(event) }))
  commands.push({ command: 'joint-complete' })
  const [failed, blue, green, cancelled] = validated.targets
  const oldRelease = blue.raw.at(-1)
  const cancelClaim = cancelled.raw[2]
  const probes = [
    {
      at: observed.trace.indexOf(cancelled.signal) + 1,
      event: cancelled.ack,
      note: 'acknowledge a cancelled invocation with a pending acquisition',
    },
    {
      at: observed.trace.indexOf(cancelClaim),
      event: { ...cancelClaim, action: { ...cancelClaim.action, reason: 'body' } },
      note: 'claim cancellation cleanup before the invocation body finishes',
    },
    {
      at: observed.trace.indexOf(failed.raw.at(-1)) + 1,
      event: {
        kind: 'invocation',
        call: failed.call.call,
        action: { kind: 'acquired', ticket: failed.ticket },
      },
      note: 'install a refused resource',
    },
    {
      at: observed.trace.indexOf(oldRelease),
      event: { ...oldRelease, call: green.call.call },
      note: 'use the replacement invocation with an equal local ticket',
    },
    {
      at: observed.trace.indexOf(oldRelease),
      event: blue.ack,
      note: 'acknowledge the old callback before release',
    },
  ]
  const expected = checkReplay(replay, commands, 'physical Agent file lifetime')
  const mutated = commands.flatMap((command, index) => [
    ...probes
      .filter(({ at }) => at === index)
      .map(({ event, note }) => ({ command: wireDirectLifecycle(event), probe: note })),
    command,
  ])
  const actual = checkReplay(replay, mutated, 'Agent file lifetime rejection')
  assert.deepEqual(
    actual.filter((_, index) => mutated[index].probe === undefined),
    expected,
  )
  return {
    ...validated,
    source,
    physicalProbes,
    commands: commands.length,
    replayProbes: probes.length,
  }
}
