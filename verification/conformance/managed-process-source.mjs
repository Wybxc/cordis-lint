import assert from 'node:assert/strict'
import { execFileSync } from 'node:child_process'
import { createHash } from 'node:crypto'
import { readFileSync, realpathSync } from 'node:fs'
import { Session } from 'node:inspector'
import { createRequire, stripTypeScriptTypes } from 'node:module'
import { dirname, join } from 'node:path'
import { fileURLToPath, pathToFileURL } from 'node:url'

const app = new URL('../../examples/managed-process/app.ts', import.meta.url)
const require = createRequire(import.meta.url)
const library = dirname(require.resolve('cordis-safe'))
const files = {
  app: realpathSync(app),
  driver: realpathSync(require.resolve('cordis-safe/process')),
  invocation: realpathSync(join(library, 'effects/invocation.js')),
  runtime: realpathSync(join(library, 'effects/runtime.js')),
}
const markers = [
  ['source-acquire', 'app', 'const worker = await child.acquire(', 'child.acquire'],
  ['source-factory', 'app', "processDriver(process.execPath, ['-e', toUpperCase]),", 'processDriver'],
  [
    'invocation-driver',
    'invocation',
    'value = await Reflect.apply(acquire, driver, [this.signal]);',
    'Reflect.apply',
  ],
  ['child-start', 'driver', "child.on('error', (cause)", 'child.on'],
  ['child-exit', 'driver', 'status = Object.freeze({ code, signal: exitSignal });', 'status'],
  ['child-close', 'driver', "child.once('close', () => resolve())", 'resolve()'],
  ['driver-lease', 'driver', 'owned.set(lease, release);', 'owned.set'],
  ['invocation-lease', 'invocation', "trace?.emit({ kind: 'acquired', ticket });", 'trace?.emit'],
  ['cleanup-driver', 'driver', 'const stop = owned.get(value);', 'owned.get'],
  [
    'receipt',
    'runtime',
    'emit: (action, authority) => lifecycle.invocation(call, action, authority)',
    'lifecycle.invocation',
  ],
]
const resourceKinds = ['reserve', 'acquired', 'claim', 'released', 'refused', 'leaked']
const digest = (text) => createHash('sha256').update(text).digest('hex')

function inputs() {
  return new Map(
    Object.entries(files).map(([id, file]) => {
      const source = readFileSync(file, 'utf8')
      return [id, { file, source, url: pathToFileURL(file).href }]
    }),
  )
}

function position(source, anchor, token) {
  const index = source.indexOf(anchor)
  assert.ok(index >= 0 && index === source.lastIndexOf(anchor), anchor)
  assert.ok(anchor.includes(token))
  const prefix = source.slice(0, index + anchor.indexOf(token)).split('\n')
  return { line: prefix.length, column: prefix.at(-1).length + 1 }
}

function reaped(pid) {
  try {
    process.kill(pid, 0)
    return false
  } catch (error) {
    if (error?.code === 'ESRCH') return true
    throw error
  }
}

/** In a fresh process, inspect existing local variables without editing application code or the driver. */
async function observe() {
  const authored = inputs()
  const session = new Session()
  const scripts = new Map()
  const breaks = new Map()
  const events = []
  const objects = []
  const controller = new AbortController()
  const reason = new Error('cancel the exact source transformation after native acquisition')
  const objectGroup = 'cordis-process-source-evidence'
  let role = 'completed'
  let failure
  const post = (method, params = {}) =>
    new Promise((ok, fail) => {
      session.post(method, params, (error, value) => (error ? fail(error) : ok(value)))
    })

  // The same-thread inspector must read a paused frame inside its event callback.
  function read(method, params) {
    let response
    session.post(method, params, (error, value) => {
      if (error) failure ??= error
      else response = value
    })
    if (failure) throw failure
    assert.ok(response && !response.exceptionDetails, params.expression ?? method)
    return response.result
  }

  function objectId(object) {
    assert.ok(object.objectId)
    for (const [index, known] of objects.entries()) {
      const same = read('Runtime.callFunctionOn', {
        objectId: known,
        functionDeclaration: 'function(other) { return this === other }',
        arguments: [{ objectId: object.objectId }],
        silent: true,
        throwOnSideEffect: true,
        returnByValue: true,
      })
      assert.equal(same.type, 'boolean')
      if (same.value) return index + 1
    }
    objects.push(object.objectId)
    return objects.length
  }

  session.on('Debugger.scriptParsed', ({ params: { url, scriptId } }) => {
    const hit = [...authored].find(([, input]) => input.url === url)
    if (hit) scripts.set(scriptId, hit[0])
  })
  session.on('Debugger.paused', ({ params: { hitBreakpoints, callFrames } }) => {
    try {
      assert.equal(hitBreakpoints.length, 1)
      const marker = breaks.get(hitBreakpoints[0])
      const [frame] = callFrames
      assert.ok(marker)
      assert.equal(scripts.get(frame.location.scriptId), marker.file)
      assert.equal(frame.location.lineNumber + 1, marker.line)
      const readFrame = (expression, returnByValue = true) =>
        read('Debugger.evaluateOnCallFrame', {
          callFrameId: frame.callFrameId,
          expression,
          silent: true,
          throwOnSideEffect: true,
          returnByValue,
          objectGroup,
        })
      const identity = (expression) => objectId(readFrame(expression, false))
      const field = (expression) => readFrame(expression).value
      const record = {
        role,
        kind: marker.kind,
        at: {
          file: marker.file,
          line: frame.location.lineNumber + 1,
          column: frame.location.columnNumber + 1,
        },
      }
      switch (marker.kind) {
        case 'source-acquire':
        case 'source-factory':
          break
        case 'invocation-driver':
          assert.ok(
            callFrames.some(
              ({ location }) =>
                scripts.get(location.scriptId) === 'app' &&
                location.lineNumber + 1 ===
                  [...breaks.values()].find(({ kind }) => kind === 'source-acquire').line,
            ),
            'The native driver needs the exact authored acquisition caller.',
          )
          Object.assign(record, { driver: identity('driver'), ticket: field('ticket') })
          break
        case 'child-start':
          Object.assign(record, {
            child: identity('child'),
            driver: identity('this'),
            pid: field('child.pid'),
          })
          assert.equal(reaped(record.pid), false)
          break
        case 'child-exit':
          Object.assign(record, {
            child: identity('child'),
            exit: field('({ code, signal: exitSignal })'),
          })
          break
        case 'child-close':
          Object.assign(record, {
            child: identity('child'),
            pid: field('child.pid'),
            pipes: field('[child.stdin.destroyed, child.stdout.destroyed, child.stderr.destroyed]'),
          })
          record.reaped = reaped(record.pid)
          assert.equal(record.reaped, true, 'The exact native child must be reaped at its close event.')
          break
        case 'driver-lease':
          Object.assign(record, {
            child: identity('child'),
            driver: identity('this'),
            lease: identity('lease'),
          })
          break
        case 'invocation-lease':
          Object.assign(record, {
            driver: identity('driver'),
            lease: identity('value'),
            ticket: field('ticket'),
          })
          if (role === 'cancelled') queueMicrotask(() => controller.abort(reason))
          break
        case 'cleanup-driver':
          Object.assign(record, { driver: identity('this'), lease: identity('value') })
          break
        case 'receipt':
          record.receipt = field('({call, action})')
          break
      }
      events.push(record)
    } catch (error) {
      failure ??= error
    } finally {
      session.post('Debugger.resume', (error) => {
        if (error) failure ??= error
      })
    }
  })

  session.connect()
  try {
    await post('Debugger.enable')
    const locations = {}
    for (const [kind, file, anchor, token] of markers) {
      const { source, url } = authored.get(file)
      const at = { kind, file, ...position(source, anchor, token) }
      locations[kind] = at
      const installed = await post('Debugger.setBreakpointByUrl', {
        url,
        lineNumber: at.line - 1,
        columnNumber: at.column - 1,
        ...(kind === 'receipt' && {
          condition: `${JSON.stringify([...resourceKinds, 'signal', 'ack'])}.includes(action.kind)`,
        }),
      })
      assert.deepEqual(installed.locations, [], 'Run the observer in a fresh Node process.')
      breaks.set(installed.breakpointId, at)
    }
    const { transformText } = await import(app.href)
    const traces = {}
    const onTrace = (trace) => {
      traces[role] = trace
    }
    const result = await transformText('Same source', { onTrace })
    role = 'cancelled'
    await assert.rejects(
      transformText('Cancelled source', { signal: controller.signal, onTrace }),
      (error) => error === reason,
    )
    if (failure) throw failure
    assert.equal(scripts.size, authored.size)
    for (const [scriptId, id] of scripts) {
      const { source, url } = authored.get(id)
      const { scriptSource } = await post('Debugger.getScriptSource', { scriptId })
      const expected = id === 'app' ? stripTypeScriptTypes(source, { mode: 'strip' }) : source
      assert.deepEqual(
        expected.split('\n').map((line) => line.length),
        source.split('\n').map((line) => line.length),
        'Node must preserve authored source positions.',
      )
      assert.ok(scriptSource === expected || scriptSource === expected + '\n\n//# sourceURL=' + url)
    }
    return {
      result,
      traces,
      events,
      locations,
      sourceDigests: Object.fromEntries([...authored].map(([id, { source }]) => [id, digest(source)])),
    }
  } finally {
    session.disconnect()
  }
}

function observedProcessSource() {
  const output = execFileSync(
    process.execPath,
    ['--no-warnings', fileURLToPath(import.meta.url), '--observe-managed-process'],
    { encoding: 'utf8', timeout: 20_000 },
  )
  return JSON.parse(output)
}

function one(events, predicate, label) {
  const matches = events.filter(predicate)
  assert.equal(matches.length, 1, label)
  return matches[0]
}

function before(events, ordered, label) {
  const indices = ordered.map((event) => events.indexOf(event))
  assert.ok(
    indices.every((index, i) => index >= 0 && (i === 0 || index > indices[i - 1])),
    label,
  )
}

/** Authenticate the recorder inputs, then join physical events to their exact checked receipts. */
export function validateManagedProcessSource({ result, traces, events, locations, sourceDigests }) {
  const authored = inputs()
  assert.deepEqual(
    sourceDigests,
    Object.fromEntries([...authored].map(([id, { source }]) => [id, digest(source)])),
  )
  assert.deepEqual(
    locations,
    Object.fromEntries(
      markers.map(([kind, file, anchor, token]) => [
        kind,
        { kind, file, ...position(authored.get(file).source, anchor, token) },
      ]),
    ),
  )
  for (const { kind, at } of events) {
    assert.equal(at.file, locations[kind]?.file)
    assert.equal(at.line, locations[kind].line)
    assert.ok(at.column >= locations[kind].column)
  }
  assert.equal(result, 'SAME SOURCE')
  assert.deepEqual(Object.keys(traces), ['completed', 'cancelled'])
  assert.ok(events.every(({ role }) => Object.hasOwn(traces, role)))

  const children = []
  const leases = []
  const drivers = []
  const scenarios = []
  for (const [role, trace] of Object.entries(traces)) {
    const rows = events.filter((event) => event.role === role)
    const get = (kind) => one(rows, (event) => event.kind === kind, kind)
    const source = get('source-acquire')
    const sourceFactory = get('source-factory')
    const engineDriver = get('invocation-driver')
    const native = get('child-start')
    const exit = get('child-exit')
    const close = get('child-close')
    const driverLease = get('driver-lease')
    const engineLease = get('invocation-lease')
    const releaseDriver = get('cleanup-driver')
    const receipts = rows.filter(({ kind }) => kind === 'receipt')
    const recordedKinds = [...resourceKinds, 'signal', 'scope-closed']
    const checkedReceipts = trace
      .filter(({ kind, action }) => kind === 'invocation' && recordedKinds.includes(action.kind))
      .map(({ call, action }) => ({
        call,
        action: action.kind === 'scope-closed' ? { kind: 'ack' } : action,
      }))
    assert.deepEqual(
      receipts.map(({ receipt }) => receipt),
      checkedReceipts,
      'Receipts must come from the observed run.',
    )

    const local = one(trace, ({ kind }) => kind === 'local-scope', 'exact child scope')
    const parent = one(
      trace,
      ({ kind, call }) => kind === 'call' && call === local.parent,
      'exact parent call',
    )
    const ticket = engineDriver.ticket
    assert.equal(engineLease.ticket, ticket)
    assert.equal(local.work, 0)
    const receipt = (kind) =>
      one(receipts, ({ receipt }) => receipt.call === local.call && receipt.action.kind === kind, kind)
    const [reserve, acquired, claim, released, childClosure] = [
      'reserve',
      'acquired',
      'claim',
      'released',
      'ack',
    ].map(receipt)
    for (const { receipt } of [reserve, acquired, claim, released])
      assert.equal(receipt.action.ticket, ticket)
    const owner = one(
      trace,
      ({ kind, generation }) => kind === 'begin' && generation === parent.owner,
      'exact owner generation',
    )
    const root = one(
      trace,
      ({ kind, instance }) => kind === 'root' && instance === owner.instance,
      'exact owner root',
    )
    const declaration = one(
      trace,
      ({ kind, component }) => kind === 'declare' && component === root.component,
      'exact owner declaration',
    )
    assert.deepEqual(declaration.resources, [reserve.receipt.action.resource])
    assert.ok(receipts.every(({ receipt }) => !['leaked', 'refused'].includes(receipt.action.kind)))
    const parentClosure = one(
      receipts,
      ({ receipt }) => receipt.call === parent.call && receipt.action.kind === 'ack',
      'parent scope closure',
    )
    const findTrace = (kind, call, action) =>
      one(
        trace,
        (event) =>
          event.kind === kind && event.call === call && (!action || event.action.kind === action),
        kind,
      )
    const childAck = findTrace('ack', local.call)
    const parentAck = findTrace('ack', parent.call)
    before(
      trace,
      [findTrace('invocation', local.call, 'released'), childAck, parentAck],
      'child release and ACK before parent ACK',
    )

    for (const row of [native, driverLease, engineLease, releaseDriver])
      assert.equal(
        row.driver,
        engineDriver.driver,
        'one exact driver object from authored call through cleanup',
      )
    for (const row of [engineLease, releaseDriver])
      assert.equal(
        row.lease,
        driverLease.lease,
        'cleanup needs the exact runtime-owned private process lease',
      )
    for (const row of [driverLease, exit, close])
      assert.equal(
        row.child,
        native.child,
        'process start, exit, and close must refer to the same native child',
      )
    assert.equal(close.pid, native.pid)
    assert.equal(close.reaped, true)
    assert.deepEqual(close.pipes, [true, true, true], 'the native close includes all stdio pipes')
    assert.deepEqual(
      exit.exit,
      role === 'completed' ? { code: 0, signal: null } : { code: null, signal: 'SIGKILL' },
    )
    before(
      rows,
      [
        source,
        sourceFactory,
        reserve,
        engineDriver,
        native,
        driverLease,
        engineLease,
        acquired,
        claim,
        releaseDriver,
        released,
        childClosure,
        parentClosure,
      ],
      'authored acquisition and owned release must follow the exact ticket',
    )
    before(
      rows,
      [native, acquired, exit, close, released],
      'physical child close must precede managed release',
    )
    if (role === 'cancelled') {
      before(
        rows,
        [acquired, receipt('signal'), claim, releaseDriver, exit, close, released],
        'cancellation must join the terminating child before publishing release',
      )
    } else assert.ok(!receipts.some(({ receipt }) => receipt.action.kind === 'signal'))

    drivers.push(engineDriver.driver)
    leases.push(driverLease.lease)
    children.push({ child: native.child, pid: native.pid })
    const checkpoint = trace.indexOf(findTrace('invocation', local.call, 'released'))
    const probe = (event, reason) => ({ index: checkpoint, event, reason })
    scenarios.push({
      trace,
      note: 'authored managed-process transformation ' + role,
      summary: { role, call: local.call, ticket, ...exit.exit },
      probes: [
        probe(
          { kind: 'invocation', call: local.call, action: { kind: 'scope-closed' } },
          'close the authored child scope before joining its process lease',
        ),
        probe(childAck, 'acknowledge the authored child scope while its process lease is claimed'),
        probe(
          { kind: 'invocation', call: local.call, action: { kind: 'released', ticket: ticket + 1 } },
          'complete a mismatched process ticket',
        ),
      ],
    })
  }
  assert.equal(new Set(drivers).size, 2)
  assert.equal(new Set(leases).size, 2)
  assert.equal(new Set(children.map(({ child }) => child)).size, 2)
  assert.equal(new Set(children.map(({ pid }) => pid)).size, 2)
  assert.deepEqual(
    scenarios.map(({ summary: { call, ticket } }) => [call, ticket]),
    [
      [1, 0],
      [1, 0],
    ],
    'The independent executions reuse the same numeric resource coordinates.',
  )
  return scenarios
}

export function checkManagedProcessSourceMutants(observed) {
  const first = (kind, role = 'completed') =>
    one(observed.events, (event) => event.kind === kind && event.role === role, kind)
  const map = (target, fields) => ({
    ...observed,
    events: observed.events.map((event) => (event === target ? { ...event, ...fields } : event)),
  })
  const ended = first('child-close')
  const released = one(
    observed.events,
    ({ role, receipt }) => role === 'completed' && receipt?.action.kind === 'released',
    'exact release',
  )
  const reordered = [...observed.events]
  const ends = reordered.indexOf(ended)
  const releases = reordered.indexOf(released)
  ;[reordered[ends], reordered[releases]] = [reordered[releases], reordered[ends]]
  const mutations = [
    [
      'copied process lease from the other invocation',
      map(first('cleanup-driver'), { lease: first('driver-lease', 'cancelled').lease }),
    ],
    [
      'close receipt from the other process',
      map(ended, { child: first('child-start', 'cancelled').child }),
    ],
    ['missing native process reaping', map(ended, { reaped: false })],
    ['managed release before physical close', { ...observed, events: reordered }],
    [
      'stale source evidence',
      { ...observed, sourceDigests: { ...observed.sourceDigests, app: '0'.repeat(64) } },
    ],
  ]
  for (const [name, mutant] of mutations)
    assert.throws(() => validateManagedProcessSource(mutant), { name: 'AssertionError' }, name)
  return mutations.map(([name]) => name)
}

export function runManagedProcessSourceEvidence() {
  const observed = observedProcessSource()
  const scenarios = validateManagedProcessSource(observed)
  const probes = checkManagedProcessSourceMutants(observed)
  return {
    scenarios,
    probes,
    sourceDigests: observed.sourceDigests,
    acquire: observed.locations['source-acquire'],
    factory: observed.locations['source-factory'],
  }
}

if (
  process.argv[2] === '--observe-managed-process' &&
  process.argv[1] === fileURLToPath(import.meta.url)
) {
  process.stdout.write(JSON.stringify(await observe()))
}
