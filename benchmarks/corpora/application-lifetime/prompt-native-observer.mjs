import assert from 'node:assert/strict'
import { createHash } from 'node:crypto'
import { readFileSync, realpathSync } from 'node:fs'
import { Session } from 'node:inspector'
import { createRequire } from 'node:module'
import { fileURLToPath, pathToFileURL } from 'node:url'

const filename = 'examples/agent-harness/prompt-ownership-evidence.mjs'
const url = new URL('../../../' + filename, import.meta.url)
const sourceURL = pathToFileURL(realpathSync(url)).href
const source = readFileSync(url, 'utf8')
const digest = (text) => createHash('sha256').update(text).digest('hex')
const require = createRequire(url)
const engine = realpathSync(require.resolve('cordis'))
const engineURL = pathToFileURL(engine).href
const engineSource = readFileSync(engine, 'utf8')
const version = require('cordis/package.json').version
assert.equal(version, '4.0.0-rc.13')

// Breakpoints are on existing statements or callback bodies. The evaluations only read
// lexical primitives or query native Set membership with debugger side-effect checks on.
const row = '({ id, mode, present: current.rows.has(row) })'
const identity = '({ id, mode })'
const markers = [
  ['profile', 'const root = new Context()', 'const', '({ enrollFirst })'],
  ['insertion', 'current.rows.add(row)', 'current.rows.add', row],
  [
    'observer-added',
    'const release = () => {',
    'const',
    '({ id, mode, enrollFirst, present: current.rows.has(row) })',
  ],
  [
    'enroll-before',
    'if (enrollFirst) ctx.effect(() => release)',
    'release',
    '({ id, mode, callable: typeof release === "function" })',
  ],
  ['late-enrollment-call', 'if (!enrollFirst) ctx.effect(() => release)', 'ctx.effect', identity],
  [
    'enroll-after',
    'if (!enrollFirst) ctx.effect(() => release)',
    'release',
    '({ id, mode, callable: typeof release === "function" })',
  ],
  [
    'interrupting-effect',
    'ctx.effect(() => host.register(key, mode))',
    'ctx.effect',
    '({ id, mode, key })',
  ],
  [
    'host-registration',
    'ctx.effect(() => host.register(key, mode))',
    'host.register',
    '({ key, mode })',
  ],
  [
    'host-collision',
    "throw new Collision('Prompt section already exists: ' + name)",
    'throw',
    '({ name, body, occupied: sections.has(name) })',
  ],
  [
    'collision-caught',
    'assert.ok(error instanceof Collision)',
    'assert.ok',
    '({ id, mode, message: error.message, collision: error instanceof Collision })',
  ],
  [
    'release-enter',
    'if (current.rows.delete(row) && !current.rows.size && family === current) family = undefined',
    'current.rows.delete',
    row,
  ],
  ['release-return', '      }\n      if (enrollFirst) ctx.effect(() => release)', '}', row],
  [
    'dispose-called',
    'return { collision, dispose: () => handle.dispose() }',
    'handle.dispose',
    identity,
  ],
  ['dispose-joined', '    installed = []\n  }', 'installed', '({ pending: installed.length })'],
  ['notified', 'const row = { changed: () => notified.push([id, mode]) }', 'notified.push', identity],
  ['native-end', 'const direct = await drive(managed)', 'const', 'null'],
]

function point(location) {
  return { file: filename, line: location.lineNumber + 1, column: location.columnNumber + 1 }
}

function location(text, token) {
  const offset = source.indexOf(text)
  assert.ok(offset >= 0 && source.lastIndexOf(text) === offset, text)
  assert.ok(text.includes(token), token)
  const prefix = source.slice(0, offset + text.indexOf(token)).split('\n')
  return { lineNumber: prefix.length - 1, columnNumber: prefix.at(-1).length }
}

function single(rows, kind, predicate = () => true) {
  const matches = rows.filter((event) => event.kind === kind && predicate(event))
  assert.equal(matches.length, 1, kind)
  return matches[0]
}

const failed = ({ value }) => value?.id === 'failed' && value?.mode === 'main'

function assertProfile(tape, enrollFirst, site) {
  assert.equal(tape[0].value.enrollFirst, enrollFirst)
  const only = (kind) => single(tape, kind, failed)
  const insertion = only('insertion')
  const added = only('observer-added')
  const interruption = only('interrupting-effect')
  const caught = only('collision-caught')
  const dispose = only('dispose-called')
  const joined = tape.find(({ kind, step }) => kind === 'dispose-joined' && step > dispose.step)
  const body = single(
    tape,
    'host-registration',
    ({ step }) => interruption.step < step && step < caught.step,
  )
  const collision = single(tape, 'host-collision', ({ step }) => body.step < step && step < caught.step)
  assert.equal(insertion.value.present, false)
  assert.equal(added.value.present, true)
  assert.equal(added.value.enrollFirst, enrollFirst)
  assert.equal(interruption.value.key, 'mode-ptc')
  assert.equal(body.nativeStack, true)
  assert.equal(collision.nativeStack, true)
  assert.deepEqual(collision.value, { name: 'mode-ptc', body: 'main', occupied: true })
  assert.equal(caught.value.collision, true)
  assert.equal(caught.value.message, 'Prompt section already exists: mode-ptc')
  assert.equal(joined?.value.pending, 2)

  const chronology = [insertion, added]
  const absent = []
  function noHit(kind) {
    assert.ok(!tape.some((event) => event.kind === kind && failed(event)), kind)
    absent.push({ kind, at: site(kind), matchedHits: 0 })
  }
  // Both exact enrollment sites are exercised on successful rows in their own profile.
  const exercised = enrollFirst ? 'enroll-before' : 'enroll-after'
  assert.ok(tape.some((event) => event.kind === exercised && !failed(event) && event.value.callable))
  noHit('late-enrollment-call')
  noHit('enroll-after')
  if (enrollFirst) {
    const enrollment = only('enroll-before')
    assert.equal(enrollment.value.callable, true)
    assert.equal(enrollment.nativeStack, true)
    chronology.push(enrollment)
  } else {
    assert.ok(tape.some((event) => event.kind === 'late-enrollment-call' && !failed(event)))
    noHit('enroll-before')
  }
  chronology.push(interruption, body, collision)
  if (enrollFirst) {
    const release = only('release-enter')
    const removed = only('release-return')
    assert.equal(release.nativeStack, true)
    assert.equal(release.value.present, true)
    assert.equal(removed.value.present, false)
    chronology.push(release, removed)
  } else {
    noHit('release-enter')
    noHit('release-return')
  }
  chronology.push(caught, dispose, joined)
  if (enrollFirst) noHit('notified')
  else {
    const notified = only('notified')
    assert.ok(notified.dispatch, 'The ghost must be called by the application notification loop.')
    chronology.push(notified)
  }
  assert.ok(chronology.every(({ step }, index) => index === 0 || step > chronology[index - 1].step))
  return { enrollFirst, chronology, absent }
}

export async function observeNativePromptRollback() {
  const session = new Session()
  const scripts = new Map()
  const breakpoints = new Map()
  const locations = new Map()
  const events = []
  let failure
  const remember = (error) => {
    failure ??= error
  }
  const post = (method, params = {}) =>
    new Promise((resolve, reject) => {
      session.post(method, params, (error, value) => (error ? reject(error) : resolve(value)))
    })
  const resume = () =>
    session.post('Debugger.resume', (error) => {
      if (error) remember(error)
    })
  session.on('Debugger.scriptParsed', ({ params: { url, scriptId } }) => {
    if (url === sourceURL || url === engineURL) scripts.set(scriptId, url)
  })
  session.on('Debugger.breakpointResolved', ({ params }) => {
    try {
      const specification = breakpoints.get(params.breakpointId)
      assert.ok(specification)
      assert.equal(params.location.lineNumber, specification.lineNumber)
      assert.equal(scripts.get(params.location.scriptId), sourceURL)
      locations.set(specification.kind, point(params.location))
    } catch (error) {
      remember(error)
    }
  })
  const dispatchLine = location(
    'for (const row of family?.rows ?? []) row.changed()',
    'row.changed',
  ).lineNumber
  session.on('Debugger.paused', ({ params }) => {
    try {
      const { hitBreakpoints, callFrames } = params
      assert.equal(hitBreakpoints.length, 1)
      const specification = breakpoints.get(hitBreakpoints[0])
      const [frame] = callFrames
      assert.ok(specification)
      assert.equal(scripts.get(frame.location.scriptId), sourceURL)
      assert.deepEqual(point(frame.location), locations.get(specification.kind))
      const nativeStack = callFrames.some(
        ({ location }) => scripts.get(location.scriptId) === engineURL,
      )
      const dispatch =
        specification.kind === 'notified' &&
        callFrames.find(
          ({ location }) =>
            scripts.get(location.scriptId) === sourceURL && location.lineNumber === dispatchLine,
        )
      session.post(
        'Debugger.evaluateOnCallFrame',
        {
          callFrameId: frame.callFrameId,
          expression: specification.expression,
          silent: true,
          throwOnSideEffect: true,
          returnByValue: true,
        },
        (error, result) => {
          try {
            assert.ifError(error)
            assert.ok(!result.exceptionDetails, specification.kind)
            events.push({
              step: events.length,
              kind: specification.kind,
              at: point(frame.location),
              nativeStack,
              value: result.result.value,
              ...(dispatch && { dispatch: point(dispatch.location) }),
            })
          } catch (error) {
            remember(error)
          } finally {
            resume()
          }
        },
      )
    } catch (error) {
      remember(error)
      resume()
    }
  })
  session.connect()
  try {
    await post('Debugger.enable')
    for (const [kind, text, token, expression] of markers) {
      const requested = location(text, token)
      const installed = await post('Debugger.setBreakpointByUrl', { url: sourceURL, ...requested })
      assert.equal(installed.locations.length, 0, 'Expected a fresh, unloaded fixture process.')
      breakpoints.set(installed.breakpointId, { kind, expression, ...requested })
    }
    const { runPromptOwnershipEvidence } = await import(sourceURL)
    const managed = await runPromptOwnershipEvidence()
    if (failure) throw failure
    assert.equal(scripts.size, 2)
    assert.equal(locations.size, markers.length)
    for (const [scriptId, script] of scripts) {
      const { scriptSource } = await post('Debugger.getScriptSource', { scriptId })
      assert.equal(scriptSource, script === sourceURL ? source : engineSource)
    }
    const profiles = events.filter(({ kind }) => kind === 'profile')
    assert.equal(profiles.length, 2)
    const [late, repaired] = profiles
    const end = single(events, 'native-end')
    const at = (kind) => locations.get(kind)
    return {
      managed,
      native: {
        source: filename,
        sourceDigest: digest(source),
        engine: { package: 'cordis', version, digest: digest(engineSource) },
        late: assertProfile(events.slice(late.step, repaired.step), false, at),
        repaired: assertProfile(events.slice(repaired.step, end.step), true, at),
      },
    }
  } finally {
    session.disconnect()
  }
}

if (process.argv[1] && realpathSync(process.argv[1]) === fileURLToPath(import.meta.url)) {
  process.stdout.write(JSON.stringify(await observeNativePromptRollback()) + '\n')
}
