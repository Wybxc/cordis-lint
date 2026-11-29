import assert from 'node:assert/strict'
import { createHash } from 'node:crypto'
import { readFileSync, realpathSync } from 'node:fs'
import { Session } from 'node:inspector'
import { createRequire, stripTypeScriptTypes } from 'node:module'
import { dirname, join } from 'node:path'
import { fileURLToPath, pathToFileURL } from 'node:url'

const require = createRequire(import.meta.url)
const guard = "if (kind === 'ordered-next-refused')"
const continuationPath = realpathSync(fileURLToPath(new URL('continuations.ts', import.meta.url)))
const helperPath = realpathSync(fileURLToPath(new URL('helpers.ts', import.meta.url)))
const continuationURL = pathToFileURL(continuationPath).href
const attemptKinds = new Set(['ordered-next', 'ordered-next-refused'])
const fields = ['kind', 'request', 'index', 'call', 'work']
let open = false

function expectedScripts() {
  const runtime = realpathSync(join(dirname(require.resolve('cordis-safe')), 'effects/runtime.js'))
  const runtimeBytes = readFileSync(runtime)
  const runtimeText = runtimeBytes.toString('utf8')
  const offset = runtimeText.indexOf(guard)
  assert.ok(offset >= 0 && offset === runtimeText.lastIndexOf(guard), 'Expected one runtime guard.')
  const preceding = runtimeText.slice(0, offset).split('\n')
  const position = { lineNumber: preceding.length - 1, columnNumber: preceding.at(-1).length }
  const authored = new Map(
    [continuationPath, helperPath].map((file) => {
      const url = pathToFileURL(file).href
      const source = readFileSync(file, 'utf8')
      const stripped = stripTypeScriptTypes(source, { mode: 'strip' })
      assert.deepEqual(
        stripped.split('\n').map((line) => line.length),
        source.split('\n').map((line) => line.length),
        'Expected position-preserving Node TypeScript stripping.',
      )
      return [url, { file, stripped }]
    }),
  )
  return {
    position,
    runtimeURL: pathToFileURL(runtime).href,
    runtimeDigest: createHash('sha256').update(runtimeBytes).digest('hex'),
    runtimeText,
    authored,
  }
}

function checkedEvent(value) {
  assert.deepEqual(Object.keys(value), fields)
  assert.ok(attemptKinds.has(value.kind), 'Unexpected ordered-attempt event kind.')
  for (const field of fields.slice(1)) {
    assert.ok(Number.isSafeInteger(value[field]) && value[field] >= 0, 'Invalid ' + field)
  }
  return Object.freeze(value)
}

/** Collect local V8 source stacks at the existing synchronous runtime trace recorder. */
export async function createContinuationObserver() {
  if (open) throw new TypeError('A continuation observer is already open in this process.')
  const { position, runtimeURL, runtimeDigest, runtimeText, authored } = expectedScripts()
  const session = new Session()
  const scripts = new Map()
  const checked = new Set()
  const runtimeScripts = new Set()
  let breakpoint
  let active
  let failure
  let closed = false

  function post(method, params = {}) {
    return new Promise((resolve, reject) => {
      session.post(method, params, (error, result) => (error ? reject(error) : resolve(result)))
    })
  }

  function remember(error) {
    failure ??= error
  }

  async function authenticate(scriptId) {
    if (checked.has(scriptId)) return
    const url = scripts.get(scriptId)
    const { scriptSource } = await post('Debugger.getScriptSource', { scriptId })
    if (url === runtimeURL) {
      assert.equal(scriptSource, runtimeText, 'V8 must load the recorded runtime bytes.')
    } else {
      const { stripped } = authored.get(url)
      assert.ok(
        scriptSource === stripped || scriptSource === stripped + '\n\n//# sourceURL=' + url,
        'V8 must load the corresponding frozen TypeScript script.',
      )
    }
    checked.add(scriptId)
  }

  function callPath(syncFrames, asyncStack) {
    const frames = []
    function append(stack, async) {
      for (const frame of stack) {
        const location = frame.location ?? frame
        const url = scripts.get(location.scriptId)
        if (url === continuationURL && frame.functionName === 'runContinuation') {
          return false
        }
        const source = authored.get(url)
        if (source) {
          frames.push({
            scriptId: location.scriptId,
            point: Object.freeze({
              file: source.file,
              line: location.lineNumber + 1,
              column: location.columnNumber + 1,
              async,
            }),
          })
        }
      }
      return true
    }
    if (append(syncFrames, false)) {
      for (let frame = asyncStack; frame; frame = frame.parent) {
        if (!append(frame.callFrames, true)) break
      }
    }
    assert.ok(frames.length && !frames[0].point.async, 'Expected a direct authored call site.')
    return frames
  }

  function resume() {
    session.post('Debugger.resume', (error) => {
      if (error) remember(error)
    })
  }

  session.on('Debugger.scriptParsed', ({ params: { scriptId, url } }) => {
    if (url === runtimeURL) runtimeScripts.add(scriptId)
    if (url === runtimeURL || authored.has(url)) scripts.set(scriptId, url)
  })
  session.on('Debugger.paused', ({ params }) => {
    try {
      const { hitBreakpoints, callFrames, asyncStackTrace } = params
      const [current] = callFrames
      assert.ok(active && hitBreakpoints?.length === 1 && hitBreakpoints[0] === breakpoint)
      assert.equal(scripts.get(current.location.scriptId), runtimeURL)
      assert.equal(current.location.lineNumber, position.lineNumber)
      const frames = callPath(callFrames, asyncStackTrace)
      // "event" is the already constructed plain tuple that the very next
      // statement records. No target function or accessor is evaluated.
      session.post(
        'Debugger.evaluateOnCallFrame',
        {
          callFrameId: current.callFrameId,
          expression: 'event',
          silent: true,
          throwOnSideEffect: true,
          returnByValue: true,
        },
        (error, response) => {
          try {
            assert.ifError(error)
            assert.ok(!response.exceptionDetails, 'Unable to read the recorder event.')
            active.push({
              recorder: current.location.scriptId,
              event: checkedEvent(response.result.value),
              frames,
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

  async function close() {
    if (closed) return
    assert.equal(active, undefined, 'Finish the controlled run before closing its observer.')
    closed = true
    try {
      await post('Debugger.disable')
    } finally {
      session.disconnect()
      open = false
    }
  }

  session.connect()
  open = true
  try {
    await post('Debugger.enable')
    await post('Debugger.setAsyncCallStackDepth', { maxDepth: 16 })
    const installed = await post('Debugger.setBreakpointByUrl', { url: runtimeURL, ...position })
    breakpoint = installed.breakpointId
    assert.ok(breakpoint, 'Unable to set the continuation recorder breakpoint.')
    assert.ok(
      installed.locations.every((location) => location.lineNumber === position.lineNumber),
      'V8 resolved the breakpoint away from the recorder guard.',
    )
  } catch (error) {
    session.disconnect()
    open = false
    throw error
  }

  return {
    runtimeDigest,
    async traceRun(run) {
      assert.ok(!closed && !active, 'Expected a single active controlled run.')
      if (failure) throw failure
      const hits = []
      active = hits
      try {
        const result = await run()
        if (failure) throw failure
        assert.equal(runtimeScripts.size, 1, 'Expected one loaded continuation recorder script.')
        await authenticate(runtimeScripts.values().next().value)
        const attempts = []
        for (const { recorder, event, frames } of hits) {
          await authenticate(recorder)
          for (const { scriptId } of frames) await authenticate(scriptId)
          const [site, ...callers] = frames.map(({ point }) => point)
          attempts.push(Object.freeze({ event, site, via: Object.freeze(callers.reverse()) }))
        }
        return { result, attempts: Object.freeze(attempts) }
      } finally {
        active = undefined
      }
    },
    close,
  }
}
