import assert from 'node:assert/strict'
import { createHash } from 'node:crypto'
import { readFileSync, realpathSync } from 'node:fs'
import { Session } from 'node:inspector'
import { createRequire, stripTypeScriptTypes } from 'node:module'
import { dirname, join } from 'node:path'
import { pathToFileURL } from 'node:url'

const require = createRequire(import.meta.url)
const forkReceipt = "lifecycle?.emit({ kind: 'local-scope', parent: call, work, call: child })"
const digest = (value) => createHash('sha256').update(value).digest('hex')

/** Observe regular local-scope admissions in a fresh Node process. */
export async function observeAsyncForks(file, run) {
  const source = readFileSync(file, 'utf8')
  const authoredURL = pathToFileURL(realpathSync(file)).href
  const expected = stripTypeScriptTypes(source, { mode: 'strip' })
  assert.deepEqual(
    expected.split('\n').map((line) => line.length),
    source.split('\n').map((line) => line.length),
    'Node must preserve authored UTF-16 positions.',
  )
  const library = realpathSync(join(dirname(require.resolve('cordis-safe')), 'effects/runtime.js'))
  const runtimeURL = pathToFileURL(library).href
  const runtimeText = readFileSync(library, 'utf8')
  const offset = runtimeText.indexOf(forkReceipt)
  assert.ok(offset >= 0 && offset === runtimeText.lastIndexOf(forkReceipt))
  const prefix = runtimeText.slice(0, offset).split('\n')
  const lineNumber = prefix.length - 1

  const session = new Session()
  const scripts = new Map()
  const hits = []
  let breakpoint
  let failure
  const post = (method, params = {}) =>
    new Promise((resolve, reject) => {
      session.post(method, params, (error, result) => (error ? reject(error) : resolve(result)))
    })
  const resume = () => {
    session.post('Debugger.resume', (error) => {
      if (error) failure ??= error
    })
  }
  session.on('Debugger.scriptParsed', ({ params: { url, scriptId } }) => {
    if (url === authoredURL || url === runtimeURL) scripts.set(scriptId, url)
  })
  session.on('Debugger.paused', ({ params }) => {
    try {
      const { callFrames, hitBreakpoints } = params
      assert.deepEqual(hitBreakpoints, [breakpoint])
      const [recorder] = callFrames
      assert.equal(scripts.get(recorder.location.scriptId), runtimeURL)
      assert.equal(recorder.location.lineNumber, lineNumber)
      const points = callFrames.flatMap(({ location }) =>
        scripts.get(location.scriptId) === authoredURL
          ? [{ line: location.lineNumber + 1, column: location.columnNumber + 1 }]
          : [],
      )
      assert.ok(points.length, 'A synchronous authored fork stack is required.')
      // These three locals already exist at the original receipt publication site.
      session.post(
        'Debugger.evaluateOnCallFrame',
        {
          callFrameId: recorder.callFrameId,
          expression: '({ kind: "local-scope", parent: call, work, call: child })',
          silent: true,
          throwOnSideEffect: true,
          returnByValue: true,
        },
        (error, response) => {
          try {
            assert.ifError(error)
            assert.ok(!response.exceptionDetails)
            const event = response.result.value
            assert.equal(event.kind, 'local-scope')
            for (const field of ['parent', 'work', 'call'])
              assert.ok(Number.isSafeInteger(event[field]) && event[field] >= 0, field)
            hits.push({ event, points })
          } catch (error) {
            failure ??= error
          } finally {
            resume()
          }
        },
      )
    } catch (error) {
      failure ??= error
      resume()
    }
  })

  session.connect()
  try {
    await post('Debugger.enable')
    const installed = await post('Debugger.setBreakpointByUrl', {
      url: runtimeURL,
      lineNumber,
      columnNumber: prefix.at(-1).length,
    })
    breakpoint = installed.breakpointId
    assert.ok(breakpoint)
    for (const location of installed.locations) assert.equal(location.lineNumber, lineNumber)
    const result = await run()
    if (failure) throw failure
    assert.equal(scripts.size, 2, 'Expected one fixture script and one runtime script.')
    for (const [scriptId, url] of scripts) {
      const { scriptSource } = await post('Debugger.getScriptSource', { scriptId })
      if (url === runtimeURL) assert.equal(scriptSource, runtimeText)
      else
        assert.ok(
          scriptSource === expected || scriptSource === expected + '\n\n//# sourceURL=' + url,
          'The observed script must be the exact stripped fixture.',
        )
    }
    return { result, hits, sourceSha256: digest(source), runtimeSha256: digest(runtimeText) }
  } finally {
    session.disconnect()
  }
}
