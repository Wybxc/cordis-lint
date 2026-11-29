import assert from 'node:assert/strict'
import { createHash } from 'node:crypto'
import { readFileSync, realpathSync } from 'node:fs'
import { Session } from 'node:inspector'
import { createRequire } from 'node:module'
import { dirname, join } from 'node:path'
import { pathToFileURL } from 'node:url'

const file = 'examples/dsh-free-search-settings/fixture/scoped-reactions.mjs'
const authored = pathToFileURL(realpathSync(new URL('../../../' + file, import.meta.url))).href
const require = createRequire(import.meta.url)
const runtime = realpathSync(join(dirname(require.resolve('cordis-safe')), 'effects/runtime.js'))
const runtimeURL = pathToFileURL(runtime).href
const authoredText = readFileSync(new URL(authored), 'utf8')
const runtimeText = readFileSync(runtime, 'utf8')
const digest = (text) => createHash('sha256').update(text).digest('hex')
const marker = /trace\.emit\(\{\s+kind: 'attach-reaction',/g
const sites = [...runtimeText.matchAll(marker)]
assert.equal(sites.length, 1)
const prefix = runtimeText.slice(0, sites[0].index).split('\n')
const position = { lineNumber: prefix.length - 1, columnNumber: prefix.at(-1).length }

const session = new Session()
const scripts = new Map()
const captures = []
let breakpoint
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
  if (url === authored || url === runtimeURL) scripts.set(scriptId, url)
})
session.on('Debugger.paused', ({ params: { callFrames, hitBreakpoints } }) => {
  try {
    assert.deepEqual(hitBreakpoints, [breakpoint])
    const [runtimeFrame] = callFrames
    assert.equal(scripts.get(runtimeFrame.location.scriptId), runtimeURL)
    assert.equal(runtimeFrame.location.lineNumber, position.lineNumber)
    const frames = callFrames.flatMap(({ location }) =>
      scripts.get(location.scriptId) === authored
        ? [{ file, line: location.lineNumber + 1, column: location.columnNumber + 1 }]
        : [],
    )
    assert.equal(frames.length, 2, 'Expected the exact synchronous attach helper and its caller.')
    session.post(
      'Debugger.evaluateOnCallFrame',
      {
        callFrameId: runtimeFrame.callFrameId,
        expression:
          '({ owner: parent.id, subject: subject.episode.id, edge: segment[1], component, instance: id })',
        silent: true,
        throwOnSideEffect: true,
        returnByValue: true,
      },
      (error, result) => {
        try {
          assert.ifError(error)
          assert.ok(!result.exceptionDetails)
          const receipt = result.result.value
          for (const value of Object.values(receipt))
            assert.ok(Number.isSafeInteger(value) && value >= 0)
          captures.push({ receipt, frames })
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
  const installed = await post('Debugger.setBreakpointByUrl', { url: runtimeURL, ...position })
  breakpoint = installed.breakpointId
  assert.equal(installed.locations.length, 0, 'Expected a fresh, unloaded Cordis runtime.')
  const { runScopedReactionEvidence } = await import(authored)
  // Leave the authenticated default API intact; the observation does not wrap or replace it.
  const scoped = await runScopedReactionEvidence()
  if (failure) throw failure
  assert.equal(scripts.size, 2)
  for (const [scriptId, url] of scripts) {
    const { scriptSource } = await post('Debugger.getScriptSource', { scriptId })
    assert.equal(scriptSource, url === authored ? authoredText : runtimeText)
  }
  assert.deepEqual(
    captures.map(({ receipt }) => receipt),
    scoped.attachments.map(({ owner, subject, edge, component, instance }) => ({
      owner,
      subject,
      edge,
      component,
      instance,
    })),
  )
  process.stdout.write(
    JSON.stringify({
      scoped,
      captured: {
        file,
        sourceDigest: digest(authoredText),
        runtimeDigest: digest(runtimeText),
        captures,
      },
    }) + '\n',
  )
} finally {
  session.disconnect()
}
