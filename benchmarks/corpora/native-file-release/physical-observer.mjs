import assert from 'node:assert/strict'
import { readFileSync, realpathSync } from 'node:fs'
import { Session } from 'node:inspector'
import { stripTypeScriptTypes } from 'node:module'
import { pathToFileURL } from 'node:url'

const url = pathToFileURL(realpathSync(new URL('programs.ts', import.meta.url))).href
const authored = readFileSync(new URL(url), 'utf8')
const expected = stripTypeScriptTypes(authored, { mode: 'strip' })
const groups = [
  [...authored.matchAll(/\w+Work\.(opened|decoy)\.resolve\((file|other)\.fd\)/g)].map((match) => ({
    kind: match[1],
    ref: match[2],
    offset: match.index,
  })),
  [...authored.matchAll(/\b(?:await|void) (same|file|other)\.close\(\)/g)].map((match) => ({
    kind: 'close',
    ref: match[1],
    text: match[0],
    offset: match.index + match[0].indexOf(match[1]),
  })),
]
const records = groups.flat()
assert.equal(records.filter(({ kind }) => kind === 'opened').length, 7)
assert.equal(records.filter(({ kind }) => kind === 'decoy').length, 1)

export async function openPhysicalObserver() {
  const session = new Session()
  const probes = new Map()
  const events = []
  let script
  let failure
  const group = 'cordis-held-file-release'
  const remember = (error) => {
    failure ??= error
  }
  const post = (method, params = {}) =>
    new Promise((resolve, reject) =>
      session.post(method, params, (error, result) => (error ? reject(error) : resolve(result))),
    )
  const resume = () =>
    session.post('Debugger.resume', (error) => {
      if (error) remember(error)
    })
  session.on('Debugger.scriptParsed', ({ params }) => {
    if (params.url === url) script = params.scriptId
  })
  session.on('Debugger.paused', ({ params: { hitBreakpoints, callFrames } }) => {
    try {
      assert.equal(hitBreakpoints.length, 1)
      const point = probes.get(hitBreakpoints[0])
      const [frame] = callFrames
      assert.ok(point)
      assert.equal(frame.location.scriptId, script)
      assert.equal(frame.location.lineNumber, point.lineNumber)
      const at = { line: frame.location.lineNumber + 1, column: frame.location.columnNumber + 1 }
      session.post(
        'Debugger.evaluateOnCallFrame',
        {
          callFrameId: frame.callFrameId,
          expression: point.kind === 'close' ? `${point.ref}.fd` : point.ref,
          objectGroup: group,
          returnByValue: point.kind === 'close',
          silent: true,
          throwOnSideEffect: true,
        },
        (error, response) => {
          try {
            assert.ifError(error)
            assert.ok(!response.exceptionDetails)
            if (point.kind === 'close') {
              assert.ok(Number.isSafeInteger(response.result.value))
              events.push({ kind: point.kind, at, fd: response.result.value })
            } else {
              assert.equal(response.result.className, 'FileHandle')
              assert.ok(response.result.objectId)
              events.push({ kind: point.kind, at, objectId: response.result.objectId })
            }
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
    for (const probe of records) {
      const parts = authored.slice(0, probe.offset).split('\n')
      const lineNumber = parts.length - 1
      const installed = await post('Debugger.setBreakpointByUrl', {
        url,
        lineNumber,
        columnNumber: parts.at(-1).length,
      })
      assert.deepEqual(
        installed.locations,
        [],
        'Load the fixture only after installing the passive points.',
      )
      probes.set(installed.breakpointId, { ...probe, lineNumber })
    }
    const fixture = await import(url)
    const { scriptSource } = await post('Debugger.getScriptSource', { scriptId: script })
    assert.ok(scriptSource === expected || scriptSource === expected + '\n\n//# sourceURL=' + url)
    return {
      fixture,
      mark: () => events.length,
      since(mark) {
        if (failure) throw failure
        return events.slice(mark)
      },
      async cleanup({ objectId }) {
        const response = await post('Runtime.callFunctionOn', {
          objectId,
          functionDeclaration: 'function () { return this.close() }',
          awaitPromise: true,
          returnByValue: true,
          silent: true,
        })
        assert.ok(
          !response.exceptionDetails,
          'Physical fallback must close the originally observed object.',
        )
      },
      async disconnect() {
        try {
          await post('Runtime.releaseObjectGroup', { objectGroup: group })
        } finally {
          session.disconnect()
        }
      },
    }
  } catch (error) {
    session.disconnect()
    throw error
  }
}
