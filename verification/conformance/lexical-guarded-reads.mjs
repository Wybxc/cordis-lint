import assert from 'node:assert/strict'
import { execFileSync } from 'node:child_process'
import { readFileSync, realpathSync } from 'node:fs'
import { Session } from 'node:inspector'
import { stripTypeScriptTypes } from 'node:module'
import { pathToFileURL } from 'node:url'

import { lexicalGuardedFile, runLexicalGuardedEvidence } from './lexical-guarded-evidence.mjs'

/** Observe the fixture’s fixed reads from a fresh Node process. */
export async function observeGuardedLexicalReads() {
  const file = realpathSync(lexicalGuardedFile)
  const script = pathToFileURL(file).href
  const source = readFileSync(new URL(script), 'utf8')
  const targets = [
    ['version', 'const currentVersion = () => version', 'version', undefined],
    ['numeric-guard', 'if (capturedVersion > 2)', 'capturedVersion', undefined],
    ['prior-tdz', 'const read = () => ready', 'ready', 'factory'],
    [
      'cached-capture',
      "if (typeof refresh === 'boolean' && refresh) return step()",
      'refresh',
      'create',
    ],
    ['repeat-capture', "if (typeof refresh === 'boolean' && refresh) {", 'refresh', 'create'],
  ]
  const session = new Session()
  const scripts = new Set()
  const breakpoints = new Map()
  const captures = []
  let failure
  const post = (method, params = {}) =>
    new Promise((resolve, reject) =>
      session.post(method, params, (error, result) => (error ? reject(error) : resolve(result))),
    )
  session.connect()
  session.on('Debugger.scriptParsed', ({ params }) => {
    if (params.url === script) scripts.add(params.scriptId)
  })
  session.on('Debugger.paused', ({ params }) => {
    const { hitBreakpoints, callFrames } = params
    const target = breakpoints.get(hitBreakpoints[0])
    const [current] = callFrames
    const at = (frame) => ({
      file,
      line: frame.location.lineNumber + 1,
      column: frame.location.columnNumber + 1,
    })
    const resume = () =>
      session.post('Debugger.resume', (error) => {
        if (error) failure ??= error
      })
    const read = (frame, key, callback) =>
      session.post(
        'Debugger.evaluateOnCallFrame',
        {
          callFrameId: frame.callFrameId,
          expression: key,
          silent: true,
          throwOnSideEffect: true,
          returnByValue: true,
        },
        (error, result) => {
          if (error) {
            failure ??= error
            resume()
            return
          }
          try {
            if (result.exceptionDetails) {
              assert.equal(result.exceptionDetails.exception?.className, 'ReferenceError')
              callback({ kind: 'unavailable' })
            } else {
              assert.ok(
                typeof result.result.value === 'number' || typeof result.result.value === 'boolean',
              )
              callback({ kind: 'value', value: result.result.value })
            }
          } catch (error) {
            failure ??= error
            resume()
          }
        },
      )
    try {
      assert.equal(hitBreakpoints.length, 1)
      assert.ok(target)
      assert.ok(scripts.has(current.location.scriptId))
      assert.equal(current.location.lineNumber, target.lineNumber)
      const caller = target.caller ? callFrames[1] : undefined
      if (target.caller) {
        assert.equal(caller?.functionName, target.caller)
        assert.equal(caller.location.scriptId, current.location.scriptId)
      }
      read(current, target.key, (answer) => {
        if (caller)
          read(caller, target.key, (contrast) => {
            captures.push({ case: target.label, at: at(current), answer, caller: at(caller), contrast })
            resume()
          })
        else {
          captures.push({ case: target.label, at: at(current), answer })
          resume()
        }
      })
    } catch (error) {
      failure ??= error
      resume()
    }
  })
  try {
    await post('Debugger.enable')
    for (const [label, marker, key, caller] of targets) {
      const start = source.indexOf(marker)
      assert.ok(start >= 0 && start === source.lastIndexOf(marker), label)
      const offset =
        label === 'version' || label === 'prior-tdz' ? start + marker.lastIndexOf(key) : start
      const prefix = source.slice(0, offset).split('\n')
      const lineNumber = prefix.length - 1
      const { breakpointId } = await post('Debugger.setBreakpointByUrl', {
        url: script,
        lineNumber,
        columnNumber: prefix.at(-1).length,
      })
      breakpoints.set(breakpointId, { label, key, caller, lineNumber })
    }
    await runLexicalGuardedEvidence()
    if (failure) throw failure
    assert.equal(scripts.size, 1)
    const [scriptId] = scripts
    const { scriptSource } = await post('Debugger.getScriptSource', { scriptId })
    const stripped = stripTypeScriptTypes(source, { mode: 'strip' })
    assert.deepEqual(
      stripped.split('\n').map((line) => line.length),
      source.split('\n').map((line) => line.length),
    )
    assert.ok(scriptSource === stripped || scriptSource === stripped + '\n\n//# sourceURL=' + script)
    assert.deepEqual(
      captures.map(({ case: id }) => id),
      targets.map(([id]) => id),
    )
    return captures
  } finally {
    session.disconnect()
  }
}

export function observeGuardedLexicalReadsInChild() {
  const output = execFileSync(
    process.execPath,
    [
      '--input-type=module',
      '--eval',
      `import { observeGuardedLexicalReads } from ${JSON.stringify(import.meta.url)};
         process.stdout.write(JSON.stringify(await observeGuardedLexicalReads()));`,
    ],
    { encoding: 'utf8', timeout: 10_000 },
  )
  return JSON.parse(output)
}
