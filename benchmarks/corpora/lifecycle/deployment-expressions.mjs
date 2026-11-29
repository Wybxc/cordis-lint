import assert from 'node:assert/strict'
import { relative } from 'node:path'
import { fileURLToPath } from 'node:url'
import ts from 'typescript'

const root = fileURLToPath(new URL('../../../', import.meta.url))

function range(source, node) {
  const start = source.getLineAndCharacterOfPosition(node.getStart(source))
  const end = source.getLineAndCharacterOfPosition(node.getEnd())
  return {
    line: start.line + 1,
    column: start.character + 1,
    endLine: end.line + 1,
    endColumn: end.character + 1,
  }
}

function sameRange(left, right) {
  return (
    left.line === right.line &&
    left.column === right.column &&
    left.endLine === right.endLine &&
    left.endColumn === right.endColumn
  )
}

/** Resolve a V8 program counter against the original, authenticated TypeScript. */
function callAt(frame, scripts) {
  const { file, line, column, async } = frame
  const source = scripts.get(file)
  assert.ok(source, 'Expected a pinned authored script.')
  assert.ok(Number.isSafeInteger(line) && line > 0)
  assert.ok(Number.isSafeInteger(column) && column > 0)
  assert.equal(typeof async, 'boolean')
  const lines = source.getLineStarts()
  const start = lines[line - 1]
  assert.ok(start !== undefined, 'Expected an authored source line.')
  const offset = start + column - 1
  assert.ok(offset < (lines[line] ?? source.end), 'Expected a position on the authored line.')

  let call
  function visit(node) {
    if (offset < node.getStart(source) || offset >= node.getEnd()) return
    if (ts.isCallExpression(node)) call = node
    ts.forEachChild(node, visit)
  }
  ts.forEachChild(source, visit)
  if (!call) return { async }
  let callable = call.parent
  while (callable && !ts.isFunctionLike(callable)) callable = callable.parent
  return {
    site: { file, ...range(source, call) },
    callable: callable && range(source, callable),
    async,
  }
}

function observedAttempt(attempt, scripts, callbackFile, callback) {
  const innerToOuter = [
    callAt(attempt.site, scripts),
    ...[...attempt.via].reverse().map((frame) => callAt(frame, scripts)),
  ]
  const boundary = innerToOuter.findIndex(
    ({ site, callable }) => site?.file === callbackFile && callable && sameRange(callable, callback),
  )
  const frames = boundary < 0 ? innerToOuter : innerToOuter.slice(0, boundary + 1)
  const completePath = boundary >= 0 && frames.every(({ site }) => site !== undefined)
  const [leaf, ...callers] = frames
  return {
    event: attempt.event.kind,
    ...(leaf.site && { site: leaf.site, async: leaf.async }),
    via: callers.reverse().flatMap(({ site, async }) => (site ? [{ ...site, async }] : [])),
    completePath,
  }
}

function sameSite(left, right) {
  return left.file === right.file && sameRange(left, right)
}

function candidateAgreement(actual, candidate) {
  if (!candidate || actual.length === 0) return
  if (actual.some(({ completePath }) => !completePath)) return 'incomplete'
  return actual.length === candidate.attempts.length &&
    actual.every(
      ({ site, via }, i) =>
        sameSite(site, candidate.attempts[i].site) &&
        via.length === candidate.attempts[i].via.length &&
        via.every((caller, j) => sameSite(caller, candidate.attempts[i].via[j])),
    )
    ? 'exact'
    : 'different'
}

function relativeSite(site) {
  return { ...site, file: relative(root, site.file) }
}

/** Join authored frames to exact recorder events before comparing any source candidates. */
export function joinContinuationExpressions(observation, scripts, callbackFile, callback, candidate) {
  const expected = observation.trace.filter(
    ({ kind }) => kind === 'ordered-next' || kind === 'ordered-next-refused',
  )
  const captured = observation.expressionAttempts
  assert.deepEqual(
    captured.map(({ event }) => event),
    expected,
    observation.id + ' exact observed request/index/call/work sequence',
  )
  const observed = captured.map((attempt) => observedAttempt(attempt, scripts, callbackFile, callback))
  const agreement = candidateAgreement(observed, candidate)
  return {
    kind: 'v8-authored-call-stack',
    attempts: observed.map(({ site, via, ...attempt }) => ({
      ...attempt,
      ...(site && { site: relativeSite(site) }),
      via: via.map(relativeSite),
    })),
    ...(agreement && { candidateAgreement: agreement }),
  }
}
