import assert from 'node:assert/strict'
import { readFileSync } from 'node:fs'
import { test } from 'node:test'
import { fileURLToPath } from 'node:url'
import { analyzeEffectsSource } from 'eslint-plugin-cordis/analyzer'
import ts from 'typescript'

test('call completion follows each exact wrapper result and keeps distinct authorities separate', () => {
  const file = fileURLToPath(new URL('./shared-call-joins.fixture.ts', import.meta.url))
  const source = readFileSync(file, 'utf8')
  const program = ts.createProgram([file], {
    module: ts.ModuleKind.NodeNext,
    target: ts.ScriptTarget.ES2022,
    strict: true,
    types: ['node'],
  })
  assert.deepEqual(
    ts.getPreEmitDiagnostics(program).map(({ messageText }) => messageText),
    [],
  )

  const { obligations } = analyzeEffectsSource(program, program.getSourceFile(file))
  const lines = source.split('\n')
  function lineOf(marker) {
    const index = lines.findIndex((line) => line.endsWith('// ' + marker))
    assert.ok(index >= 0, marker)
    return index + 1
  }
  function assertSpan(location, marker, expression) {
    const line = lineOf(marker)
    const column = lines[line - 1].indexOf(expression) + 1
    assert.ok(column > 0, expression)
    assert.deepEqual(location, {
      file,
      line,
      column,
      endLine: line,
      endColumn: column + expression.length,
    })
  }
  function nativeAt(kind, field, marker) {
    const facts = obligations.filter(
      ({ evidence }) => evidence.kind === kind && evidence[field].line === lineOf(marker),
    )
    assert.equal(facts.length, 1, marker)
    return facts[0]
  }
  const opening = (marker) => nativeAt('native-file-work', 'site', marker)
  const wrapped = opening('wrapped-open')
  const adopted = opening('adopted-open')
  const forwarded = opening('forwarded-open')
  const adoptedThroughFinally = opening('adopt-finally-open')
  const adoptedAfterCatch = opening('adopt-catch-open')
  const closing = nativeAt('native-file-release', 'acquisition', 'wrapped-close-handle')
  const forwardedClose = nativeAt('native-file-release', 'acquisition', 'forwarded-handle')
  const closedBeforeOverride = nativeAt('native-file-release', 'acquisition', 'override-close-handle')
  const borrowed = obligations.find(
    ({ evidence }) =>
      evidence.kind === 'async-work-ownership' &&
      evidence.ownership === 'source-joined' &&
      evidence.site.line === lineOf('scope-work'),
  )

  assert.deepEqual(
    [
      [wrapped.verdict, wrapped.conditionalOn, wrapped.evidence.completion],
      [adopted.verdict, adopted.conditionalOn, adopted.evidence.completion],
      [
        adoptedThroughFinally.verdict,
        adoptedThroughFinally.conditionalOn,
        adoptedThroughFinally.evidence.completion,
      ],
      [
        adoptedAfterCatch.verdict,
        adoptedAfterCatch.conditionalOn,
        adoptedAfterCatch.evidence.completion,
      ],
      [closing.verdict, closing.conditionalOn, closing.evidence.disposition],
      [
        closedBeforeOverride.verdict,
        closedBeforeOverride.conditionalOn,
        closedBeforeOverride.evidence.disposition,
      ],
      [borrowed?.verdict, borrowed?.evidence.ownership],
    ],
    [
      ['verified', 'native-file-start', 'joined'],
      ['verified', 'native-file-start', 'joined'],
      ['verified', 'native-file-start', 'joined'],
      ['verified', 'native-file-start', 'joined'],
      ['verified', 'native-file-opened', 'joined-close'],
      ['verified', 'native-file-opened', 'joined-close'],
      ['verified', 'source-joined'],
    ],
  )

  assertSpan(wrapped.evidence.site, 'wrapped-open', "open(path, 'r')")
  assertSpan(wrapped.evidence.boundary, 'awaited-open-wrapper', 'await wrapper')
  assertSpan(adopted.evidence.boundary, 'awaited-adopted-wrapper', 'await wrapper')
  assert.equal(forwarded.verdict, 'verified')
  assert.equal(forwarded.evidence.completion, 'joined')
  assertSpan(forwarded.evidence.boundary, 'forwarded-open-boundary', 'await wrapper')
  assert.equal(forwardedClose.verdict, 'verified')
  assert.equal(forwardedClose.evidence.disposition, 'joined-close')
  assertSpan(forwardedClose.evidence.close, 'forwarded-close', 'file.close()')
  assertSpan(forwardedClose.evidence.boundary, 'forwarded-close-boundary', 'await pending')
  assertSpan(adoptedThroughFinally.evidence.boundary, 'adopt-finally-boundary', 'await wrapper')
  assertSpan(adoptedAfterCatch.evidence.boundary, 'adopt-catch-boundary', 'await wrapper')
  assertSpan(closing.evidence.close, 'wrapped-close', 'file.close()')
  assertSpan(closing.evidence.boundary, 'awaited-close-wrapper', 'await wrapper')
  assert.equal(closing.evidence.physicalClose, 'if-close-fulfills')
  assertSpan(closedBeforeOverride.evidence.close, 'override-close', 'file.close()')
  assertSpan(closedBeforeOverride.evidence.boundary, 'awaited-override-wrapper', 'await wrapper')
  assert.equal(closedBeforeOverride.evidence.physicalClose, 'if-close-fulfills')

  const joinedInFinally = opening('joined-in-finally-open')
  assert.equal(joinedInFinally.verdict, 'verified')
  assert.equal(joinedInFinally.conditionalOn, 'native-file-start')
  assert.equal(joinedInFinally.evidence.completion, 'joined')
  assertSpan(joinedInFinally.evidence.site, 'joined-in-finally-open', "open(path, 'r')")
  assertSpan(joinedInFinally.evidence.boundary, 'joined-in-finally-open-boundary', 'await wrapper')
  for (const prefix of ['joined-in-finally', 'rejecting-finally']) {
    const joinedClose = nativeAt('native-file-release', 'acquisition', prefix + '-handle')
    assert.equal(joinedClose.verdict, 'verified', prefix)
    assert.equal(joinedClose.conditionalOn, 'native-file-opened', prefix)
    assert.equal(joinedClose.evidence.disposition, 'joined-close', prefix)
    assert.equal(joinedClose.evidence.physicalClose, 'if-close-fulfills', prefix)
    assertSpan(joinedClose.evidence.close, prefix + '-close', 'file.close()')
    assertSpan(joinedClose.evidence.boundary, prefix + '-close-boundary', 'await wrapper')
  }
  const unrelatedClose = nativeAt('native-file-release', 'acquisition', 'unrelated-close-handle')
  assert.equal(unrelatedClose.verdict, 'unknown')
  assert.equal(unrelatedClose.evidence.disposition, 'unresolved')
  const [scopedFinally] = obligations.filter(
    ({ check, line }) => check === 'async-work-ownership' && line === lineOf('finally-scope-work') + 1,
  )
  assert.equal(scopedFinally?.verdict, 'verified')
  assert.equal(scopedFinally.evidence.ownership, 'source-joined')
  assertSpan(
    scopedFinally.evidence.boundary,
    'finally-scope-boundary',
    'await Promise.allSettled([pending])',
  )
  const escapedRoute = lineOf('escaped-scope-route')
  const [lifetime] = obligations.filter(
    ({ check, line }) => check === 'scope-lifetime' && line === escapedRoute - 1,
  )
  assert.equal(lifetime?.verdict, 'unknown')
  assert.ok(
    !obligations.some(
      ({ evidence, line }) =>
        evidence.ownership === 'source-joined' &&
        line > escapedRoute &&
        line < lineOf('escaped-scope-return'),
    ),
  )
  assertSpan(borrowed.evidence.site, 'scope-work', 'Promise.resolve().then(() => scope.use(Routes))')
  assert.equal(borrowed.evidence.admission, 'conditional-on-success')
  const wrapperStart = lineOf('callback-wrapper') - 1
  const wrapperEnd = lineOf('scope-work') + 1
  assert.deepEqual(borrowed.evidence.helpers, [
    {
      file,
      line: wrapperStart,
      column: lines[wrapperStart - 1].indexOf('runJoined(') + 1,
      endLine: wrapperEnd,
      endColumn: lines[wrapperEnd - 1].indexOf('})') + 3,
    },
  ])

  for (const marker of [
    'abrupt-open',
    'shadowed-open',
    'overridden-open',
    'overwritten-forward-open',
    'opaque-catch-open',
    'opaque-finally-open',
    'opaque-before-finally-open',
    'unrelated-open',
  ]) {
    const fact = opening(marker)
    assert.equal(fact.verdict, 'unknown', marker)
    assert.equal(fact.evidence.completion, 'unresolved', marker)
  }
  const detached = opening('detached-open')
  assert.equal(detached.verdict, 'refuted')
  assert.equal(detached.evidence.completion, 'detached')
  assertSpan(detached.evidence.boundary, 'detached-exit', "return 'done'")
})
