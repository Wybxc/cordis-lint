import assert from 'node:assert/strict'
import { readFileSync } from 'node:fs'
import { test } from 'node:test'
import { fileURLToPath } from 'node:url'
import { analyzeEffectsSource } from 'eslint-plugin-cordis/analyzer'
import ts from 'typescript'

test('lifecycle checks distinguish own data aliases from opaque access and same-name handles', () => {
  const file = fileURLToPath(new URL('./shared-own-values.fixture.ts', import.meta.url))
  const definition = readFileSync(file, 'utf8')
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
  const lines = definition.split('\n')
  function lineOf(marker) {
    const index = lines.findIndex((line) => line.endsWith('// ' + marker))
    assert.ok(index >= 0, marker)
    return index + 1
  }
  function rangeOf(marker, expression) {
    const line = lineOf(marker)
    const column = lines[line - 1].indexOf(expression) + 1
    assert.ok(column > 0, expression)
    return { file, line, column, endLine: line, endColumn: column + expression.length }
  }
  function evidenceAt(kind, field, marker) {
    const facts = obligations.filter(
      (item) => item.evidence.kind === kind && item.evidence[field].line === lineOf(marker),
    )
    assert.equal(facts.length, 1, marker)
    return facts[0]
  }

  const opened = evidenceAt('native-file-work', 'site', 'open-task')
  const closed = evidenceAt('native-file-release', 'acquisition', 'close-handle')
  assert.deepEqual(
    [
      [opened.verdict, opened.conditionalOn, opened.evidence.completion],
      [closed.verdict, closed.conditionalOn, closed.evidence.disposition],
    ],
    [
      ['verified', 'native-file-start', 'joined'],
      ['verified', 'native-file-opened', 'joined-close'],
    ],
  )
  assert.deepEqual(opened.evidence.site, rangeOf('open-task', "open(path, 'r')"))
  assert.deepEqual(opened.evidence.boundary, rangeOf('open-join', 'await saved'))
  assert.deepEqual(closed.evidence.close, rangeOf('close-task', 'same.close()'))
  assert.deepEqual(closed.evidence.boundary, rangeOf('close-join', 'await saved'))
  assert.equal(closed.evidence.physicalClose, 'if-close-fulfills')

  const getter = evidenceAt('native-file-release', 'acquisition', 'getter-handle')
  assert.equal(getter.verdict, 'unknown')
  assert.equal(getter.evidence.disposition, 'unresolved')
  for (const marker of ['optional-open', 'absent-open', 'overwritten-open']) {
    const work = evidenceAt('native-file-work', 'site', marker)
    assert.equal(work.verdict, 'unknown', marker)
    assert.equal(work.evidence.completion, 'unresolved', marker)
  }

  const wrong = evidenceAt('native-file-release', 'acquisition', 'original-handle')
  assert.equal(wrong.verdict, 'refuted')
  assert.equal(wrong.evidence.disposition, 'wrong-handle')
  assert.deepEqual(wrong.evidence.otherAcquisition, rangeOf('shadow-handle', "open(path, 'r')"))
  assert.deepEqual(wrong.evidence.close, rangeOf('shadow-close', 'file.close()'))

  const continuationAt = (marker) => {
    const callbackLine = lineOf(marker) - 1
    return obligations.find(
      ({ check, line }) => check === 'ordered-continuation' && line === callbackLine,
    )
  }
  const affine = continuationAt('retained-next')
  assert.equal(affine?.verdict, 'verified')
  assert.equal(affine.evidence.continuationUpperBound, 1)
  assert.equal(continuationAt('getter-next')?.verdict, 'unknown')
})
