import assert from 'node:assert/strict'
import { readFileSync } from 'node:fs'
import { test } from 'node:test'
import { fileURLToPath } from 'node:url'
import { analyzeEffectsSource } from 'eslint-plugin-cordis/analyzer'
import ts from 'typescript'

test('lifecycle work and file release follow authenticated standard Promise outcomes', () => {
  const file = fileURLToPath(new URL('./shared-promise-outcomes.fixture.ts', import.meta.url))
  const lines = readFileSync(file, 'utf8').split('\n')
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
  function fact(kind, field, marker) {
    const matches = obligations.filter(
      ({ evidence }) => evidence.kind === kind && evidence[field]?.line === lineOf(marker),
    )
    assert.equal(matches.length, 1, marker)
    return matches[0]
  }
  const workAt = (marker) => fact('native-file-work', 'site', marker)
  const releaseAt = (marker) => fact('native-file-release', 'acquisition', marker)

  const then = workAt('then-open')
  const all = workAt('all-open')
  const settled = releaseAt('settled-handle')
  const sharedBranches = releaseAt('shared-branches-handle')
  const driver = releaseAt('driver-handle')
  assert.deepEqual(
    [
      [then.verdict, then.conditionalOn, then.evidence.completion],
      [all.verdict, all.conditionalOn, all.evidence.completion],
      [settled.verdict, settled.conditionalOn, settled.evidence.disposition],
      [sharedBranches.verdict, sharedBranches.conditionalOn, sharedBranches.evidence.disposition],
      [driver.verdict, driver.conditionalOn, driver.evidence.disposition],
    ],
    [
      ['verified', 'native-file-start', 'joined'],
      ['verified', 'native-file-start', 'joined'],
      ['verified', 'native-file-opened', 'joined-close'],
      ['verified', 'native-file-opened', 'joined-close'],
      ['verified', 'managed-file-admitted', 'joined-close'],
    ],
  )
  for (const receipt of [then, all, settled, sharedBranches, driver]) {
    assert.equal(receipt.evidence.promiseAssumption, 'standard-promise-intrinsics')
  }
  assertSpan(then.evidence.site, 'then-open', "open(path, 'r')")
  assertSpan(then.evidence.boundary, 'joined-then', 'await result.derived')
  assertSpan(all.evidence.site, 'all-open', "open(path, 'r')")
  assertSpan(all.evidence.boundary, 'joined-all', 'await aggregate')
  assertSpan(settled.evidence.close, 'settled-close', 'file.close()')
  assertSpan(settled.evidence.boundary, 'joined-all-settled', 'await aggregate')
  assertSpan(sharedBranches.evidence.close, 'shared-branches-close', 'file.close()')
  assertSpan(sharedBranches.evidence.boundary, 'joined-branches', 'await Promise.all([first, second])')
  assertSpan(driver.evidence.close, 'driver-close', 'lease.file.close()')
  assertSpan(driver.evidence.boundary, 'joined-driver', 'await aggregate')
  assert.equal(settled.evidence.physicalClose, 'if-close-fulfills')
  assert.equal(sharedBranches.evidence.physicalClose, 'if-close-fulfills')
  assert.equal(driver.evidence.physicalClose, 'if-close-fulfills')

  function sourceWorkAt(marker) {
    const line = lineOf(marker) + 1
    const matches = obligations.filter(
      (item) => item.check === 'async-work-ownership' && item.line === line,
    )
    assert.equal(matches.length, 1, marker)
    return { item: matches[0], line }
  }
  const { item: scopeJoined, line: sourceLine } = sourceWorkAt('scope-settled-work')
  assert.equal(scopeJoined.verdict, 'verified')
  assert.equal(scopeJoined.evidence.kind, 'async-work-ownership')
  assert.equal(scopeJoined.evidence.ownership, 'source-joined')
  assert.equal(scopeJoined.evidence.admission, 'conditional-on-success')
  assert.equal(scopeJoined.evidence.assumption, 'standard-scheduler-intrinsics')
  assert.equal(scopeJoined.evidence.promiseAssumption, 'standard-promise-intrinsics')
  assertSpan(
    scopeJoined.evidence.boundary,
    'scope-settled-join',
    "await Promise.allSettled([pending, Promise.reject('early')])",
  )
  assert.deepEqual(scopeJoined.evidence.site, {
    file,
    line: sourceLine,
    column: lines[sourceLine - 1].indexOf('Promise.resolve()') + 1,
    endLine: sourceLine + 2,
    endColumn: lines[sourceLine + 1].indexOf('})') + 3,
  })
  const { item: scopeUnresolved } = sourceWorkAt('scope-fail-fast-work')
  assert.equal(scopeUnresolved.verdict, 'unknown')
  assert.equal(scopeUnresolved.evidence.kind, 'direct-effect-source')
  assert.equal(scopeUnresolved.evidence.runtimeGate, 'invocation-work-ownership')

  const failFast = releaseAt('fail-fast-handle')
  assert.equal(failFast.verdict, 'unknown')
  assert.equal(failFast.evidence.disposition, 'unresolved')
  for (const marker of [
    'fail-fast-open',
    'foreign-open',
    'counterfeit-then-open',
    'abrupt-then-open',
    'shadowed-open',
    'race-open',
    'sparse-open',
    'spread-open',
    'mutable-open',
  ]) {
    const item = workAt(marker)
    assert.equal(item.verdict, 'unknown', marker)
    assert.equal(item.evidence.completion, 'unresolved', marker)
  }
})

test('an independent rejection can settle all while allSettled still waits for the tracked input', async () => {
  const held = Promise.withResolvers()
  const reason = new Error('early rejection')
  const rejected = Promise.reject(reason)
  let complete = false
  const aggregate = Promise.allSettled([held.promise, rejected]).then((outcomes) => {
    complete = true
    return outcomes
  })

  await assert.rejects(Promise.all([held.promise, rejected]), (error) => error === reason)
  assert.equal(complete, false)
  held.resolve('work finished')
  assert.deepEqual(await aggregate, [
    { status: 'fulfilled', value: 'work finished' },
    { status: 'rejected', reason },
  ])
})
