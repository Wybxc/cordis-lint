import assert from 'node:assert/strict'
import { execFileSync } from 'node:child_process'
import { createHash } from 'node:crypto'
import { readFileSync } from 'node:fs'
import ts from 'typescript'
import { one } from './async-source-bridge.mjs'

const digest = (bytes) => createHash('sha256').update(bytes).digest('hex')

export function readForkObservation(module, entry) {
  return JSON.parse(
    execFileSync(
      process.execPath,
      [
        '--input-type=module',
        '--eval',
        `const runner = await import(${JSON.stringify(module)});
           process.stdout.write(JSON.stringify(await runner[${JSON.stringify(entry)}]()));`,
      ],
      { encoding: 'utf8', timeout: 30_000, maxBuffer: 2 * 1024 * 1024 },
    ),
  )
}

export function checkedForkSource(file, observation) {
  const program = ts.createProgram([file], {
    module: ts.ModuleKind.NodeNext,
    target: ts.ScriptTarget.ES2022,
    lib: ['lib.es2024.d.ts'],
    strict: true,
    noEmit: true,
    types: ['node'],
  })
  assert.deepEqual(ts.getPreEmitDiagnostics(program), [])
  const source = program.getSourceFile(file)
  assert.ok(source)
  assert.equal(digest(source.text), observation.sourceSha256)
  assert.equal(digest(readFileSync(file)), observation.sourceSha256)
  assert.equal(
    digest(readFileSync(new URL('../../packages/cordis-safe/lib/effects/runtime.js', import.meta.url))),
    observation.runtimeSha256,
  )

  const calls = []
  function visit(node) {
    if (ts.isCallExpression(node)) calls.push(node)
    ts.forEachChild(node, visit)
  }
  visit(source)
  return { program, source, calls }
}

export function exportedBinding(source, name) {
  return one(
    source.statements.flatMap((statement) =>
      ts.isVariableStatement(statement) &&
      statement.modifiers?.some(({ kind }) => kind === ts.SyntaxKind.ExportKeyword)
        ? statement.declarationList.declarations.filter(
            (entry) => ts.isIdentifier(entry.name) && entry.name.text === name,
          )
        : [],
    ),
    'The authored fixture exports ' + name,
  )
}

export function siteWire(source, node) {
  const first = source.getLineAndCharacterOfPosition(node.getStart(source))
  const last = source.getLineAndCharacterOfPosition(node.end)
  return [0, first.line + 1, first.character + 1, last.line + 1, last.character + 1].join(':')
}

export function checkOccurrence(source, node, { file, offset, line, column }) {
  assert.equal(file, source.fileName)
  assert.equal(source.getPositionOfLineAndCharacter(line - 1, column - 1), offset)
  assert.equal(node.getStart(source), offset)
}

export function candidatePath(source, calls, { site, helpers }) {
  return [site, ...helpers]
    .map((occurrence) => {
      const call = one(
        calls.filter((node) => node.getStart(source) === occurrence.offset),
        'Exact authored call.',
      )
      checkOccurrence(source, call, occurrence)
      return siteWire(source, call)
    })
    .join(';')
}

export function observedCalls(source, calls, points) {
  return points.map(({ line, column }) => {
    const offset = source.getPositionOfLineAndCharacter(line - 1, column - 1)
    const containing = calls
      .filter((node) => node.getStart(source) <= offset && offset < node.end)
      .sort((a, b) => a.end - a.getStart(source) - (b.end - b.getStart(source)))
    assert.ok(containing.length > 0, 'V8 must stop inside an authored call expression.')
    const [nearest, outer] = containing
    assert.ok(
      !outer || (outer.getStart(source) <= nearest.getStart(source) && nearest.end <= outer.end),
    )
    return nearest
  })
}

export function observedPath(source, calls) {
  const [leaf, ...callers] = calls
  return [leaf, ...callers.reverse()].map((call) => siteWire(source, call)).join(';')
}

export function authorityWire({ receiver, bindings }) {
  const encoded = bindings.map(({ kind, target, source }) => {
    assert.ok(kind === 'alias' || kind === 'with-scope')
    return (kind === 'alias' ? 'a:' : 'm:') + target + ':' + source
  })
  return [receiver, encoded.join(',') || '-']
}
