import assert from 'node:assert/strict'
import { execFileSync } from 'node:child_process'
import { createHash } from 'node:crypto'
import { readFileSync, realpathSync } from 'node:fs'
import { fileURLToPath } from 'node:url'
import ts from 'typescript'
import { observeAsyncForks } from './async-fork-observer.mjs'
import {
  captureInvocation,
  forkWire,
  one,
  physicalInvocation,
  verifySourceForkReceipts,
} from './async-source-bridge.mjs'
import { checkReplay, wireDirectLifecycle } from './direct-lifecycle.mjs'

const fixture = realpathSync(fileURLToPath(new URL('./fixtures/async-path-http.ts', import.meta.url)))
const digest = (bytes) => createHash('sha256').update(bytes).digest('hex')

export async function observeAsyncPathHttp() {
  const { runAsyncPathHttp } = await import('./async-path-http-execution.mjs')
  return observeAsyncForks(fixture, runAsyncPathHttp)
}

export function readAsyncPathHttpObservation() {
  return JSON.parse(
    execFileSync(
      process.execPath,
      [
        '--input-type=module',
        '--eval',
        `import { observeAsyncPathHttp } from ${JSON.stringify(import.meta.url)};
           process.stdout.write(JSON.stringify(await observeAsyncPathHttp()));`,
      ],
      { encoding: 'utf8', timeout: 30_000, maxBuffer: 2 * 1024 * 1024 },
    ),
  )
}

function sourceCalls(source) {
  const calls = []
  function visit(node) {
    if (ts.isCallExpression(node)) {
      calls.push({ start: node.getStart(source), end: node.end })
    }
    ts.forEachChild(node, visit)
  }
  visit(source)
  return calls
}

function siteWire(source, { start, end }) {
  const first = source.getLineAndCharacterOfPosition(start)
  const last = source.getLineAndCharacterOfPosition(end)
  return [0, first.line + 1, first.character + 1, last.line + 1, last.character + 1].join(':')
}

function registrationSite(source, checker) {
  function declaration(name) {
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

  const factory = declaration('Exporter').initializer
  assert.ok(ts.isCallExpression(factory))
  const [metadata, activation] = factory.arguments
  assert.ok(ts.isObjectLiteralExpression(metadata) && ts.isArrowFunction(activation))
  assert.ok(ts.isBlock(activation.body) && activation.body.statements.length === 1)
  const [statement] = activation.body.statements
  assert.ok(ts.isExpressionStatement(statement) && ts.isCallExpression(statement.expression))
  const registration = statement.expression
  const {
    expression: method,
    arguments: [key, handler],
  } = registration
  assert.ok(ts.isPropertyAccessExpression(method) && method.name.text === 'get')
  assert.ok(ts.isStringLiteral(key) && key.text === '/report' && ts.isArrowFunction(handler))
  const use = method.expression
  assert.ok(ts.isCallExpression(use))
  assert.ok(ts.isPropertyAccessExpression(use.expression) && use.expression.name.text === 'use')
  assert.equal(
    checker.getSymbolAtLocation(use.expression.expression),
    checker.getSymbolAtLocation(activation.parameters[0].name),
  )
  assert.equal(
    checker.getSymbolAtLocation(use.arguments[0]),
    checker.getSymbolAtLocation(declaration('Http').name),
  )
  return { start: registration.getStart(source), end: registration.end }
}

function pathForCandidate(source, calls, candidate) {
  const wire = ({ file, offset, line, column }) => {
    assert.equal(file, source.fileName)
    assert.equal(source.getPositionOfLineAndCharacter(line - 1, column - 1), offset)
    return siteWire(
      source,
      one(
        calls.filter(({ start }) => start === offset),
        'Exact authored call.',
      ),
    )
  }
  return [candidate.site, ...candidate.helpers].map(wire).join(';')
}

function observedPath(source, calls, points) {
  const frames = points.map(({ line, column }) => {
    const offset = source.getPositionOfLineAndCharacter(line - 1, column - 1)
    const containing = calls
      .filter(({ start, end }) => start <= offset && offset < end)
      .sort((a, b) => a.end - a.start - (b.end - b.start))
    assert.ok(containing.length > 0, 'V8 must stop inside an authored call expression.')
    const [nearest, outer] = containing
    assert.ok(!outer || (outer.start <= nearest.start && nearest.end <= outer.end))
    return siteWire(source, nearest)
  })
  const [leaf, ...outerToInner] = frames
  return [leaf, ...outerToInner.reverse()].join(';')
}

function origin({ owner, registry, registration }) {
  return [owner, registry, registration]
}

function markedFork(target, observed, anchor) {
  const { child, selected } = target
  const { receiver, bindings } = anchor.claim.word
  const encoded = bindings.map(({ kind, target: to, source: from }) => {
    assert.ok(kind === 'alias' || kind === 'with-scope')
    return (kind === 'alias' ? 'a:' : 'm:') + to + ':' + from
  })
  return [
    'source-mark-fork',
    child.parent,
    child.work,
    child.call,
    ...origin(selected),
    observed.registration,
    observed.path,
    anchor.target.selected.call,
    ...origin(anchor.target.selected),
    anchor.registration,
    anchor.path,
    receiver,
    encoded.join(',') || '-',
  ].join(' ')
}

export function verifyAsyncPathHttp(replay, inspectAsyncSourcePaths) {
  const observation = readAsyncPathHttpObservation()
  const program = ts.createProgram([fixture], {
    module: ts.ModuleKind.NodeNext,
    target: ts.ScriptTarget.ES2022,
    lib: ['lib.es2024.d.ts'],
    strict: true,
    noEmit: true,
    types: ['node'],
  })
  assert.deepEqual(ts.getPreEmitDiagnostics(program), [])
  const source = program.getSourceFile(fixture)
  assert.ok(source)
  assert.equal(digest(source.text), observation.sourceSha256)
  assert.equal(digest(readFileSync(fixture)), observation.sourceSha256)
  assert.equal(
    digest(readFileSync(new URL('../../packages/cordis-safe/lib/effects/runtime.js', import.meta.url))),
    observation.runtimeSha256,
  )
  const result = inspectAsyncSourcePaths(program, source, { component: 'Exporter', registration: 0 })
  assert.equal(result.status, 'candidate', JSON.stringify(result))
  assert.equal(result.paths.length, 2)
  const calls = sourceCalls(source)
  const authoredRegistration = registrationSite(source, program.getTypeChecker())
  const registration = siteWire(source, authoredRegistration)
  const candidates = result.paths.map((claim) => {
    assert.equal(claim.sourceSha256, observation.sourceSha256)
    assert.equal(claim.componentExport, 'Exporter')
    assert.equal(claim.registrationCount, 1)
    assert.equal(claim.registration.ordinal, 0)
    assert.equal(claim.registration.member, 'get')
    assert.equal(claim.registration.at.offset, authoredRegistration.start)
    assert.equal(
      source.getPositionOfLineAndCharacter(
        claim.registration.at.line - 1,
        claim.registration.at.column - 1,
      ),
      authoredRegistration.start,
    )
    return { claim, registration, path: pathForCandidate(source, calls, claim) }
  })
  const [first, second] = candidates
  assert.deepEqual(first.claim.registration, second.claim.registration)
  assert.deepEqual(first.claim.word, second.claim.word)
  assert.deepEqual(first.claim.site, second.claim.site, 'The fork expression is shared by both routes.')
  assert.notEqual(first.path, second.path, 'The outer helper call sites must distinguish the routes.')

  const { trace, runs, actor, lane, realm } = observation.result
  assert.deepEqual(
    runs.map(({ full }) => full),
    [true, false],
  )
  assert.equal(observation.hits.length, runs.length)
  const forks = runs.map(({ full, start, end }) => {
    // Indices keep the original receipt identity after JSON transport.
    const captured = captureInvocation(trace.slice(start, end), actor, lane, realm)
    const hit = one(
      observation.hits.filter(({ event }) => event.parent === captured.selected.call),
      'One independently observed fork for this exact parent.',
    )
    const { kind, parent, work, call } = captured.child
    assert.deepEqual(hit.event, { kind, parent, work, call })
    const path = observedPath(source, calls, hit.points)
    const candidate = one(
      candidates.filter((item) => item.path === path),
      'Exact active source path.',
    )
    assert.deepEqual(
      candidate.claim.guards.map(({ outcome }) => outcome),
      [full],
    )
    const target = physicalInvocation(trace, captured, candidate.claim)
    return { ...candidate, target, observed: { path, registration } }
  })
  assert.deepEqual(origin(forks[0].target.selected), origin(forks[1].target.selected))
  assert.notEqual(forks[0].target.selected.call, forks[1].target.selected.call)

  const probes = new Map()
  const marked = forks.map((fork, index) => {
    const other = forks[1 - index]
    const { target, observed } = fork
    const legacy = forkWire(target.child, target.selected, other.claim.word)
    const prefix = trace.slice(0, target.fork).map((event) => ({ command: wireDirectLifecycle(event) }))
    checkReplay(
      replay,
      [...prefix, { command: legacy }],
      'origin alone cannot distinguish helper paths',
    )
    probes.set(target.fork, [
      [
        'use the other eligible helper route under this same parent and registration',
        markedFork(target, observed, { ...fork, path: other.path, claim: other.claim }),
      ],
      [
        'use the exact helper path of a different invocation of the same registration',
        markedFork(target, observed, { ...fork, target: other.target }),
      ],
    ])
    return { ...fork, command: markedFork(target, observed, fork) }
  })
  return verifySourceForkReceipts(replay, trace, marked, probes)
}
