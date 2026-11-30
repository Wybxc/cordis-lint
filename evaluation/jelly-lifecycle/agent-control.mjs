import assert from 'node:assert/strict'
import { readFileSync } from 'node:fs'
import { resolve } from 'node:path'
import ts from 'typescript'
import {
  assertAgentFileSourceClaim,
  runAgentFileLifetimeEvidence,
  validateAgentFileLifetime,
} from '../../verification/conformance/agent-file-lifetime.mjs'

export const agentEntry = 'evaluation/jelly-lifecycle/agent-entry.mjs'
export const agentApp = 'examples/agent-harness/app.ts'
export const agentDomain = 'examples/agent-harness/domain.ts'
export const agentFiles = [agentApp, agentDomain]

function one(rows, predicate, label) {
  const matches = rows.filter(predicate)
  assert.equal(matches.length, 1, label)
  return matches[0]
}

function nodes(source, predicate) {
  const matches = []
  function visit(node) {
    if (predicate(node)) matches.push(node)
    ts.forEachChild(node, visit)
  }
  visit(source)
  return matches
}

function readSource(base, file) {
  return ts.createSourceFile(
    file,
    readFileSync(resolve(base, file), 'utf8'),
    ts.ScriptTarget.ESNext,
    true,
  )
}

const at = (file, node) => ({ file, start: node.getStart(), end: node.end })

export function agentSubjects(base) {
  const app = readSource(base, agentApp)
  const domain = readSource(base, agentDomain)
  const appCalls = nodes(app, ts.isCallExpression)
  const acquire = one(
    appCalls,
    (call) =>
      call.expression.getText(app) === 'scope.acquire' &&
      call.arguments[0].getText(app) === 'InputFile',
    'Actual managed file acquisition',
  )
  assert.ok(ts.isObjectLiteralExpression(acquire.arguments[1]))
  const methods = acquire.arguments[1].properties
  const driver = one(
    methods,
    (node) => ts.isMethodDeclaration(node) && node.name.getText(app) === 'acquire',
    'Acquire driver',
  )
  const release = one(
    methods,
    (node) => ts.isPropertyAssignment(node) && node.name.getText(app) === 'release',
    'Release driver',
  )
  const acquireCall = driver.body.statements[0].expression
  const releaseCall = release.initializer.body
  assert.ok(ts.isCallExpression(acquireCall) && ts.isCallExpression(releaseCall))
  const native = one(
    nodes(domain, ts.isFunctionDeclaration),
    (node) => node.name?.text === 'fileLease',
    'Native lease factory',
  )
  const close = one(
    nodes(native, ts.isMethodDeclaration),
    (node) => node.name.getText(domain) === 'close',
    'Returned lease close method',
  )
  const returned = one(
    native.body.statements,
    (node) =>
      ts.isReturnStatement(node) && node.expression && ts.isObjectLiteralExpression(node.expression),
    'Fresh private lease returned by the native factory',
  )
  const startsAtAsync = native.modifiers
    .find(({ kind }) => kind === ts.SyntaxKind.AsyncKeyword)
    .getStart(domain)
  return {
    acquireSite: at(agentApp, acquire),
    acquisitionBoundary: at(agentApp, driver),
    releaseBoundary: at(agentApp, release.initializer),
    acquireCall: at(agentApp, acquireCall),
    releaseCall: at(agentApp, releaseCall),
    nativeFactory: { ...at(agentDomain, native), start: startsAtAsync },
    lease: at(agentDomain, returned.expression),
    leaseClose: at(agentDomain, close),
  }
}

export function checkAgentEntry(trace) {
  const reserve = one(
    trace,
    (row) => row.kind === 'invocation' && row.action.kind === 'reserve',
    'Selected agent reservation',
  )
  const { call } = reserve
  const owner = one(trace, (row) => row.kind === 'call' && row.call === call, 'Selected agent handler')
  const selection = one(
    trace,
    (row) => row.kind === 'select' && row.request === owner.request,
    'Exact agent selection',
  )
  assert.deepEqual(selection.registrations, [owner.registration])
  const { ticket } = reserve.action
  const lifetime = trace.filter(
    (row) => row.kind === 'invocation' && row.call === call && row.action.ticket === ticket,
  )
  const word = lifetime.map(({ action }) => action.kind)
  assert.deepEqual(word, [
    'reserve',
    'acquired',
    'operation-start',
    'operation-finish',
    'claim',
    'released',
  ])
  const ack = one(trace, (row) => row.kind === 'ack' && row.call === call, 'Agent acknowledgment')
  assert.ok(trace.indexOf(lifetime.at(-1)) < trace.indexOf(ack))
  return { registration: owner.registration, owner: owner.owner, call, ticket, word }
}

export function observeAgentControl() {
  const actual = runAgentFileLifetimeEvidence()
  const validated = validateAgentFileLifetime(actual)
  assert.equal(
    validated.sourceDigests[agentApp],
    'd7123377e606af03b35e364b00c137544da54d8d1a9f658089d3997175062070',
  )
  assert.equal(
    validated.sourceDigests[agentDomain],
    '285484d24adcba3ac9ebfc9ebbbc2e59aadf5116b6f37821828e932d10627178',
  )
  const targets = validated.targets.map(
    ({ role, fileObject, leaseObject, call, ticket, raw, offsets }) => ({
      role,
      fileObject,
      leaseObject,
      call: call.call,
      owner: call.owner,
      registration: call.registration,
      ticket,
      offsets,
      word: raw.map(({ action }) => action.kind),
      cleanup: raw.find(({ action }) => action.kind === 'claim')?.action.reason,
    }),
  )
  return {
    validated,
    evidence: {
      sourceDigests: validated.sourceDigests,
      profileDigest: validated.profileDigest,
      targets,
    },
  }
}

export function refineAgentBoundary(boundaries, validated, baselineReport) {
  if (!boundaries.every(({ matched }) => matched)) {
    return { status: 'unknown', reason: 'missing-exact-resource-boundary' }
  }
  const evidence = assertAgentFileSourceClaim(validated, baselineReport)
  return {
    status: 'conditional-source-candidate',
    evidence,
    scopeLifetime: 'unknown',
    physicalClose: 'covered-by-independent-runtime-observations',
  }
}
