import assert from 'node:assert/strict'
import { createHash } from 'node:crypto'
import { readFileSync, realpathSync } from 'node:fs'
import { createRequire } from 'node:module'
import { dirname, resolve } from 'node:path'
import { pathToFileURL } from 'node:url'
import { occurrence, reactionCalls } from './source-anchor.mjs'

const entry = 'runScopedReactionEvidence'
const entryDeclaration = 'export async function runScopedReactionEvidence(api = cordisSafe)'
const constructors = {
  runtime: ['const runtime = createLifecycleRuntime({', 'createLifecycleRuntime'],
  owner: ['const Plugin = defineComponent(', 'defineComponent'],
  subject: ['const AgentScope = defineComponent(', 'defineComponent'],
  component: ['const Restriction = defineComponent(', 'defineComponent'],
  declaration: ['{ component: Restriction, subject: Subject }'],
  service: ["const Scope = defineService('published DSH scope', {})", 'defineService'],
  projection: ['const Subject = select(Scope, {})', 'select'],
}

export function corroborateReactionAuthority(answer, observed, filename, source) {
  if (answer.status === 'unknown')
    return { status: 'unknown', ...(answer.reason && { reason: answer.reason }) }
  assert.equal(answer.status, 'candidate')
  assert.equal(observed.id, 'dsh-scope-withdrawal')
  const { attachmentSite, attachedSource, attachments } = observed.observed
  const { evidence } = answer
  assert.equal(evidence.profile, 'cordis-reaction-source-v1')
  assert.equal(createHash('sha256').update(source).digest('hex'), observed.sourceDigest)
  assert.equal(evidence.sourceSha256, observed.sourceDigest)
  assert.equal(attachedSource.file, observed.file)
  assert.equal(attachedSource.sourceDigest, observed.sourceDigest)

  function exact({ end, ...position }, expected) {
    assert.equal(realpathSync(position.file), filename)
    const normalized = { ...position, file: observed.file }
    assert.deepEqual(normalized, expected)
    // The runtime oracle records a call's starting point. An analyzer range
    // can extend that point, but has no runtime endpoint to corroborate.
    if (end !== undefined)
      assert.ok(Number.isSafeInteger(end) && end > expected.offset && end <= source.length)
    return normalized
  }
  const get = (anchor, token = anchor) => occurrence(source, observed.file, anchor, token)
  const points = Object.fromEntries(
    Object.entries(constructors).map(([field, [anchor, token]]) => [
      field,
      exact(evidence[field], get(anchor, token)),
    ]),
  )
  points.site = exact(evidence.site, attachmentSite)
  points.entry = exact(evidence.entry, get(entryDeclaration))
  points.apiDefault = exact(evidence.apiDefault, get(entryDeclaration, 'cordisSafe'))
  assert.deepEqual(evidence.premises, [
    'exact-cordis-api',
    'selected-source-site-reached',
    'runtime-admits-exact-endpoints',
  ])
  assert.equal(evidence.paths.length, reactionCalls.length)
  assert.equal(attachedSource.captures.length, reactionCalls.length)
  assert.equal(attachments.length, reactionCalls.length)
  assert.equal(new Set(evidence.paths.map(({ call }) => call.offset)).size, reactionCalls.length)
  const install = get(
    'const handle = runtime.install(component, config, { instance: slot })',
    'runtime.install',
  )
  const matched = reactionCalls.map((expression, index) => {
    const expected = get(expression)
    const path = evidence.paths.find(({ call }) => call.offset === expected.offset)
    assert.ok(path, expression)
    const call = exact(path.call, expected)
    const ownerInstall = exact(path.ownerInstall, install)
    const subjectInstall = exact(path.subjectInstall, install)
    const { frames, receipt } = attachedSource.captures[index]
    const [outer, caller] = frames
    assert.equal(outer.file, points.site.file)
    assert.equal(outer.line, points.site.line)
    assert.ok(
      outer.column >= points.site.column && outer.column < points.site.column + 'runtime.react'.length,
    )
    assert.deepEqual(caller, { file: call.file, line: call.line, column: call.column })
    const { owner, subject, edge, component, instance, service } = attachments[index].attach
    assert.deepEqual(receipt, { owner, subject, edge, component, instance })
    assert.deepEqual(attachments[index].begin.view, [[service, subject]])
    assert.notEqual(attachments[index].owner.root.component, attachments[index].subject.root.component)
    return { call, ownerInstall, subjectInstall, attachment: attachments[index].attach }
  })
  return {
    status: 'corroborated-candidate',
    profile: evidence.profile,
    scope:
      'same authored call and declared attachment identity, conditional on admitted endpoint handles',
    points,
    paths: matched,
    premises: evidence.premises,
  }
}

export async function evaluateDshReaction(root, analyzer, row, observed) {
  const { inspectReactionSourceAuthority } = await import(pathToFileURL(analyzer))
  if (!inspectReactionSourceAuthority) return { status: 'unrecognized' }
  const ts = createRequire(analyzer)('typescript')
  const project = resolve(root, row.project)
  const input = ts.readConfigFile(project, ts.sys.readFile)
  assert.equal(input.error, undefined)
  const parsed = ts.parseJsonConfigFileContent(input.config, ts.sys, dirname(project))
  assert.deepEqual(parsed.errors, [])
  const program = ts.createProgram(parsed.fileNames, parsed.options)
  const filename = realpathSync(resolve(root, row.file))
  const requested = parsed.fileNames.find((path) => realpathSync(path) === filename)
  const source = program.getSourceFile(requested)
  assert.ok(source)
  const answer = inspectReactionSourceAuthority(program, source, {
    entry,
    offset: observed.observed.attachmentSite.offset,
  })
  return corroborateReactionAuthority(answer, observed, filename, readFileSync(filename, 'utf8'))
}
