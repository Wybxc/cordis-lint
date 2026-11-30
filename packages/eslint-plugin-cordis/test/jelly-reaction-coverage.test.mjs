import assert from 'node:assert/strict'
import { dirname } from 'node:path'
import { test } from 'node:test'
import { fileURLToPath } from 'node:url'
import { auditJellyCoverageFacts, jellySlotKey } from '../lib/analyzer/jelly-coverage.js'
import { inspectReactionCoverage, refineReactions } from '../lib/analyzer/jelly-reaction-coverage.js'
import ts from 'typescript'

const fixture = fileURLToPath(
  new URL('../../../examples/dsh-free-search-settings/fixture/scoped-reactions.mjs', import.meta.url),
)
const config = fileURLToPath(
  new URL('../../../benchmarks/corpora/application-lifetime/tsconfig.dsh.json', import.meta.url),
)

function authored() {
  const input = ts.readConfigFile(config, ts.sys.readFile)
  const parsed = ts.parseJsonConfigFileContent(input.config, ts.sys, dirname(config))
  const program = ts.createProgram(parsed.fileNames, parsed.options)
  const source = program.getSourceFile(fixture)
  assert.ok(source)
  const covering = inspectReactionCoverage(program)
  const reactions = covering.reactions.filter(({ site }) => site.file.endsWith('/scoped-reactions.mjs'))
  const [selected] = reactions.filter((entry) => 'authority' in entry)
  const [deferred] = reactions.filter((entry) => 'reason' in entry)
  assert.ok(selected, JSON.stringify(reactions, null, 2))
  assert.equal(selected.flows.length, 3)
  assert.equal(selected.demands.length, 9)
  assert.equal(reactions.length, 2)
  assert.ok(deferred)
  return { selected, deferred, source }
}

test('DSH reaction roles retain exact endpoint helper frames across one shared install occurrence', () => {
  const { selected, deferred, source } = authored()
  const show = ({ start, end }) => source.text.slice(start, end).match(/^[^\n]*[^ \t\n]/)?.[0]
  const route = ({ frames }) => frames.map(({ site }) => show(site))
  assert.deepEqual(
    selected.flows.map(({ caller }) => show(caller)),
    ['attach(first, alpha)', 'attach(first, beta)', 'attach(second, replacement)'],
  )
  assert.deepEqual(
    selected.flows.map(({ owner }) => route(owner)),
    [
      ["install(Plugin, 'first', 0)"],
      ["install(Plugin, 'first', 0)"],
      ["install(Plugin, 'second', 0)"],
    ],
  )
  assert.deepEqual(
    selected.flows.map(({ subject }) => route(subject)),
    [
      ["agent('alpha', 1)", 'install(AgentScope, target, slot)'],
      ["agent('beta', 2)", 'install(AgentScope, target, slot)'],
      ["agent('replacement', alpha.slot)", 'install(AgentScope, target, slot)'],
    ],
  )
  for (const flow of selected.flows) {
    assert.deepEqual(flow.owner.install, flow.subject.install)
    const component = ({ component }) => show(component)
    assert.notEqual(flow.owner.component.start, flow.subject.component.start)
    assert.match(component(flow.subject), /DSH agent scope/)
    assert.match(show(flow.owner.frames[0].entry), /^function install\(/)
    assert.match(show(flow.subject.frames[0].entry), /^function agent\(/)
    assert.match(show(flow.entry), /^\(ctx, \{ target, entered, resume \}\) => \{/)
    assert.match(show(flow.declaration), /component: Restriction, subject: Subject/)
    assert.match(show(flow.projection), /^select\(Scope, \{\}\)/)
    assert.match(show(flow.service), /published DSH scope/)
    assert.equal(flow.site.sha256, selected.authority.sourceSha256)
  }
  assert.equal(new Set(selected.demands.map(jellySlotKey)).size, 9)
  assert.match(show(deferred.site), /^runtime\.react\(/)
  assert.match(deferred.reason, /outside the direct or closed local helper profile/)
})

test('reaction refinement requires all roles and exact contextual routes under its runtime premise', () => {
  const { selected, deferred } = authored()
  const { demands } = selected
  const refine = (facts, engineIncomplete = false) =>
    refineReactions([selected], auditJellyCoverageFacts(demands, facts, engineIncomplete))[0]
  const exact = refine(demands)
  assert.equal(exact.verdict, 'verified')
  assert.equal(exact.conditionalOn, 'runtime-admits-exact-endpoints')
  assert.deepEqual(exact.premises, [
    'exact-cordis-api',
    'selected-source-site-reached',
    'runtime-admits-exact-endpoints',
  ])
  for (const [index, role] of demands.entries()) {
    const missing = refine(demands.filter((_, at) => index !== at))
    assert.equal(missing.verdict, 'unknown')
    assert.equal(missing.missing, role.relation)
  }
  const [owner, subject, activation] = demands
  const [flow] = selected.flows
  const substitutes = [
    { at: 0, claim: { ...owner, evidence: subject.evidence }, missing: owner.relation },
    {
      at: 1,
      claim: { ...subject, callers: [...subject.callers.slice(0, 3), ...owner.callers.slice(3)] },
      missing: subject.relation,
    },
    {
      at: 1,
      claim: { ...subject, callers: [selected.flows[1].caller, ...subject.callers.slice(1)] },
      missing: subject.relation,
    },
    {
      at: 2,
      claim: { ...activation, callers: [...activation.callers.slice(0, -1), flow.service] },
      missing: activation.relation,
    },
  ]
  for (const { at, claim, missing } of substitutes) {
    const decision = refine(demands.with(at, claim))
    assert.equal(decision.verdict, 'unknown')
    assert.equal(decision.missing, missing)
  }
  assert.equal(refine(demands, true).verdict, 'unknown')
  const rewrittenFlow = { ...flow, owner: { ...flow.owner, component: flow.subject.component } }
  const rewrittenDemands = demands.with(0, { ...owner, evidence: subject.evidence })
  const rewrittenSource = {
    ...selected,
    flows: selected.flows.with(0, rewrittenFlow),
    demands: rewrittenDemands,
  }
  assert.equal(
    refineReactions([rewrittenSource], auditJellyCoverageFacts(rewrittenDemands, rewrittenDemands))[0]
      .missing,
    'source',
  )
  assert.equal(
    refineReactions([deferred], auditJellyCoverageFacts(deferred.demands, []))[0].missing,
    'source',
  )
})
