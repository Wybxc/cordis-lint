import assert from 'node:assert/strict'
import { mkdtempSync, rmSync, writeFileSync } from 'node:fs'
import { join } from 'node:path'
import { test } from 'node:test'
import { fileURLToPath } from 'node:url'
import ts from 'typescript'
import { auditJellyCoverageFacts } from '../lib/analyzer/jelly-coverage.js'
import {
  inspectPublicationCoverage,
  refinePublications,
} from '../lib/analyzer/jelly-publication-coverage.js'

const source = `
import { callback, defineComponent, defineService, operation, priorityRegister } from 'cordis-safe'

const Settings = defineService('configuration', { level: priorityRegister<[], number>() })
const Derived = defineService('derived', { read: operation<() => Promise<number>>() })
const Routes = defineService('routes', { go: callback<[], number, number>() })

const Producer = defineComponent({ name: 'producer', requires: [Settings], exports: [Derived] }, ctx => {
  ctx.derive({ service: Settings, member: 'level', keys: [] }, Derived, ({ observation }) => {
    if (observation.kind !== 'value') throw new Error('Not published')
    const level = observation.value
    return { async read() { return level } }
  })
})
let hidden: unknown
defineComponent({ name: 'consumer', requires: [Derived, Routes] }, ctx => {
  ctx.use(Routes).go((_input, scope) =>
    scope.withPublication(Derived, async selected => {
      const first = await selected.read()
      return first + await selected.read()
    }),
  )
})
`

function analyze(context, text) {
  const directory = mkdtempSync(
    join(fileURLToPath(new URL('.', import.meta.url)), '.jelly-publication-'),
  )
  context.after(() => rmSync(directory, { recursive: true, force: true }))
  const file = join(directory, 'publication.ts')
  writeFileSync(file, text)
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
  return inspectPublicationCoverage(program)
}

test('publication source corroboration binds each own method and exact producer in its lease context', (context) => {
  const { demands, publications } = analyze(context, source)
  assert.equal(publications.length, 1)
  assert.deepEqual(
    demands.map(({ relation }) => relation),
    ['derivation-build', 'publication-scope', 'publication-operation', 'publication-operation'],
  )
  const [producer, publication, first, second] = demands
  assert.deepEqual(first.callers, [publication.site, producer.site])
  assert.deepEqual(second.callers, first.callers)
  assert.notDeepEqual(first.site, second.site)
  assert.deepEqual(first.evidence, second.evidence)
  assert.equal(first.evidence.lease.start, source.indexOf('{ async read'))
  assert.equal(first.evidence.target.start, source.indexOf('async read'))
  assert.equal(first.evidence.member, 'read')
  const full = auditJellyCoverageFacts(demands, demands)
  const [accepted] = refinePublications(publications, full)
  assert.equal(accepted.verdict, 'verified')
  assert.equal(accepted.conditionalOn, 'admitted-exact-publication')
  assert.deepEqual(accepted.assumptions, [
    'non-thenable-fresh-operation-record',
    'standard-promise-and-descriptor-semantics',
  ])

  for (const missing of demands) {
    const coverage = auditJellyCoverageFacts(
      demands,
      demands.filter((demand) => demand !== missing),
    )
    const [result] = refinePublications(publications, coverage)
    assert.equal(result.verdict, 'unknown')
    assert.equal(result.missing, missing.relation)
  }
  const [incomplete] = refinePublications(publications, auditJellyCoverageFacts(demands, demands, true))
  assert.equal(incomplete.verdict, 'unknown')
  assert.equal(incomplete.missing, 'derivation-build')
  for (const substitution of [{ lease: publication.site }, { member: 'different' }]) {
    const coverage = auditJellyCoverageFacts(demands, [
      ...demands.slice(0, -1),
      { ...second, evidence: { ...second.evidence, ...substitution } },
    ])
    assert.equal(coverage.status, 'unknown')
    const [substituted] = refinePublications(publications, coverage)
    assert.equal(substituted.verdict, 'unknown')
    assert.equal(substituted.missing, 'publication-operation')
  }
  const [vacuous] = refinePublications([{ ...publications[0], demands: [] }], full)
  assert.equal(vacuous.verdict, 'unknown')
  assert.equal(vacuous.missing, 'source')
})

test('publication source evidence remains open when its facade escapes or its producer returns an opaque record', (context) => {
  const modified = [
    source.replace('const first = await', 'hidden = selected\n      const first = await'),
    source.replace(
      'return { async read() { return level } }',
      'return Object.assign({}, { async read() { return level } })',
    ),
    source.replace("throw new Error('Not published')", 'return { async read() { return -1 } }'),
    source.slice(0, source.indexOf('  ctx.use(Routes).go')) +
      `
        ctx.use(Routes).go((_input, scope) => {
          const { withPublication: open } = scope
          const owned = { open }
          const call = (lease: typeof open) => lease(Derived, async ops => ops.read())
          return call(owned.open)
        })
      })
      `,
    source +
      `
      defineComponent({ name: 'competing', requires: [Settings], exports: [Derived] }, ctx => {
        ctx.derive({ service: Settings, member: 'level', keys: [] }, Derived,
          () => ({ async read() { return 0 } }),
        )
      })
    `,
  ]
  for (const candidate of modified) {
    const { demands, publications } = analyze(context, candidate)
    assert.equal(publications.length, 1)
    assert.equal(demands.length, 1)
    assert.equal(demands[0].evidence.kind, 'open')
    const [result] = refinePublications(publications, auditJellyCoverageFacts(demands, demands))
    assert.equal(result.verdict, 'unknown')
    assert.equal(result.missing, 'source')
  }
})
