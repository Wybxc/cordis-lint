import assert from 'node:assert/strict'
import { mkdtempSync, rmSync, writeFileSync } from 'node:fs'
import { join } from 'node:path'
import { test } from 'node:test'
import { fileURLToPath } from 'node:url'
import {
  analyzeEffectsSource,
  analyzePlan,
  classifyLifecycleObligation,
  lifecycleFrameworkContracts,
  lifecyclePropertyCatalog,
  lifecycleUnknownTaxonomy,
} from 'eslint-plugin-cordis/analyzer'
import ts from 'typescript'

test('the catalog separates application properties from authenticated Runtime contracts', () => {
  assert.equal(lifecyclePropertyCatalog['ordered-continuation'].responsibility, 'admission-safety')
  assert.equal(lifecyclePropertyCatalog['scope-lifetime'].responsibility, 'bug-finding')
  assert.equal(
    lifecyclePropertyCatalog['scoped-assembly-premises'].responsibility,
    'theorem-certification',
  )
  assert.deepEqual(lifecyclePropertyCatalog['ordered-continuation'].contracts, ['continuation'])
  assert.match(lifecycleFrameworkContracts.continuation.runtime, /redeemed at most once/)
  assert.match(lifecyclePropertyCatalog['ordered-continuation'].quantifier, /attempted at most once/)
  assert.ok(Object.isFrozen(lifecyclePropertyCatalog['ordered-continuation'].contracts))
  for (const { contracts } of Object.values(lifecyclePropertyCatalog)) {
    for (const contract of contracts) assert.ok(Object.hasOwn(lifecycleFrameworkContracts, contract))
  }
  assert.deepEqual(Object.keys(lifecycleUnknownTaxonomy), [
    'analysis-limitation',
    'precision-limitation',
    'missing-contract',
    'outside-profile',
    'unattributed',
  ])
})

test('classifies exact proof, witnessed reuse and a missing host contract in the same application', (context) => {
  const directory = fileURLToPath(new URL('.', import.meta.url))
  const root = mkdtempSync(join(directory, '.cordis-test-properties-'))
  context.after(() => rmSync(root, { recursive: true, force: true }))
  const file = join(root, 'app.ts')
  writeFileSync(
    file,
    `
import { callback, defineComponent, defineService, executable, orderedContinuations, select } from 'cordis-safe'
const Routes = defineService('routes', { page: callback<[key: string], string, string>() })
const Pipeline = defineService('pipeline', { route: executable<[], string, string>(orderedContinuations()) })
const Register = select(Pipeline, { activate: ['route'] })

defineComponent({ name: 'notebook', requires: [Routes, Register] },
  (ctx, config: { onFlush(input: string): Promise<string> }) => {
    ctx.use(Routes).page('run', (input, scope) => {
      const fork = scope.withScope
      return fork(async () => input)
    })
    ctx.use(Routes).page('flush', (input) => config.onFlush(input))
    const add = ctx.use(Register).route
    add({ key: 'once' }, (_input, next) => next())
    add({ key: 'twice' }, (_input, next) => {
      void next()
      return next()
    })
    add({ key: 'opaque' }, (_input, next) => handoff(next))
  }
)
declare function handoff<T>(value: T): { kind: 'absent' }
`,
  )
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
  const report = analyzeEffectsSource(program, program.getSourceFile(file))
  const classified = report.obligations.map(classifyLifecycleObligation)
  assert.ok(classified.every(({ obligation }, index) => obligation === report.obligations[index]))

  assert.deepEqual(
    classified
      .filter(({ property }) => property === 'ordered-continuation')
      .map(({ claim, unknownReason, obligation }) => [claim, unknownReason, obligation.verdict]),
    [
      ['admitted-handler-paths', undefined, 'verified'],
      ['admitted-handler-witness', undefined, 'refuted'],
      ['no-conclusion', 'precision-limitation', 'unknown'],
    ],
  )
  const child = classified.find(({ claim }) => claim === 'admitted-framework-work-at-site')
  assert.equal(child?.property, 'async-work-ownership')
  assert.equal(child?.obligation.evidence.admission, 'conditional-on-success')
  const host = classified.find(({ unknownReason }) => unknownReason === 'missing-contract')
  assert.equal(host?.property, 'async-work-ownership')
  assert.equal(host?.claim, 'no-conclusion')
  assert.deepEqual(host?.obligation.evidence.contracts, ['host-completion'])
  assert.deepEqual(host?.obligation.evidence.configurationPath, ['onFlush'])
})

test('frontend exclusion and model rejection retain distinct evidence', () => {
  const [failedPlan] = analyzePlan({}).obligations.map(classifyLifecycleObligation)
  assert.equal(failedPlan.property, 'plan-admission')
  assert.equal(failedPlan.claim, 'finite-declaration')
  assert.equal(failedPlan.obligation.verdict, 'refuted')

  const parser = classifyLifecycleObligation({
    kind: 'plan-admission',
    verdict: 'refuted',
    evidence: { kind: 'front-end-refusal' },
  })
  assert.equal(parser.claim, 'source-profile-exclusion')
  const unknown = classifyLifecycleObligation({
    kind: 'plan-admission',
    verdict: 'unknown',
    evidence: { kind: 'unsupported-source' },
  })
  assert.equal(unknown.unknownReason, 'outside-profile')
  assert.equal(unknown.claim, 'no-conclusion')
})
